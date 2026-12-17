# /// script
# requires-python = ">=3.10"
# dependencies = ["unicorn==2.1.4", "heatshrink2==0.13.0"]
# ///
"""Run with:
    make build_args='-DHW_VER=60' && uv run tests/check_arm.py

Exercises the linked Cortex-M4 BLDC_4_Bootloader ELF in Unicorn across
uncompressed, valid compressed (including exact 512 KiB boundary),
oversized compressed (512 KiB + 1), mismatched-lookahead compressed
(window=13, lookahead=6 decoded by the bootloader's 13/5 decoder),
empty decoded stream, header/payload size overflow into Sector 11,
bad CRC, and direct write_app_data() bounds checks.
"""

import binascii
import hashlib
import subprocess
import sys
from pathlib import Path
from struct import pack

import heatshrink2
from unicorn import UC_ARCH_ARM, UC_HOOK_CODE, UC_MODE_MCLASS, UC_MODE_THUMB, Uc
from unicorn.arm_const import (
    UC_ARM_REG_LR,
    UC_ARM_REG_PC,
    UC_ARM_REG_R0,
    UC_ARM_REG_R1,
    UC_ARM_REG_R2,
    UC_ARM_REG_SP,
    UC_CPU_ARM_CORTEX_M4,
)

FLASH_BASE = 0x08000000
APP_MAX_SIZE = 512 * 1024  # Sectors 0..7 (0x08000000..0x0807FFFF)
NEW_APP_BASE = 0x08080000  # Sectors 8..10 (0x08080000..0x080DFFFF)
NEW_APP_MAX_SIZE = 3 * 128 * 1024
BOOT_BASE = 0x080E0000     # Sector 11 (0x080E0000..0x080FFFFF)
FLASH_SIZE = 1024 * 1024
RAM_BASE = 0x20000000
RAM_SIZE = 128 * 1024
PERIPH_BASE = 0x40000000
SCB_BASE = 0xE000E000

FLASH_COMPLETE = 8

SECTOR_RANGES = {
    0x00: (0x08000000, 16 * 1024),
    0x08: (0x08004000, 16 * 1024),
    0x10: (0x08008000, 16 * 1024),
    0x18: (0x0800C000, 16 * 1024),
    0x20: (0x08010000, 64 * 1024),
    0x28: (0x08020000, 128 * 1024),
    0x30: (0x08040000, 128 * 1024),
    0x38: (0x08060000, 128 * 1024),
    0x40: (0x08080000, 128 * 1024),
    0x48: (0x080A0000, 128 * 1024),
    0x50: (0x080C0000, 128 * 1024),
    0x58: (0x080E0000, 128 * 1024),
}


def crc16(data: bytes) -> int:
    return binascii.crc_hqx(data, 0)


def stage_image(payload: bytes, compressed: bool, size_override=None, crc_override=None) -> bytes:
    size = len(payload) if size_override is None else size_override
    hdr_size = (0xCC000000 | size) if compressed else size
    c = crc16(payload) if crc_override is None else crc_override
    return pack(">IH", hdr_size, c) + payload


def load_elf(prefix: Path):
    bin_path = prefix.with_suffix(".bin")
    elf_path = prefix.with_suffix(".elf")
    image = bin_path.read_bytes()
    nm = subprocess.check_output(["arm-none-eabi-nm", str(elf_path)], text=True)
    symbols = {}
    for line in nm.splitlines():
        parts = line.split()
        if len(parts) == 3:
            symbols[parts[2]] = int(parts[0], 16)
    return image, symbols


def make_cpu(boot_image: bytes, symbols: dict, staged: bytes = b"", sentinel: bytes = b"OLDAPP55"):
    cpu = Uc(UC_ARCH_ARM, UC_MODE_THUMB | UC_MODE_MCLASS)
    cpu.ctl_set_cpu_model(UC_CPU_ARM_CORTEX_M4)

    cpu.mem_map(FLASH_BASE, FLASH_SIZE)
    cpu.mem_map(RAM_BASE, RAM_SIZE)
    # Peripheral and SCB MMIO regions (GPIO, RCC, PWR, SCB_VTOR).
    cpu.mem_map(PERIPH_BASE, 0x00100000)
    cpu.mem_map(SCB_BASE, 0x1000)

    # Pre-populate app flash with a repeating sentinel so we can verify preservation.
    app_init = (sentinel * ((APP_MAX_SIZE // len(sentinel)) + 1))[:APP_MAX_SIZE]
    cpu.mem_write(FLASH_BASE, app_init)
    cpu.mem_write(NEW_APP_BASE, b"\xff" * NEW_APP_MAX_SIZE)
    if staged:
        cpu.mem_write(NEW_APP_BASE, staged)
    cpu.mem_write(BOOT_BASE, b"\xff" * (128 * 1024))
    cpu.mem_write(BOOT_BASE, boot_image)

    # Copy initialized .data from flash to RAM as crt0 would.
    data_start = symbols["_data"]
    data_end = symbols["_edata"]
    textdata = symbols["_textdata"]
    if data_end > data_start:
        cpu.mem_write(data_start, bytes(cpu.mem_read(textdata, data_end - data_start)))

    state = {
        "erased_sectors": [],
        "program_count": 0,
        "oob_writes": [],
        "blinks": [],
        "exited": False,
        "app_init": app_init,
    }

    def hook_nop_ret(uc, pc, size, ret_val):
        if ret_val is not None:
            uc.reg_write(UC_ARM_REG_R0, ret_val)
        uc.reg_write(UC_ARM_REG_PC, uc.reg_read(UC_ARM_REG_LR))

    def hook_erase(uc, pc, size, data):
        sector = uc.reg_read(UC_ARM_REG_R0)
        assert sector in SECTOR_RANGES, f"unexpected sector {sector:#x}"
        base, length = SECTOR_RANGES[sector]
        state["erased_sectors"].append(sector)
        uc.mem_write(base, b"\xff" * length)
        uc.reg_write(UC_ARM_REG_R0, FLASH_COMPLETE)
        uc.reg_write(UC_ARM_REG_PC, uc.reg_read(UC_ARM_REG_LR))

    def hook_program(uc, pc, size, data):
        addr = uc.reg_read(UC_ARM_REG_R0)
        val = uc.reg_read(UC_ARM_REG_R1) & 0xFF
        state["program_count"] += 1
        if not (FLASH_BASE <= addr < NEW_APP_BASE):
            state["oob_writes"].append((addr, val))
        if FLASH_BASE <= addr < FLASH_BASE + FLASH_SIZE:
            cur = uc.mem_read(addr, 1)[0]
            uc.mem_write(addr, bytes([cur & val]))
        uc.reg_write(UC_ARM_REG_R0, FLASH_COMPLETE)
        uc.reg_write(UC_ARM_REG_PC, uc.reg_read(UC_ARM_REG_LR))

    def hook_blink(uc, pc, size, data):
        led = uc.reg_read(UC_ARM_REG_R0)
        blinks = uc.reg_read(UC_ARM_REG_R1)
        state["blinks"].append((led, blinks))
        uc.reg_write(UC_ARM_REG_PC, uc.reg_read(UC_ARM_REG_LR))

    def hook_blink_red_part(uc, pc, size, data):
        blinks = uc.reg_read(UC_ARM_REG_R0)
        state["blinks"].append((1, blinks))
        uc.reg_write(UC_ARM_REG_PC, uc.reg_read(UC_ARM_REG_LR))

    def hook_exit(uc, pc, size, data):
        state["exited"] = True
        uc.emu_stop()

    for name in ("FLASH_Unlock", "FLASH_ClearFlag", "sleep", "_pal_lld_setgroupmode"):
        if name in symbols:
            addr = symbols[name] & ~1
            cpu.hook_add(UC_HOOK_CODE, hook_nop_ret, None, addr, addr)

    for name, fn in (
        ("FLASH_EraseSector", hook_erase),
        ("FLASH_ProgramByte", hook_program),
        ("blink_led", hook_blink),
        ("blink_led.part.0", hook_blink_red_part),
        ("exit_bootloader", hook_exit),
    ):
        if name.startswith("blink_led") and name not in symbols:
            continue
        addr = symbols[name] & ~1
        cpu.hook_add(UC_HOOK_CODE, fn, None, addr, addr)

    cpu.reg_write(UC_ARM_REG_SP, RAM_BASE + RAM_SIZE - 16)
    return cpu, state


def run_main(boot_image: bytes, symbols: dict, staged: bytes):
    cpu, state = make_cpu(boot_image, symbols, staged)
    cpu.reg_write(UC_ARM_REG_LR, BOOT_BASE | 1)
    cpu.emu_start(symbols["main"] | 1, BOOT_BASE, timeout=15_000_000)
    assert state["exited"], "main() did not call exit_bootloader()"
    assert not state["oob_writes"], f"out-of-bounds flash writes: {state['oob_writes'][:4]}"
    return cpu, state


def run_write_app_data(
    boot_image: bytes, symbols: dict, offset: int, payload: bytes, erase_target: bool = False
):
    cpu, state = make_cpu(boot_image, symbols)
    if erase_target and offset < APP_MAX_SIZE:
        cpu.mem_write(FLASH_BASE + offset, b"\xff" * min(len(payload), APP_MAX_SIZE - offset))
    buf_addr = RAM_BASE + 0x10000
    cpu.mem_write(buf_addr, payload)
    cpu.reg_write(UC_ARM_REG_R0, offset)
    cpu.reg_write(UC_ARM_REG_R1, buf_addr)
    cpu.reg_write(UC_ARM_REG_R2, len(payload))
    cpu.reg_write(UC_ARM_REG_LR, BOOT_BASE | 1)
    cpu.emu_start(symbols["write_app_data"] | 1, BOOT_BASE, timeout=2_000_000)
    assert cpu.reg_read(UC_ARM_REG_PC) == BOOT_BASE
    ret = cpu.reg_read(UC_ARM_REG_R0) & 0xFFFF
    if ret & 0x8000:
        ret -= 0x10000
    return ret, state


def make_pattern(length: int) -> bytes:
    # Deterministic, compressible firmware-like pattern.
    block = bytes((i * 37 + (i >> 3)) & 0xFF for i in range(4096))
    reps = (length // len(block)) + 1
    out = bytearray((block * reps)[:length])
    # Stamp valid Cortex-M4 MSP + Thumb Reset vector and end marker.
    if length >= 12:
        out[:4] = pack("<I", 0x20000800)
        out[4:8] = pack("<I", 0x08000181)
        out[-4:] = b"\xde\xad\xbe\xef"
    return bytes(out)


def main():
    prefix = Path(sys.argv[1] if len(sys.argv) > 1 else "build/BLDC_4_Bootloader")
    boot_image, symbols = load_elf(prefix)
    has_blink = "blink_led" in symbols

    def check_blinks(st, expected):
        if has_blink:
            assert st["blinks"] == expected, (st["blinks"], expected)

    # 1. Valid uncompressed firmware writes cleanly and preserves NEW_APP + Sector 11.
    raw = make_pattern(20_000)
    staged = stage_image(raw, compressed=False)
    cpu, st = run_main(boot_image, symbols, staged)
    check_blinks(st, [(0, 3)])
    assert st["erased_sectors"] == [0x00, 0x08], st["erased_sectors"]
    assert bytes(cpu.mem_read(FLASH_BASE, len(raw))) == raw
    assert bytes(cpu.mem_read(BOOT_BASE, len(boot_image))) == boot_image

    # 2. Valid compressed (13, 5) firmware at exact 512 KiB boundary succeeds.
    exact_app = make_pattern(APP_MAX_SIZE)
    comp_exact = heatshrink2.compress(exact_app, window_sz2=13, lookahead_sz2=5)
    assert len(comp_exact) <= NEW_APP_MAX_SIZE - 6
    cpu, st = run_main(boot_image, symbols, stage_image(comp_exact, compressed=True))
    check_blinks(st, [(0, 3)])
    assert len(st["erased_sectors"]) == 8
    assert bytes(cpu.mem_read(FLASH_BASE, APP_MAX_SIZE)) == exact_app
    assert bytes(cpu.mem_read(BOOT_BASE, len(boot_image))) == boot_image

    # 3. Oversized compressed (13, 5) firmware (512 KiB + 1) is rejected BEFORE erasing app flash.
    too_big = make_pattern(APP_MAX_SIZE + 1)
    comp_big = heatshrink2.compress(too_big, window_sz2=13, lookahead_sz2=5)
    cpu, st = run_main(boot_image, symbols, stage_image(comp_big, compressed=True))
    check_blinks(st, [(1, 6)])
    assert st["erased_sectors"] == [], st["erased_sectors"]
    assert st["program_count"] == 0, st["program_count"]
    assert bytes(cpu.mem_read(FLASH_BASE, APP_MAX_SIZE)) == st["app_init"]
    assert bytes(cpu.mem_read(BOOT_BASE, len(boot_image))) == boot_image

    # 4. Mismatched Heatshrink parameters ((13, 6) stream of a valid <=512 KiB image
    #    fed to the bootloader's (13, 5) decoder) fits in NEW_APP, expands past
    #    512 KiB, and is rejected BEFORE erasing app flash.
    buf = bytearray()
    for i in range(16_000):
        buf.extend(hashlib.sha256(f"blk-{i % 180}".encode()).digest()[:24])
        buf.extend(hashlib.sha256(f"u-{i}".encode()).digest()[:8])
    mismatch_src = bytes(buf[:500_000])
    assert len(mismatch_src) <= APP_MAX_SIZE
    comp_l6 = heatshrink2.compress(mismatch_src, window_sz2=13, lookahead_sz2=6)
    assert len(comp_l6) <= NEW_APP_MAX_SIZE - 6, len(comp_l6)
    dec_l5 = heatshrink2.decompress(comp_l6, window_sz2=13, lookahead_sz2=5)
    assert len(dec_l5) > APP_MAX_SIZE, f"expected >512KiB expansion, got {len(dec_l5)}"
    cpu, st = run_main(boot_image, symbols, stage_image(comp_l6, compressed=True))
    check_blinks(st, [(1, 6)])
    assert st["erased_sectors"] == [], st["erased_sectors"]
    assert st["program_count"] == 0, st["program_count"]
    assert bytes(cpu.mem_read(FLASH_BASE, APP_MAX_SIZE)) == st["app_init"]
    assert bytes(cpu.mem_read(BOOT_BASE, len(boot_image))) == boot_image

    # 5. Empty decoded compressed stream (trailing zero bits only -> 0 output bytes) rejected pre-erase.
    cpu, st = run_main(boot_image, symbols, stage_image(b"\x00", compressed=True))
    check_blinks(st, [(1, 6)])
    assert st["erased_sectors"] == [] and st["program_count"] == 0
    assert bytes(cpu.mem_read(FLASH_BASE, APP_MAX_SIZE)) == st["app_init"]

    # 6. Payload size exceeding NEW_APP_MAX_SIZE - 6 (would read into Sector 11) rejected with -1.
    cpu, st = run_main(
        boot_image,
        symbols,
        stage_image(b"\x01\x02", compressed=False, size_override=NEW_APP_MAX_SIZE - 5),
    )
    check_blinks(st, [(1, 3)])
    assert st["erased_sectors"] == [] and st["program_count"] == 0

    # 7. Bad CRC rejected with -3 before erase.
    cpu, st = run_main(
        boot_image,
        symbols,
        stage_image(raw, compressed=False, crc_override=(crc16(raw) ^ 0xFFFF)),
    )
    check_blinks(st, [(1, 5)])
    assert st["erased_sectors"] == [] and st["program_count"] == 0

    # 8. Direct write_app_data() bounds and uint32 wraparound checks.
    for off, payload in (
        (APP_MAX_SIZE, b"\x00"),
        (APP_MAX_SIZE - 4, b"\x01\x02\x03\x04\x05"),
        (0xFFFFFFFC, b"\x01\x02\x03\x04\x05\x06\x07\x08"),
    ):
        ret, st = run_write_app_data(boot_image, symbols, off, payload)
        assert ret == -4, (hex(off), len(payload), ret)
        assert st["program_count"] == 0 and not st["oob_writes"]

    # Valid boundary write at APP_MAX_SIZE - 4 (4 bytes) to erased flash succeeds.
    ret, st = run_write_app_data(
        boot_image, symbols, APP_MAX_SIZE - 4, b"\x11\x22\x33\x44", erase_target=True
    )
    assert ret == FLASH_COMPLETE and st["program_count"] == 4 and not st["oob_writes"]

    # 9. Valid-CRC but invalid-vector images (uncompressed & compressed) rejected pre-erase.
    bad_raw = b"\x00" * 64
    cpu, st = run_main(boot_image, symbols, stage_image(bad_raw, compressed=False))
    check_blinks(st, [(1, 6)])
    assert st["erased_sectors"] == [] and st["program_count"] == 0
    assert bytes(cpu.mem_read(FLASH_BASE, APP_MAX_SIZE)) == st["app_init"]

    bad_comp = heatshrink2.compress(b"\x55" * 1024, window_sz2=13, lookahead_sz2=5)
    cpu, st = run_main(boot_image, symbols, stage_image(bad_comp, compressed=True))
    check_blinks(st, [(1, 6)])
    assert st["erased_sectors"] == [] and st["program_count"] == 0
    assert bytes(cpu.mem_read(FLASH_BASE, APP_MAX_SIZE)) == st["app_init"]

    # 11. Truncated images whose reset vector points past the image (or inside vector words)
    #     must be rejected pre-erase in both raw and compressed paths.
    trunc_raw = pack("<II", 0x20000800, 0x08000181)  # 8-byte payload, reset at 0x180
    for payload in (
        trunc_raw,
        trunc_raw + b"\x00" * 0x178,  # 0x180 bytes: reset_addr == len (no halfword inside image)
        pack("<II", 0x20000800, 0x08000005) + b"\x00" * 64,  # reset inside initial vector words
    ):
        cpu, st = run_main(boot_image, symbols, stage_image(payload, compressed=False))
        check_blinks(st, [(1, 6)])
        assert st["erased_sectors"] == [] and st["program_count"] == 0
        assert bytes(cpu.mem_read(FLASH_BASE, APP_MAX_SIZE)) == st["app_init"]

        comp_trunc = heatshrink2.compress(payload, window_sz2=13, lookahead_sz2=5)
        cpu, st = run_main(boot_image, symbols, stage_image(comp_trunc, compressed=True))
        check_blinks(st, [(1, 6)])
        assert st["erased_sectors"] == [] and st["program_count"] == 0
        assert bytes(cpu.mem_read(FLASH_BASE, APP_MAX_SIZE)) == st["app_init"]

    print(f"Bootloader ARM checks passed ({prefix})")


if __name__ == "__main__":
    main()
