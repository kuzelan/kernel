"""Emit the K0.3 Sail --config input from the sail-riscv 0.17.1 template."""

from hashlib import sha256
import json
from pathlib import Path
import sys

TEMPLATE_SHA256 = "5bc2e10f2e124d2c6e2fb60f3cbec6499210e62985d13c638289c58b96da70f4"


def template(root: Path) -> dict:
    raw = (root / "config/config.json.in").read_bytes()
    if sha256(raw).hexdigest() != TEMPLATE_SHA256:
        raise SystemExit("unexpected sail-riscv config.json.in")
    # This exact template has only whole-line comments. Supply its RV64
    # parameters directly, including legal dimensions for disabled features.
    data = "\n".join(line for line in raw.decode().splitlines()
                     if not line.lstrip().startswith("//"))
    params = {
        "_BASE__XLEN": 64, "_PHYSADDR__BITS": 56, "XLEN_MINUS_ONE": 63,
        "XLEN_IS_32": "false", "XLEN_IS_64": "true", "ELEN_IS_64": "true",
        "_V__SUPPORT": "Disabled", "_V__VLEN_EXP": 8, "_V__ELEN_EXP": 6,
        "_ASID__LEN": 0, "_VMID__LEN": 0, "_H__GEILEN": 0,
        "MIDELEG_DELEGATABLE_BITS_VALUE": "0x0",
        "MIDELEG_READ_ONLY_ONE_BITS_VALUE": "0x0",
        "_STATEEN__P1P13": "CSRBit_ReadOnlyZero",
        "SDTRIG_HCONTEXT_WIDTH": 14, "SDTRIG_SCONTEXT_WIDTH": 32,
        "_SDTRIG__MHVALUE__LEN": 13, "_SDTRIG__SVALUE__LEN": 32,
        "SDTRIG_SUPPORTED_ITRIGGERS_VALUE": "0x0",
        "SDTRIG_SUPPORTED_ETRIGGERS_VALUE": "0x0",
    }
    for key, value in params.items():
        data = data.replace(f"@CONFIG_{key}@", str(value))
    return json.loads(data)


def disable_extensions(fields: dict) -> None:
    for key, value in fields.items():
        if key in {"supported", "mutable_misa"}:
            fields[key] = False
        elif isinstance(value, dict):
            disable_extensions(value)


def configure(root: Path) -> bytes:
    cfg = template(root)
    ext = cfg["extensions"]
    disable_extensions(ext)
    for name in ("U", "Svbare", "Zicsr", "Zifencei", "Ziccif"):
        ext[name]["supported"] = True
    # Sail type-checks trigger_index even with Sdtrig disabled. Its range
    # 0..num_triggers-1 needs one backing slot. No trigger is configured.
    ext["Sdtrig"].update(num_triggers=1, triggers=[])
    for modes in ("hgatp_modes", "vsatp_modes"):
        ext["H"][modes] = dict.fromkeys(ext["H"][modes], False)

    base = cfg["base"]
    base["privileged_isa_version"] = "Privileged_ISA_1_12"
    base["mstatus"].update(fs_legal_states="ExtContext_Off", vs_legal_states="ExtContext_Off")
    base["medeleg"]["delegatable_bits"]["value"] = "0x0"
    base["writable_hpm_counters"]["value"] = "0x0"
    base["mcounteren_writable_bits"]["value"] = "0x0"
    base["mcountinhibit"]["writable_bits"]["value"] = "0x5"

    platform = cfg["platform"]
    platform.update(archid=42, instructions_per_tick=100, event_selectors=[])
    platform["simple_interrupt_generator"].update(supported=False, base=0)

    memory = cfg["memory"]
    _, clint, ram = memory["regions"]
    clint["size"]["value"] = "0xc000"
    ram["size"]["value"] = "0x8000000"
    ram["attributes"].update(
        atomic_support="AMONone", reservability="RsrvNone",
        misaligned_atomicity_granule_size_exp=0,
        vector_misaligned_atomicity_granule_size_exp=0,
        supports_cbo_zero=False, supports_pte_read=False, supports_pte_write=False,
    )
    memory["regions"] = [clint, ram]
    return (json.dumps(cfg, indent=2, sort_keys=True) + "\n").encode()


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: k03_config.py SAIL_RISCV_ROOT")
    sys.stdout.buffer.write(configure(Path(sys.argv[1])))
