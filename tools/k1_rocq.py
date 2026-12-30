"""The definitions, checks and proofs of stage K1, among the machine proofs that tools/proofs.py checks."""

from pathlib import Path

from k03_verify import require
import k11_rocq

PROOF = Path("build/k1")
# The files in import order, with every theorem that has to be there.
THEOREMS = {
    "Address": """address_answers address_width address_value_bits physical_exact physical_total plus_exact
        high_bit_compared high_bit_dropped""",
    "Region": "region_answers region_exact region_bytes part_region",
    "Disjoint": """disjoint_answers share_exact split_exact ranges_exact disjoint_exact reserved_regions
        reserved_exact fits_disjoint unaliased_none unaliased_device aliased_parts""",
    "Napot": "block_exists joined_bit block_mask napot_range range_bytes",
    "Representable": """representable_answers kept_exact read_unmasked block_describes describes_byte
        representable_exact window_representable misaligned_values largest_values""",
    "Rights": """config_answers every_config legal_exact config_rights legal_needed legal_relation legal_mode
        needed_entry legal_stored stored_examples off_unmatched""",
    "Blocks": "block_bound word_number described_block region_block",
    "Encoder": "encoder_answers address_number encode_exact needed_encoded",
    "Decoder": "decoder_answers ones_block decode_region_exact config_bits decode_exact",
    "Slots": "match_total result_bind result_catch later_unused",
    "Readback": "readback_answers same_exact readback_exact decode_inverse written_decoded",
}
# The answers of the decoder that no control changes: its first five and its last ten.
OPEN = ("Some (Opens {| extent_start := 2147483648; extent_size := 8 |} true false false); "
        "Some (Opens {| extent_start := 2147483648; extent_size := 4096 |} true true false); "
        "Some (Opens {| extent_start := 72057594037923840; extent_size := 4096 |} true false true); "
        "Some (Opens {| extent_start := 0; extent_size := 72057594037927936 |} true true false); "
        "Some (Opens {| extent_start := 2147483648; extent_size := 16 |} true true false)")
REFUSED = "; ".join(["None"] * 10)
# Each file with a control has one table of cases with these fixed answers.
ANSWERS = {
    "Address": "[Some 0; Some 2147483648; Some 72057594037927935; None; None; None]",
    "Region": "[true; true; true; false; false; false]",
    "Disjoint": "[true; true; true; true; true; false; false; false; false]",
    "Representable": "[true; true; true; true; false; false; false; false; false]",
    "Rights": "([true; true; true; true; false; false; false; false; false; false; false; false; false; false], "
              "[27; 25; 29; 0; 0])",
    "Encoder": "[Some (536870912, [false; true; true; false]); Some (536871423, [false; true; true; false]); "
               "Some (18014398509481471, [false; true; true; false]); "
               "Some (9007199254740991, [true; true; false]); None; None; None]",
    "Decoder": f"[{OPEN}; Some Inactive; Some Inactive; Some Inactive; None; None; {REFUSED}]",
    "Readback": "[true; true; true; true; false; false; false; false; false; false; false; false; false]",
}
TABLE = "Proof. vm_compute. reflexivity. Qed."
# The file of each control, its one change there and the answers that the changed check gives.
CONTROLS = {
    "unchecked": ("Address", "if a <? address_space then", "if true then", "[Some 0; Some 2147483648; "
                  "Some 72057594037927935; Some 72057594037927936; Some 72057596185411584; Some 2147483648]"),
    "empty": ("Region", "(0 <? extent_size e) && ", "", "[true; true; true; true; false; false]"),
    "wrap": ("Region", "extent_end e <=? address_space", "extent_end e mod 2 ^ 64 <=? address_space",
             "[true; true; true; false; false; true]"),
    "touching": ("Disjoint", "(extent_start y) <? N.min", "(extent_start y) <=? N.min",
                 "[true; false; false; false; false; false; false; false; false]"),
    "overlap": ("Disjoint", "(extent_start y) <? N.min", "(extent_start y) + 1 <? N.min",
                "[true; true; true; true; true; true; false; false; false]"),
    "alias": ("Disjoint", "fold_left (fun l r => flat_map (split_at r) l) m [x].", "[x].",
              "[true; true; true; true; true; false; false; true; true]"),
    "shifted": ("Representable", "(extent_start e mod extent_size e =? 0)", "true",
                "[true; true; true; true; true; true; false; false; false]"),
    "uneven": ("Representable", "(extent_size e =? 2 ^ N.log2 (extent_size e))", "true",
               "[true; true; true; true; false; false; false; true; false]"),
    "small": ("Representable", "(8 <=? extent_size e)", "(4 <=? extent_size e)",
              "[true; true; true; true; false; false; true; false; false]"),
    "oversized": ("Representable", "is_region e && ", "",
                  "[true; true; true; true; false; false; false; false; true]"),
    "strict": ("Representable", "(8 <=? extent_size e)", "(8 <? extent_size e)",
               "[false; true; true; true; false; false; false; false; false]"),
    "executable": ("Rights", "read && negb (write && execute)", "read",
                   "([true; true; true; true; true; false; false; false; false; false; false; false; false; false], "
                   "[27; 25; 29; 0; 0])"),
    "writeonly": ("Rights", "read && negb", "(read || write) && negb",
                  "([true; true; true; true; false; true; false; false; false; false; false; false; false; false], "
                  "[27; 25; 29; 0; 0])"),
    "locked": ("Rights", "negb (has 7) && ", "",
               "([true; true; true; true; false; false; false; false; true; false; false; false; false; false], "
               "[27; 25; 29; 0; 0])"),
    "readonly": ("Rights", "negb (write && execute)", "xorb write execute",
                 "([true; false; true; true; false; false; false; false; false; false; false; false; false; false], "
                 "[27; 25; 29; 0; 0])"),
    "overgrant": ("Rights", "may ExecuteOp in", "may ExecuteOp || may WriteOp in",
                  "([true; true; true; true; false; false; false; false; false; false; false; false; false; false], "
                  "[31; 25; 29; 0; 0])"),
    "flipped": ("Encoder", "(add_vec_int (shiftr size 3) (-1))",
                "(xor_vec (add_vec_int (shiftr size 3) (-1)) (Z_to_bv 64 1))",
                "[Some (536870913, [false; true; true; true]); Some (536871422, [false; false; false; false]); "
                "Some (18014398509481470, [false; false; false; false]); "
                "Some (9007199254740990, [false; false; false]); None; None; None]"),
    "doubled": ("Encoder", "shiftr size 3", "shiftr size 2",
                "[Some (536870913, [false; true; true; true]); Some (536871935, [false; true; true; true]); "
                "Some (18014398509481983, [true; true; true; true]); "
                "Some (18014398509481983, [true; true; true]); None; None; None]"),
    "narrow": ("Encoder", "shiftr start 2", "shiftr (and_vec start (Z_to_bv 64 0xffffffff)) 2",
               "[Some (536870912, [false; true; true; false]); Some (536871423, [false; true; true; false]); "
               "Some (1073741311, [false; false; false; false]); "
               "Some (9007199254740991, [true; true; false]); None; None; None]"),
    "capped": ("Encoder", "if representable_region e then",
               "if representable_region e && (extent_size e <? address_space) then",
               "[Some (536870912, [false; true; true; false]); Some (536871423, [false; true; true; false]); "
               "Some (18014398509481471, [false; true; true; false]); None; None; None; None]"),
    "hidden": ("Decoder", "| _, _ => None", "| _, _ => Some Inactive",
               f"[{OPEN}; Some Inactive; Some Inactive; Some Inactive; Some Inactive; Some Inactive; {REFUSED}]"),
    "zeroed": ("Decoder", "| false, false => Some Inactive",
               "| false, false => if (bv_unsigned v =? 0)%Z then Some Inactive else None",
               f"[{OPEN}; Some Inactive; None; None; None; None; {REFUSED}]"),
    "grained": ("Readback", "(extent_size e =? extent_size e')%N", "true",
                "[true; true; true; true; true; false; false; false; false; false; false; false; false]"),
    "extra": ("Readback", "(seq 0 (Z.to_nat sys_pmp_count))", "(seq 0 (length asked))",
              "[true; true; true; true; false; true; true; true; false; false; false; false; false]"),
}


def sources(control):
    """A control leaves out the files after the one that it breaks. The one of K0.11 breaks what all of these import."""
    names = list(THEOREMS)
    if control == "match":
        return {}
    if control not in CONTROLS:
        return {name: Path(f"proof/k1/{name}.v").read_text() for name in names}
    broken, old, new, _ = CONTROLS[control]
    found = {name: Path(f"proof/k1/{name}.v").read_text() for name in names[:names.index(broken) + 1]}
    require(found[broken].count(old) == 1, "expected one place to change")
    found[broken] = found[broken].replace(old, new)
    return found


def only_table(name, source, code, output, fixed, changed):
    """Accept only that the table of the file has the answers `changed` instead of the fixed ones."""
    lines = source.splitlines()
    require(lines.count(TABLE) == 1, "missing fixed table")
    start = TABLE.index("reflexivity")
    wanted = (f'File "./{name}.v", line {lines.index(TABLE) + 1}, characters {start}-{start + 11}: Error: '
              f'Unable to unify "{fixed}" with "{changed}".')
    require(code == 1 and " ".join(output.split()) == wanted, f"{name}: expected only the table to fail")


def rejection(control, name, source, code, output):
    only_table(name, source, code, output, ANSWERS[name], CONTROLS[control][3])


def add(verifier, control):
    """Put these files in front of the others. They import the definitions of K0.11, which have to come first."""
    own = sources(control)
    broken = CONTROLS[control][0] if control in CONTROLS else None
    closed = [theorem for name in own if name != broken for theorem in THEOREMS[name].split()]
    return k11_rocq.join(verifier, PROOF, own, ["-R", "../k11", "K11", "-R", ".", "K1"], closed,
                         {name: (change[0],) for name, change in CONTROLS.items()}, rejection)
