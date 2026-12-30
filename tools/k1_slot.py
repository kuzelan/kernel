"""K1.8's routine, its proofs and its controls. They come after the machine proofs of K0, which they import."""

from pathlib import Path
import sys
from types import SimpleNamespace

from k03_pins import SWITCH
from k03_verify import require
import k05
import k06
import k07
import k09
import k10
import k1_image
import k1_rocq
import k11_rocq

LINKED = "SlotFiles"  # the bytes of the linked files, which k1_image.py writes
# The files in import order, with every theorem that has to be there.
THEOREMS = {
    "Masked": """result_serves fetch_same result_step nothing_taken masked_fetch masked_acts samples_timer counts_or_not
        after_retiring masked_kept updated_alike masked_call""",
    "Unlocked": "no_partial unlocked_fetch",
    "Packed": """entry_after same_entries entry_unchanged byte_bits lane_word_value lane_word_packs lane_of packs_same
        packs_ext ones_bits lane_cleared lane_filled lane_kept ret_same stored_when_free written_settled eight_packed
        bytes_read bytes_written address_written address_read does_get_address does_get_bytes does_put_address placed_in
        then_reads_serves does_switch_off does_switch_on""",
    "Code": "slot_encodes",
    "Routine": """does_byte_mask does_shift_mask does_shift_byte does_keep_byte does_compare aligned_bits does_return
        follows_app follows_last midway_start midway_kept midway_same in_place follow_word lane_word_same follow_compare
        check_exact lanes_are lanes_filter lanes_touch lanes_stored follow_lanes byte_settled entry_twice unlocked_word
        sets_slot slot_programmed slot_setting""",
    "Stuck": "goes_to stays_stuck branch_fails",
    LINKED: "",
    "Placed": "runs_answers linked_words alone_placed change_asked",
}
# The theorems that use functions which the model leaves undefined: about one instruction, and about whole calls. The
# others use none, except that masked_fetch uses plat_term_write.
EXECUTED = """masked_acts does_get_address does_get_bytes does_put_address does_switch_off does_switch_on does_byte_mask
    does_shift_mask does_shift_byte does_keep_byte does_compare does_return""".split()
CALLED = """masked_call follows_app follows_last follow_word follow_compare check_exact follow_lanes sets_slot
    slot_programmed slot_setting goes_to stays_stuck branch_fails runs_answers""".split()
# The eight runs: where each ends, the byte and the address of slots 0 to 2, and those of slot 1 each time they change.
PAGE, LOW, OLD, HIGH = 0x200001ff, 0x200005ff, 0x20000000, 0x20000bff
SET = [(0x19, OLD), (0, OLD), (0, PAGE), (0x1b, PAGE)]
EARLY = [(0x19, OLD), (0, OLD), (0x1b, OLD), (0x1b, PAGE)]
ANSWERS = {
    1: (256, [(0x1d, LOW), (0x1b, PAGE), (0x19, HIGH)], SET),
    2: (256, [(0x1d, LOW), (0, 0), (0x19, HIGH)], [(0x19, OLD), (0, OLD), (0, 0)]),
    3: (256, [(0, 0), (0x1d, PAGE), (0, 0)], [(0, 0), (0, PAGE), (0x1d, PAGE)]),
    4: (48, [(0, 0), (0x80, 0), (0, 0)], [(0x80, 0)]),
    5: (48, [(0, 0), (0x1b, 0), (0, 0)], [(0, 0), (0x1b, 0)]),
    6: (48, [(0, 0), (0x1b, 5), (0x89, 7)], [(0, 5), (0x1b, 5)]),
    7: (48, [(0x1d, LOW), (0x1b, PAGE), (0x1b, HIGH)], SET),
    8: (256, [(0, 0), (0x1b, PAGE), (0x1b, 0)], [(0, 0), (0, PAGE), (0x1b, PAGE)]),
}
# The changed lines of each control and the answers that change with them, at both bases.
CONTROLS = {
    "lane": ([("slli t0, t0, 8 ", "slli t0, t0, 16 "), ("slli t1, a1, 8 ", "slli t1, a1, 16 ")], {
        1: (256, [(0x1d, LOW), (0x19, PAGE), (0x1b, HIGH)], [(0x19, OLD), (0x19, PAGE)]),
        2: (256, [(0x1d, LOW), (0x19, 0), (0, HIGH)], [(0x19, OLD), (0x19, 0)]),
        3: (256, [(0, 0), (0, PAGE), (0x1d, 0)], [(0, 0), (0, PAGE)]),
        4: (256, [(0, 0), (0x80, 0), (0x1b, 0)], [(0x80, 0)]),
        5: (48, [(0, 0), (0, 0), (0x1b, 0)], [(0, 0)]),
        6: (48, [(0, 0), (0, 5), (0x89, 7)], [(0, 5)]),
        7: (48, [(0x1d, LOW), (0x19, PAGE), (0x1b, HIGH)], [(0x19, OLD), (0x19, PAGE)]),
        8: (256, [(0, 0), (0, PAGE), (0x1b, 0)], [(0, 0), (0, PAGE)])}),
    "early": ([("csrrw zero, pmpaddr1, a0\n    csrrs zero, pmpcfg0, t1  ",
                "csrrs zero, pmpcfg0, t1\n    csrrw zero, pmpaddr1, a0  ")], {
        1: (*ANSWERS[1][:2], EARLY), 7: (*ANSWERS[7][:2], EARLY),
        3: (*ANSWERS[3][:2], [(0, 0), (0x1d, 0), (0x1d, PAGE)]),
        8: (*ANSWERS[8][:2], [(0, 0), (0x1b, 0), (0x1b, PAGE)])}),
    "blind": ([("bne t2, a0, fail", "bne t2, t2, fail")], {n: (256, *ANSWERS[n][1:]) for n in (5, 6)}),
    "always": ([("bne t2, a0, fail", "beq t2, t2, fail")], {n: (48, *ANSWERS[n][1:]) for n in (1, 2, 3, 8)}),
}


def table(control):
    """The answers as Rocq prints them, once for each of the two files."""
    runs = ANSWERS | (CONTROLS[control][1] if control else {})
    row = "; ".join(f"Some ({end}, {slots}, {trail})" for end, slots, trail in (runs[n] for n in ANSWERS))
    row = row.replace("), (", "); (")
    return f"[[{row}]; [{row}]]"


def assembly(control):
    source = k1_image.SOURCE.read_text()
    for old, new in CONTROLS[control][0] if control else ():
        require(source.count(old) == 1, "expected one place to change")
        source = source.replace(old, new)
    return source


def rejection(control, name, source, code, output):
    k1_rocq.only_table(name, source, code, output, table(None), table(control))


def add(verifier, control):
    """Put these files after the others. The controls of the other steps leave them out."""
    if control not in (None, *CONTROLS):
        return verifier
    step, image = verifier.driver, "slot_image"
    folders = ((k05.MODEL, "Riscv"), (k05.PROOF, "K05"), (k06.PROOF, "K06"), (k07.PROOF, "K07"), (k09.PROOF, "K09"),
               (k10.PROOF, "K10"), (k11_rocq.PROOF, "K11"))

    def sources(*linked):
        own = {name: Path(f"proof/k1/{name}.v").read_text() for name in THEOREMS if name != LINKED}
        own[LINKED] = linked[-1].decode()
        return step.sources(*linked[:-1]) | {name: own[name] for name in THEOREMS}

    def command(name, cache, lean, root):
        if name == image:
            return Path("."), [sys.executable, "-I", "-B", "tools/k1_image.py", lean, cache / k05.ZIG]
        if name not in THEOREMS:
            return step.command(name, cache, lean, root)
        libraries = [word for path, library in folders for word in ("-R", root / path, library)]
        return k1_rocq.PROOF, [cache / SWITCH / "bin/rocq", "c", "-q", *libraries, "-R", ".", "K1", name + ".v"]

    def rejected(control, name, *found):
        (rejection if name in THEOREMS else step.rejection)(control, name, *found)

    def dependencies(arguments, _):
        found = verifier.dependencies(arguments, None)
        for theorem in " ".join(THEOREMS[name] for name in THEOREMS if not control or name != "Placed").split():
            found[theorem] = set(arguments) if theorem in CALLED else set()
            if theorem in EXECUTED:
                found[theorem] = set(arguments) - {"valid_reservation"}
        return found | {"masked_fetch": {"plat_term_write"}}

    driver = SimpleNamespace(**vars(step) | dict(
        CONTROLS={**step.CONTROLS, **dict.fromkeys(CONTROLS, ("Placed",))}, command=command, sources=sources,
        IMAGES={**step.IMAGES, image: (k1_image, k1_image.OUT)}, rejection=rejected,
        assemblies=lambda _: {**step.assemblies(None), k1_image.SOURCE: assembly(control)},
        cases=lambda _: {**step.cases(None), image: control or "normal"}))
    return SimpleNamespace(driver=driver, MODULES=(*verifier.MODULES, *THEOREMS), dependencies=dependencies)
