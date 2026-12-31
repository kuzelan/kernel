"""K1 routines, proofs and controls. They come after the machine proofs of K0, which they import."""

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
import k12

IMAGES = {"slot_image": k1_image.SLOT, "switch_image": k1_image.SWITCH}
LINKED = tuple(image.FILES.stem for image in IMAGES.values())
# The files in import order, with every theorem that has to be there.
SLOT_THEOREMS = {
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
    "SlotFiles": "",
    "Placed": "runs_answers linked_words alone_placed change_asked",
}
SWITCH_THEOREMS = {
    "SwitchCode": "switch_encodes",
    "PmpCalls": """pmp_source pmp_write_csr pmp_put_address pmp_compare pmp_write_bytes pmp_put_bytes pmp_in_place
        pmp_join pmp_one pmp_follow_word pmp_held pmp_follow_lanes""",
    "SwitchCheck": """switch_zero_packs switch_packed switch_test_exact switch_locked switch_place switch_bne
        switch_branch switch_read switch_pair switch_pairs switch_check""",
    "Switch": """switch_replaced switch_input switch_group switch_addresses switch_set switch_count switch_finish
        switch_installs""",
    "SwitchRole": "accepted_unlocked switch_role",
    "SwitchFiles": "",
    "SwitchRuns": "switch_answers",
    "SwitchPlaced": "switch_linked switch_witness",
}
THEOREMS = SLOT_THEOREMS | SWITCH_THEOREMS
# The theorems that use functions which the model leaves undefined: about one instruction, and about whole calls. The
# others use none, except that masked_fetch uses plat_term_write.
EXECUTED = """masked_acts does_get_address does_get_bytes does_put_address does_switch_off does_switch_on does_byte_mask
    does_shift_mask does_shift_byte does_keep_byte does_compare does_return
    pmp_write_csr pmp_put_address pmp_compare pmp_put_bytes switch_read""".split()
CALLED = """masked_call follows_app follows_last follow_word follow_compare check_exact follow_lanes sets_slot
    slot_programmed slot_setting goes_to stays_stuck branch_fails runs_answers
    pmp_join pmp_one pmp_follow_word pmp_follow_lanes
    switch_bne switch_branch switch_pair switch_pairs switch_check switch_group switch_addresses switch_set
    switch_finish switch_installs switch_role switch_answers""".split()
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
SLOT_CONTROLS = {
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
# K1.10 records the final PC offset, the match for the requested role and each change of the eight User probes.
SWITCH_ANSWERS = {
    1: (256, True, [5311, 0, 53000000]),
    2: (256, True, [53000000, 0, 53000000]),
    3: (256, True, [0, 5311]),
    4: (256, True, [53000000, 0, 530000]),
    5: (256, True, [5311, 0, 53000000]),
    6: (128, False, [5311, 0, 53000000]),
    7: (128, False, [3000000, 3500000]),
    8: (128, True, [5311, 0, 53000000]),
    9: (128, False, [5311, 0, 50000000]),
    10: (256, False, [5311, 0, 53000010]),
}
RETAINED = (256, False, [5311, 53005311])
SWITCH_CONTROLS = {
    "retained": ([("csrrw zero, pmpcfg0, zero", "csrrs zero, pmpcfg0, zero"),
                  ("csrrw zero, pmpcfg0, t0", "csrrs zero, pmpcfg0, t0"), ("bne t2, t0, fail", "bne t2, t2, fail")], {
        1: RETAINED, 2: (256, True, [53000000]), 4: (256, False, [53000000, 53530000]),
        6: (128, *RETAINED[1:]), 8: (128, *RETAINED[1:]), 9: (256, False, [5311, 50005311]), 10: RETAINED}),
    "stale": ([("csrrw zero, pmpaddr3, a3", "csrrs zero, pmpaddr3, zero"), ("bne t2, a3, fail", "bne t2, t2, fail")],
              {4: (256, False, [53000000, 0, 3500000])}),
    "upper": ([("csrrw zero, pmpcfg2, zero", "csrrs zero, pmpcfg2, zero"), ("bne t2, zero, fail", "bne t2, t2, fail")],
              {5: RETAINED, 6: (256, *SWITCH_ANSWERS[6][1:])}),
    "bytesfirst": ([("    csrrw zero, pmpcfg0, t0\n", ""),
                    ("csrrw zero, pmpaddr0, a0", "csrrw zero, pmpcfg0, t0\n    csrrw zero, pmpaddr0, a0")], {
        3: (256, True, [0, 5000, 5300, 5310, 5311]), 4: (256, True, [53000000, 0, 3500000, 530000]),
        5: (256, True, [5311, 0, 50000000, 53000000])}),
    "rejectfirst": ([("bne t2, t0, fail", "beq t2, t2, fail")],
                    {n: (128, *SWITCH_ANSWERS[n][1:]) for n in (1, 2, 3, 4, 5, 10)}),
}
CONTROLS = SLOT_CONTROLS | SWITCH_CONTROLS
BROKEN = {**dict.fromkeys(SLOT_CONTROLS, ("Placed",)), **dict.fromkeys(SWITCH_CONTROLS, ("SwitchRuns",))}


def table(name, control):
    """The answers as Rocq prints them, once for each of the two files."""
    answers = ANSWERS if name == "Placed" else SWITCH_ANSWERS
    runs = answers | (CONTROLS[control][1] if control else {})
    if name == "Placed":
        row = "; ".join(f"Some ({end}, {slots}, {trail})" for end, slots, trail in runs.values())
        row = row.replace("), (", "); (")
    else:
        row = "; ".join(f"Some ({end}, {str(match).lower()}, [{'; '.join(map(str, views))}])"
                        for end, match, views in runs.values())
    return f"[[{row}]; [{row}]]"


def assembly(routine, control):
    source = routine.source.read_text()
    for old, new in CONTROLS[control][0] if control else ():
        require(source.count(old) == 1, "expected one place to change")
        source = source.replace(old, new)
    return source


def rejection(control, name, source, code, output):
    k1_rocq.only_table(name, source, code, output, table(name, None), table(name, control))


def add(verifier, control):
    """Put the routines after K0. Each control stops at the table that it breaks."""
    if control not in (None, *CONTROLS):
        return verifier
    step = verifier.driver
    images = {"slot_image": k1_image.SLOT} if control in SLOT_CONTROLS else IMAGES
    changes = {name: control if control in image.changes else None for name, image in images.items()}
    names = list(THEOREMS)
    if control:
        names = names[:names.index(BROKEN[control][0]) + 1]
    folders = ((k05.MODEL, "Riscv"), (k05.PROOF, "K05"), (k06.PROOF, "K06"), (k07.PROOF, "K07"), (k09.PROOF, "K09"),
               (k10.PROOF, "K10"), (k11_rocq.PROOF, "K11"))

    def sources(*linked):
        prior = step.sources(*linked[:-len(images)])
        files = dict(zip((image.FILES.stem for image in images.values()), linked[-len(images):], strict=True))
        return prior | {name: files[name].decode() if name in files else Path(f"proof/k1/{name}.v").read_text()
                        for name in names}

    def command(name, cache, lean, root):
        if name in images:
            extra = ["switch"] if name == "switch_image" else []
            return Path("."), [sys.executable, "-I", "-B", "tools/k1_image.py", lean, cache / k05.ZIG, *extra]
        if name not in THEOREMS:
            return step.command(name, cache, lean, root)
        libraries = [word for path, library in folders for word in ("-R", root / path, library)]
        if name in SWITCH_THEOREMS:
            libraries.extend(["-R", root / k12.PROOF, "K12"])
        return k1_rocq.PROOF, [cache / SWITCH / "bin/rocq", "c", "-q", *libraries, "-R", ".", "K1", name + ".v"]

    def rejected(control, name, *found):
        (rejection if name in THEOREMS else step.rejection)(control, name, *found)

    def dependencies(arguments, _):
        found = verifier.dependencies(arguments, None)
        for theorem in " ".join(THEOREMS[name] for name in names if name not in BROKEN.get(control, ())).split():
            found[theorem] = set(arguments) if theorem in CALLED else set()
            if theorem in EXECUTED:
                found[theorem] = set(arguments) - {"valid_reservation"}
        return found | {"masked_fetch": {"plat_term_write"}}

    driver = SimpleNamespace(**vars(step) | dict(
        CONTROLS=step.CONTROLS | BROKEN, command=command, sources=sources, rejection=rejected,
        IMAGES=step.IMAGES | {name: (image, image.OUT) for name, image in images.items()},
        assemblies=lambda _: step.assemblies(None) | {im.source: assembly(im, changes[n]) for n, im in images.items()},
        cases=lambda _: step.cases(None) | {name: case or "normal" for name, case in changes.items()}))
    return SimpleNamespace(driver=driver, MODULES=(*verifier.MODULES, *names), dependencies=dependencies)
