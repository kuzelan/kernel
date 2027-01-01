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

IMAGES = {"slot_image": k1_image.SLOT, "switch_image": k1_image.SWITCH, "commit_image": k1_image.COMMIT}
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
COMMIT_THEOREMS = {
    "CommitCode": "commit_encodes commit_place commit_switch_at",
    "CommitSteps": "follows_after commit_active commit_call",
    "MachineException": """commit_kept_frame commit_kept_trans commit_trap_mie commit_trap_event commit_delegate
        commit_fault machine_exception""",
    "DeniedFetch": "fetch_cases denied_no_bus denied_active denied_call",
    "Containment": """commit_loop_kept commit_guard_frame contained_denial contained_next contained_stays
        contained_wrong contained_branch contained_exception""",
    "CommitInstructions": """commit_private commit_mark commit_pc commit_offset commit_vector commit_copy commit_upper
        commit_low commit_shift commit_number commit_equal commit_link commit_return""",
    "CommitStart": """commit_append commit_step commit_begin commit_next commit_packs commit_go commit_other
        commit_start""",
    "Commit": """commit_guard_at commit_early_frame commit_before commit_inputs commit_finish commit_during
        commit_final commit_switch""",
    "Histories": "commit_histories",
    "CommitObligations": "containment_required switch_required histories_required",
    "CommitFiles": "",
    "CommitSamples": "",
    "CommitRuns": "commit_answers",
    "HistoryRuns": "history_answers",
    "CommitPlaced": "commit_linked commit_witness",
}
THEOREMS = SLOT_THEOREMS | SWITCH_THEOREMS | COMMIT_THEOREMS
# The theorems that use functions which the model leaves undefined: about one instruction, and about whole calls. The
# others use none, except that a fetch alone uses plat_term_write.
EXECUTED = """masked_acts does_get_address does_get_bytes does_put_address does_switch_off does_switch_on does_byte_mask
    does_shift_mask does_shift_byte does_keep_byte does_compare does_return
    pmp_write_csr pmp_put_address pmp_compare pmp_put_bytes switch_read denied_active
    commit_mark commit_pc commit_offset commit_vector commit_copy commit_upper commit_low commit_shift commit_number
    commit_equal commit_link commit_return""".split()
CALLED = """masked_call follows_app follows_last follow_word follow_compare check_exact follow_lanes sets_slot
    slot_programmed slot_setting goes_to stays_stuck branch_fails runs_answers
    pmp_join pmp_one pmp_follow_word pmp_follow_lanes
    switch_bne switch_branch switch_pair switch_pairs switch_check switch_group switch_addresses switch_set
    switch_finish switch_installs switch_role switch_answers
    follows_after commit_active commit_call denied_call contained_denial contained_next contained_stays
    contained_wrong contained_branch commit_append commit_step commit_begin commit_next commit_go
    commit_start commit_before commit_finish commit_final commit_switch commit_histories
    containment_required switch_required histories_required
    commit_answers history_answers""".split()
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
COMMIT_CONTROLS = {
    "unmarked": [("csrrw zero, mscratch, zero", "csrrs zero, mscratch, zero")],
    "oldvec": [("csrrw zero, mtvec, t1", "csrrs zero, mtvec, zero")],
    "markfirst": [("jal ra, .Lswitch\n    csrrw zero, mscratch, t3", "csrrw zero, mscratch, t3\n    jal ra, .Lswitch")],
    "anyrole": [("bne t0, t3, stop", "bne t3, t3, stop")],
    "noclear": SWITCH_CONTROLS["retained"][0][:1],
    "accrue": SWITCH_CONTROLS["retained"][0],
}
CONTROLS = {case: edits for case, (edits, _) in (SLOT_CONTROLS | SWITCH_CONTROLS).items()} | COMMIT_CONTROLS
BROKEN = {**dict.fromkeys(SLOT_CONTROLS, ("Placed",)), **dict.fromkeys(SWITCH_CONTROLS, ("SwitchRuns",)),
          **dict.fromkeys(COMMIT_CONTROLS, ("CommitRuns", "HistoryRuns"))}

# One letter per change in the eight probes, as in docs/k1-commit.md.
VIEWS = dict(O=0, A=53000000, B=530000, S=5311, U=53005311, T=53535311)


def answer(pc, marker, views):
    return f"({pc}, {marker}, true, [{'; '.join(str(VIEWS[v]) for v in views)}])"


def commit_table(control):
    """The ordinary run, 46 injections, lock at 88 and 14 starts at branches or stop."""
    middle, final = {"noclear": ("S", "SA"), "accrue": ("S", "SU")}.get(control, ("SO", "SOA"))
    done = answer(256, 1, final)
    injections = []
    for n in range(46):
        if n < 4 or control == "oldvec":
            injections.append(f"Some (true, {done})")
            continue
        marker = 1 if n >= 44 else 3 if control == "unmarked" else 0
        if control == "markfirst" and n >= 11:
            marker = 1
        # Moving the call delays the clear and the installation by one call.
        k = n - (control == "markfirst")
        views = "S" if k < 12 else middle if k < 22 else final
        injections.append(f"Some (false, {answer(84, marker, views)})")
    locked = answer(88 if control == "oldvec" else 84, {"unmarked": 3, "markfirst": 1}.get(control, 0), "S")

    def branch(pc, counts="111"):
        return f"Some ({pc}, 0, true, [5311], [{'; '.join(counts)}])"

    branches = [branch(88 if control == "anyrole" else 84), branch(148 if control == "accrue" else 216),
                *[branch(216)] * 9, branch(84, "011"), branch(216) if control == "accrue" else branch(84, "101"),
                branch(84, "000")]
    return f"(Some {done}, [{'; '.join(injections)}], Some {locked}, [{'; '.join(branches)}])"


def history_table(control):
    views = {"noclear": ("OA", "AS", "SB", "BA", "A"), "accrue": ("OA", "AU", "UT", "T", "T")}
    cycle = [answer(256, role, trail) for role, trail in
             zip((1, 3, 2, 1, 1), views.get(control, ("OA", "AOS", "SOB", "BOA", "AOA")), strict=True)]
    marker = 1 if control == "unmarked" else 0
    wrong = [cycle[0], answer(84, marker, "A")]
    injected = answer(84, 3 if control == "markfirst" else marker,
                      "A" if control in ("markfirst", "noclear", "accrue") else "AO")
    rows = [cycle, cycle[:3] if control == "anyrole" else wrong,
            cycle[:3] if control == "oldvec" else [cycle[0], injected], cycle[:2] if control == "anyrole" else wrong]
    return "[" + "; ".join("[Some " + "; Some ".join(row) + "]" for row in rows) + "]"


def table(name, control):
    """The answers as Rocq prints them, once for each of the two files."""
    if name in ("CommitRuns", "HistoryRuns"):
        row = commit_table(control) if name == "CommitRuns" else history_table(control)
        return f"[{row}; {row}]"
    answers, controls = (ANSWERS, SLOT_CONTROLS) if name == "Placed" else (SWITCH_ANSWERS, SWITCH_CONTROLS)
    runs = answers | (controls[control][1] if control else {})
    if name == "Placed":
        row = "; ".join(f"Some ({end}, {slots}, {trail})" for end, slots, trail in runs.values())
        row = row.replace("), (", "); (")
    else:
        row = "; ".join(f"Some ({end}, {str(match).lower()}, [{'; '.join(map(str, views))}])"
                        for end, match, views in runs.values())
    return f"[[{row}]; [{row}]]"


def assembly(routine, control):
    source = routine.source.read_text()
    for old, new in CONTROLS.get(control, ()):
        require(source.count(old) == 1, "expected one place to change")
        source = source.replace(old, new)
    return source


def rejection(control, name, source, code, output):
    k1_rocq.only_table(name, source, code, output, table(name, None), table(name, control))


def add(verifier, control):
    """Put the routines after K0. Build through the last table the control breaks."""
    if control not in (None, *CONTROLS):
        return verifier
    step = verifier.driver
    names, broken = list(THEOREMS), BROKEN.get(control, ())
    if control:
        names = names[:names.index(broken[-1]) + 1]
    images = {name: image for name, image in IMAGES.items() if image.FILES.stem in names}
    changes = {name: control if control in image.changes else None for name, image in images.items()}
    folders = ((k05.MODEL, "Riscv"), (k05.PROOF, "K05"), (k06.PROOF, "K06"), (k07.PROOF, "K07"), (k09.PROOF, "K09"),
               (k10.PROOF, "K10"), (k11_rocq.PROOF, "K11"))

    def sources(*linked):
        prior = step.sources(*linked[:-len(images)])
        files = dict(zip((image.FILES.stem for image in images.values()), linked[-len(images):], strict=True))
        return prior | {name: files[name].decode() if name in files else Path(f"proof/k1/{name}.v").read_text()
                        for name in names}

    def command(name, cache, lean, root):
        if name in images:
            extra = [] if name == "slot_image" else [images[name].source.stem]
            return Path("."), [sys.executable, "-I", "-B", "tools/k1_image.py", lean, cache / k05.ZIG, *extra]
        if name not in THEOREMS:
            return step.command(name, cache, lean, root)
        libraries = [word for path, library in folders for word in ("-R", root / path, library)]
        if name not in SLOT_THEOREMS:
            libraries.extend(["-R", root / k12.PROOF, "K12"])
        return k1_rocq.PROOF, [cache / SWITCH / "bin/rocq", "c", "-q", *libraries, "-R", ".", "K1", name + ".v"]

    def rejected(control, name, *found):
        (rejection if name in THEOREMS else step.rejection)(control, name, *found)

    def dependencies(arguments, _):
        found = verifier.dependencies(arguments, None)
        for theorem in " ".join(THEOREMS[name] for name in names if name not in broken).split():
            found[theorem] = set(arguments) if theorem in CALLED else set()
            if theorem in EXECUTED:
                found[theorem] = set(arguments) - {"valid_reservation"}
            if theorem in ("masked_fetch", "denied_no_bus"):
                found[theorem] = {"plat_term_write"}
        return found

    def assemblies(_):
        result = step.assemblies(None)
        for name, image in images.items():
            case = changes[name]
            if image.includes:
                change = case in ("noclear", "accrue")
                result[image.includes[0]] = assembly(k1_image.SWITCH, case if change else None)
                if change:
                    case = None
            result[image.source] = assembly(image, case)
        return result

    driver = SimpleNamespace(**vars(step) | dict(
        CONTROLS=step.CONTROLS | BROKEN, command=command, sources=sources, rejection=rejected, assemblies=assemblies,
        IMAGES=step.IMAGES | {name: (image, image.OUT) for name, image in images.items()},
        cases=lambda _: step.cases(None) | {name: case or "normal" for name, case in changes.items()}))
    return SimpleNamespace(driver=driver, MODULES=(*verifier.MODULES, *names), dependencies=dependencies)
