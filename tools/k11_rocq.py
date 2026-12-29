"""K0.11's definitions in Rocq, in front of the machine proofs that tools/proofs.py checks."""

from pathlib import Path
from types import SimpleNamespace

from k03_pins import SWITCH
from k03_verify import require
import k05

PROOF = Path("build/k11")
MODULES = ("Shared", "Handoff", "Sample", "Facts", "Instances")
# Every theorem that has to be there. A list read from the files would shrink with them.
THEOREMS = """
    matched_checked mismatched_checked authority_exact write_confined peer_denied kernel_devices_denied
    accepted_split diagnostic_split fault_split table_formed mismatch_formed grants_free every_part
    holds_address_spec parts_apart assemble_byte assemble_holds handed_over_words loaded_byte empty_page
    loaded_entry content_short structural_exists shared_free branches mismatch_not_approved diagnostic_refused
    pad_beyond same_content fault_refused images_apart accepted_supported one_image linked_unique manifest_valid
    buildable supported_accepted platform_free entry_envelope user_work deadline_fits approved_iff_granted
    unseen_free clause_refusals idle_refused production_valid valid_refused grant_length grants_length
    value_length row_length example_sized sized_fails number_byte_injective grant_injective value_injective
    padded_equal example_faithful faithful_fails example_distinct distinct_fails example_priced priced_fails
    example_supported supported_fails example_nonempty nonempty_fails example_ids linked_fails image_accepted
    linked_bytes linked_data builder_fails read_word entry_fails envelope_fails structural_fails
    example_diagnostic diagnostic_fails fault_fails example_alike alike_empty mismatch_unseen steady beats
    env_fails ticks_steady example_derived derived_fails structural_start pc_after early toy_runs example_boots
    some_start met_start slow_fails stuck_fails frozen_fails picky_fails pending_structural target_fails stall_fails
""".split()
# The production condition, put into the shared premise on grants.
BEFORE = "Some g => fst g < 256 /\\ snd g < 256 | None"
AFTER = "Some g => fst g < 256 /\\ snd g < 256 /\\ g = matching x k | None"
# The end of Sample.v. The first theorem has to hold, and only the grants are left for the last step of the second.
COMPANIONS = """\
Theorem matched_checked : Checked example_profile production.
Proof.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))); [decided | reflexivity | decided | decided | decided |].
  decided.
Qed.
Print Assumptions matched_checked.

(* The mandatory control has to fail here, in the last step. *)
Theorem mismatched_checked : Checked example_profile (mismatched Case6).
Proof.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))); [decided | reflexivity | decided | decided | decided |].
  decided.
Qed.
Print Assumptions mismatched_checked.
"""


def sources(control):
    """The files in import order. The control stops at Sample.v, because it breaks theorems of the later ones."""
    match = control == "match"
    found = {name: Path(f"proof/k11/{name}.v").read_text() for name in MODULES[:3 if match else None]}
    if match:
        require(found["Shared"].count(BEFORE) == 1, "expected one shared premise on grants")
        found["Shared"] = found["Shared"].replace(BEFORE, AFTER)
    return found


def rejection(source, code, output):
    """Accept only that matched_checked holds and that the grants of mismatched_checked are decided to be false."""
    require(source.endswith(COMPANIONS), "missing fixed proof")
    last = source.count("\n") - 2
    require(code == 1 and output == f'Closed under the global context\nFile "./Sample.v", line {last}, characters '
            '2-9:\nError: Unable to unify "true" with "false".\n\n', "expected only the grant part to fail")


def add(verifier, control):
    """verifier has the names that proofs.replay needs for the other proofs. Return the same names for all proofs."""
    step, own = verifier.driver, sources(control)

    def command(name, cache, lean, root):
        if name not in own:
            return step.command(name, cache, lean, root)
        return PROOF, [cache / SWITCH / "bin/rocq", "c", "-q", "-R", root / k05.MODEL, "Riscv", "-R", ".", "K11",
                       name + ".v"]

    def reject(control, name, source, code, output):
        if name in own:
            rejection(source, code, output)
        else:
            step.rejection(control, name, source, code, output)

    def dependencies(arguments, control):
        """No theorem about the definitions may use anything unproved, not even a function of the model."""
        # The control rejects the first file with theorems and leaves out the others.
        closed = [] if control == "match" else THEOREMS
        return verifier.dependencies(arguments, control) | dict.fromkeys(closed, set())

    driver = SimpleNamespace(**vars(step) | dict(
        CONTROLS={**step.CONTROLS, "match": ("Sample",)}, FOLDERS=(PROOF, *step.FOLDERS), command=command,
        sources=lambda *linked: own | step.sources(*linked), rejection=reject))
    return SimpleNamespace(driver=driver, MODULES=(*own, *verifier.MODULES), dependencies=dependencies)
