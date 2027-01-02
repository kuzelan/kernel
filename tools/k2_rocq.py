"""The manifest proofs and the two tables of cases in docs/k2-manifest.md."""

from pathlib import Path

import k1_rocq
import k11_rocq

PROOF = Path("build/k2")
# In import order. Each theorem must be closed.
THEOREMS = {
    "Outline": "outline_complete single_owners checked_fitting",
    "Writer": "writer_answers shaped_manifest outline_written manifest_length input_clause contents_unseen",
    "Examples": """roomy_fits least_valid larger_supported larger_valid restricted_valid sample_premises
        larger_unapproved restriction_unseen least_words larger_words first_bytes""",
    "Parser": "parser_answers least_parsed numbered_parsed manifest_word_bound parsed_bounds",
    "RoundTrip": """number_of_low low_of_number read_block written_values values_written parsed_values
        outline_returned manifest_parsed access_word_unique prefix_shape candidate_parsed supported_parsed""",
    "OneImage": "same_input same_program one_candidate image_sample",
}


def parsed(*accepted):
    """The numbers of the strings the parser accepts, in the table of fifteen cases."""
    return "[" + "; ".join("true" if i in accepted else "false" for i in range(1, 16)) + "]"


ANSWERS = {
    "Writer": "[(true, 448, true, true); (false, 448, false, true); (false, 456, false, true); "
              "(false, 464, false, true); (false, 448, false, true); (false, 0, false, false)]",
    "Parser": parsed(1),
}
CONTROLS = {
    "whitewash": ("Writer", "shape_words C", "shape_words production",
                  "[(true, 448, true, true)" + "; (false, 448, true, false)" * 5 + "]"),
    "overlong": ("Parser", "Nat.eqb (length l) 448", "Nat.leb 448 (length l)", parsed(1, 6, 7)),
    "zerofill": ("Parser", "Nat.eqb (length l) 448", "Nat.leb (length l) 448", parsed(1, 4, 5)),
    "unmeasured": ("Parser", "; (1, 448)", "", parsed(1, 2, 3)),
    "rerouted": ("Parser", "(7, 0); (8, 2); (9, 1); (10, 2);", "", parsed(1, 11, 12)),
    "overmapped": ("Parser", "; (11, 0x3028000000); (12, 0x18140000000); (13, 0xc0a01200000)", "", parsed(1, 13, 14)),
}


def sources(control):
    if control == "match" or control in k1_rocq.CONTROLS:
        return {}
    return k1_rocq.table_sources("k2", THEOREMS, CONTROLS.get(control))


def rejection(control, name, source, code, output):
    k1_rocq.only_table(name, source, code, output, ANSWERS[name], CONTROLS[control][3])


def add(verifier, control):
    own = sources(control)
    broken = CONTROLS[control][0] if control in CONTROLS else None
    closed = [theorem for name in own if name != broken for theorem in THEOREMS[name].split()]
    return k11_rocq.join(verifier, PROOF, own, ["-R", "../k11", "K11", "-R", "../k1", "K1", "-R", ".", "K2"],
                         closed, {name: (change[0],) for name, change in CONTROLS.items()}, rejection)
