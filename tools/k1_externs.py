"""Extend K0.12's open Section with the shared definitions and stage K1."""

import re

from k03_externs import TOKEN
from k03_verify import require
import k05_externs as k05
import k07_externs as k07
import k09_externs as k09
import k11_rocq
import k12_externs as k12
import k12_verify
import k1_rocq
import k1_slot

PRIOR = k12_verify.step(None)
K1 = (*k1_rocq.THEOREMS, *k1_slot.THEOREMS)
# The fixed file of K1.12, with the names in it that take functions as arguments.
FIXED = {"CommitObligations": """try_step commit_after commit_stays commit_until commit_history contained_stays
    contained_exception contained_denial contained_branch commit_switch commit_histories""".split()}
# A later import can hide these under SailStdpp.Values and Corelib.ssr.ssreflect.
RENAME = {"result_bind": "k1_result_bind", "unlocked": "k1_unlocked"}
PACK = "@existT Type (fun T => T) _"  # Inference fails on switch_zero_packs.


def rename(text):
    return TOKEN.sub(lambda m: RENAME.get(m[0], m[0]), text)


def generate(model, sources):
    require(sources.keys() == {*PRIOR.MODULES, *k11_rocq.MODULES, *K1} and FIXED.keys() <= set(K1),
            "unexpected proof files")
    prior = k12.combine(model, {name: sources[name] for name in PRIOR.MODULES})
    included = set(PRIOR.MODULES) - {key.removeprefix("Universal") for key in PRIOR.driver.RESTATED}
    new = {name: rename(sources[name]) for name in (*k11_rocq.MODULES, *K1) if name not in FIXED}
    new["Sample"] = new["Sample"].replace("#[export] ", "#[local] ")
    # Report the additional definitions used by the fixed file. The proofs already have reports.
    known = set(re.findall(r"^About (\w+)\.", prior["Universal"], re.M))
    known.update(key for text in new.values() for key in k05.reports(text))
    extra = [rename(key) for keys in FIXED.values() for key in keys if rename(key) not in known]
    combined = k07.extend(prior["Universal"], new, included, new, extra, "Read_plain, Write_plain, Exception")
    return prior | {"Universal": k09.gather(combined, PACK)}


def restate(name, source, externals, taken):
    """Apply the constants to fresh variables in exactly the order reported by Rocq."""
    bound = {rename(key): taken[rename(key)] for key in FIXED[name]}
    return k07.restate(name, rename(source), externals, bound)
