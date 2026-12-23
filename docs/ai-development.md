# AI development principles

[Instructions](../AGENTS.md) · [Harness](harness.md) · [Proof rules](proofs.md)

**AI proposes changes. Independent checks determine what we can claim.** The goal of a small increment is to make one new statement true and keep all prior obligations true. Another agent must be able to pick up the work from the repository and recorded evidence without trusting a conversation.

## Who decides what

| Role | Responsibility | Evidence |
| --- | --- | --- |
| Maintainer | Own the intended behaviour, supported configurations, trusted assumptions, release decision and authorised use of external services | Reviewed policy, decisions and exact scope |
| Specification reviewer | Challenge quantifiers, premises, missing observations, progress and vacuity before seeing a proposed proof | A distinguishing case, or explicit reasoning about why the claim has the intended strength |
| Implementer | Keep the change small, prove the implementation against the fixed requirement and reproduce failures | Implementation, proof terms, tests and clean replay instructions |
| Independent reviewer | Read the original requirement and changed candidate, rerun the critical checks in a fresh environment and question the trusted boundary | Separate findings with locations, reproducible evidence and proposed corrections |
| Proof checker | Check the actual formal statements under the pinned semantics | Named checked theorems, dependencies, assumptions and diagnostics |

A fresh AI session can challenge a specification or review a diff. Record its model, inputs, tool access and limitations. A text-only review counts as a design critique. A second model reading the same summary cannot establish independent reproduction. Keep acceptance with the maintainer. If independent review is unavailable, continue useful work and record it as provisional.

### Evidence ownership

One person or agent writes the step record at a time. The implementer maintains `evidence/<ID>.md` and may set only **open** or **provisional**. The reviewer produces separate findings and replay evidence, referenced from the record. On handoff, the human maintainer takes ownership of the decision, settles disagreements, decides whether the review is sufficient and alone may mark the step **accepted** or **superseded**. Return ownership to the implementer for further work on a new version. Preserve previous decisions.

A fresh AI session qualifies as an independent technical reviewer when it did not author the candidate, receives the requirements and complete inputs, independently checks the claim, performs the required clean replay and records the checks and limitations. Disclose shared models and toolchains as possible common sources of error. Merely repeating the author's commands without a specification challenge or relying on their logs is insufficient. For example, after an AI implements K0.1 and a separate AI reproduces its proof and controls, the record stays provisional until the maintainer reviews both records and decides.

## Working agreement

1. **Freeze the question.** Name the step, permitted paths, existing behaviour, proof layer, comparison policy, public and private observations, success and failure conditions. Write down who establishes each premise. Include a nontrivial accepted case. A theorem that assumes the result, excludes every realistic deployment or ignores a relevant output leaves the claim open.
2. **Keep the oracle independent.** Derive expectations from the reviewed requirement. Avoid sharing a generator, decoder or source of authority between implementation and reference when that could hide the same error. When the specification is wrong, keep the failing example, explain the change, get independent scrutiny, and replay affected proofs from the new version.
3. **Separate experiments from acceptance.** One writer per file. Divide independent work by agreed interfaces. Keep toolchain experiments, mock services and diagnostic images clearly labelled. Never allow a changed fixture, weakened assertion, ignored exception, unchecked lemma, skipped test, timeout or unreviewed trust expansion to make a gate pass.
4. **Require a failure for the right reason.** Decide the distinguishing witness before running a mutation. Alter one relevant behaviour in a disposable copy. Inspect the semantic outcome and the expected rejected obligation. A syntax error, unrelated crash, stale log or different hash is insufficient. Restore the original and replay in a fresh copy. Retain the smallest useful counterexample.
5. **Connect each layer.** Distinguish tested, model-proved, source-proved, linked-instruction-proved, observed on a target and assumed. State the evidence separately for safety, confidentiality and progress. For a new invariant, supply its boot case, step preservation and failure cases. For a two-run property, record both inputs and which choices may be paired.
6. **Check what changed.** Inspect the complete diff and new files, verifier settings, build flags, dependencies, test discovery and the final axiom list. Compare claim names and counts with the intended set. Recheck dependants after changes to the contract, platform, tools or proof. Changes to the harness require controls against its own mistakes.
7. **Limit what leaves the machine.** Use synthetic fixtures. Inspect an exact allowlist before sending a review bundle. Honour the authorised account, project and purpose. Exclude secrets, raw logs, local settings and unrelated files. Do not grant reviewers execution or write access when a text review is sufficient.
8. **Leave a usable record.** Give the next person the exact inputs, what changed, commands, checked claims, known failures, unresolved assumptions and next smallest experiment. Use the [record fields](proofs.md#record-format). Make the evidence reproducible after the chat is gone.

## Review prompts

**Before implementation** — Given the requirement and proposed statement, find a behaviour that satisfies the statement but violates the requirement. Check that legitimate deployments exist, arbitrary inputs remain covered and no premise assumes a later result. Identify the smallest control that distinguishes the two.

**Before acceptance** — Given the requirement, snapshot, proof and replay instructions, check that the implementation refines the stated behaviour. Identify each external assumption and uncovered path. Reproduce a witness, the named rejection and the restoration. Report severity, location, evidence, minimal fix and residual risk. Clearly distinguish reasoning from executed checks.

## When the process stops

If an authorisation is missing, leave the external action pending and work locally. If a proof fails, reduce the counterexample before adding features. If a tool is unavailable, retain the exact gap. If two reviewers disagree, test the disputed claim against the same requirement and give the evidence to the maintainer for a recorded decision. Never let a delivery date determine the strength of a theorem.
