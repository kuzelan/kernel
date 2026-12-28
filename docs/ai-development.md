# AI-assisted development

[Instructions](../AGENTS.md) · [Harness](harness.md) · [Proof rules](proofs.md)

AI assistants can propose changes or independently review another contributor’s work. The pinned proof checker verifies formal statements under their stated assumptions. The human maintainer approves a change by merging the reviewed PR. Each step should establish one new claim, preserve earlier obligations and leave enough evidence for another contributor to reproduce the result.

## Roles and responsibilities

| Role | Responsibility | Evidence |
| --- | --- | --- |
| Maintainer | Own the intended behaviour, supported configurations, trusted assumptions, release decision and authorised use of external services | Reviewed policy, merged PR and exact scope |
| Specification reviewer | Challenge quantifiers, premises, missing observations, progress and vacuity before seeing a proposed proof | A distinguishing case, or explicit reasoning about why the claim has the intended strength |
| Implementer | Keep the change small, prove the implementation against the fixed requirement and reproduce failures | Implementation, proof terms, tests and clean replay instructions |
| Independent reviewer | Read the original requirement and the complete candidate, rerun the critical checks in a fresh environment and question the trusted boundary | Separate findings with locations, reproducible evidence and proposed corrections |
| Proof checker | Check the actual formal statements under the pinned semantics | Named checked theorems, dependencies, assumptions and diagnostics |

A fresh AI session can challenge a specification or review a change. Record the model, inputs, tool access and limitations. Disclose shared models and toolchains as possible sources of common errors. A text-only review counts as a design critique.

### Evidence ownership

One writer maintains `evidence/<ID>.md` at a time. Before freeze the implementer identifies the exact claim proposed for acceptance, its limits and any open or provisional work. Reviewers provide findings and replay evidence by reference. Without independent review, work remains provisional.

The maintainer assesses the PR, its [independent review and full run](harness.md#coordinator-workflow), and resolves disagreements before merge. The merge accepts only the proposed claim supported by the evidence. Keep review references and run results outside the frozen files. No separate sign-off or decision edit is needed. Preserve previous decisions when starting a new version.

## Contribution requirements

1. **Fix the claim before implementation.** Name the step, permitted paths, existing behaviour, proof layer, comparison policy, public and private observations, success and failure conditions. Identify who establishes each premise. Include a nontrivial accepted case. A theorem that assumes the result, excludes every realistic deployment or ignores a relevant output leaves the claim open.
2. **Keep the oracle independent.** Derive expectations from the reviewed requirement. Avoid sharing a generator, decoder or source of authority between implementation and reference when that could hide the same error. When the specification is wrong, keep the failing example, explain the change, get independent scrutiny, and replay affected proofs from the new version.
3. **Separate experiments from acceptance.** One writer per file. Divide independent work by agreed interfaces. Keep toolchain experiments, mock services and diagnostic images clearly labelled. Never allow a changed fixture, weakened assertion, ignored exception, unchecked lemma, skipped test, timeout or unreviewed trust expansion to make a gate pass.
4. **Require a failure for the right reason.** Decide the distinguishing witness before running a mutation. Alter one relevant behaviour in a disposable copy. Inspect the semantic outcome and the expected rejected obligation. A syntax error, unrelated crash, stale log or different hash is insufficient. Restore the original and replay in a fresh copy. Retain the smallest useful counterexample.
5. **State the scope of each result.** Distinguish tests, target observations and assumptions from proofs. For each proof, specify whether it covers a model, source code or linked instructions. Report safety, confidentiality and progress separately. For a new invariant, supply its boot case, step preservation and failure cases. For a two-run property, record both inputs and which choices may be paired.
6. **Check what changed.** Inspect the complete diff and new files, verifier settings, build flags, dependencies, test discovery and the final axiom list. Compare claim names and counts with the intended set. Recheck affected dependants after changes to the contract, platform, tools or proof. Changes to the harness require controls against its own mistakes.
7. **Limit what leaves the machine.** Use synthetic fixtures. Inspect an exact allowlist before sending a review bundle. Honour the authorised account, project and purpose. Exclude secrets, raw logs, local settings and unrelated files. Do not grant reviewers execution or write access when a text review is sufficient.
8. **Record the evidence.** Use the [record fields](proofs.md#record-format) to document exact inputs, changes, commands, checked claims, known failures, unresolved assumptions and the smallest remaining experiment.

## Independent review

**Before implementation**, look for behaviour that satisfies the proposed statement but violates the requirement. Check that legitimate deployments exist, arbitrary inputs remain covered and no premise assumes a later result. Identify the smallest control that exposes a discrepancy.

**Before acceptance**, check the exact candidate and proof against the original requirement. Verify that the implementation refines the specified behaviour. Identify external assumptions and uncovered paths. Follow the replay instructions in a clean environment to reproduce the witness, named rejection and restoration. Report severity, location, evidence, minimal correction and residual risk. Distinguish reasoning from executed checks.

An AI reviewer qualifies for independent technical review only in a fresh session that did not author the candidate. It must receive the requirements and complete inputs, independently challenge the claim, perform the required clean replay and record its checks and limitations. Reading a summary or relying on the author’s logs cannot establish reproduction. Repeating commands alone cannot establish that the specification is adequate.

**Do not guard against deliberate tampering during a run.** Trust the person who runs the checks and their machine. Someone who can swap a file during a run can also edit the harness or its log, so no check here stops them. A finding that needs deliberate file changes during a run is out of scope, unless an ordinary mistake such as a stale file or another tool version could give the same false pass. The rule does not cover the candidate itself, the author’s logs, hidden axioms or unfinished proofs, which still need checking. It does not cover the product either. Clients stay hostile, and the [launch path](contract.md#entry-and-rejection) must still refuse an unapproved image.

## Unresolved issues

If authorisation is missing, leave the external action pending and work locally. If a proof fails, reduce the counterexample before adding features. If a tool is unavailable, record the exact gap. Test disputed claims against the same requirement and refer the evidence to the maintainer for resolution. A deadline cannot justify weakening a theorem.
