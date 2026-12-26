# Development harness

[AI principles](ai-development.md) · [Review rules](proofs.md) · [Roadmap](../ROADMAP.md)

The harness checks the roadmap structure, lists dependencies and records local trials. It cannot certify a theorem or approve a step.

Run `./dev` from the repository root with a POSIX shell, Git and Python 3.10 or later on `PATH`. The harness works before the first commit and needs no network or AI account. Use a normal checkout with no active writer throughout a trial or replay sequence.

```sh
./dev check
./dev packet K0.1
./dev impact K0.1
./dev matrix
```

| Command | Result | Limit |
| --- | --- | --- |
| `check` | Validate the headline and stage counts, nonempty row fields, IDs, declared dependencies, release coverage and presence of all five M5 labels. Run the harness tests in disposable directories | Checks structure. A wrong theorem or missing semantic dependency can still pass |
| `packet ID [--role ROLE [--brief]]` | Print the step, prerequisites and control. The brief role packet includes the trial input digest | Check the applicable evidence record for each prerequisite |
| `impact ID` | Print the step and all its transitive dependants in document order | Include other affected work if the graph is incomplete. Reassess all steps when the common contract or tooling changes |
| `matrix` | List M5 gates, their prerequisite closure and the whole K7.11 release closure | The order includes workflow dependencies. Review the actual theorem dependency graph separately |
| `trial ID KIND -- COMMAND ...` | Run one explicitly chosen command in a temporary copy and capture a local record | The kind labels the intended check. Inspect the actual output |
| `verify K0.1` | Replay the finite user-mode memory model and its three negative controls with Lean | A match cannot approve a result. For K0.3 use the [pinned verifier](k03-tools.md#replay-the-candidate) |
| `compare ID PATH --sha256 HEX` | Compare the current trial inputs to a pinned trial or K0.3 summary | Advisory. Review the actual changes and the prior evidence |
| `metrics ID` | Summarise local trials, manual counts and optional usage from selected Codex sessions | A nonzero trial exit may be deliberate. Token counts measure only the selected sessions |

Use one row per line in the five-column step tables. Separate dependency IDs with comma and space. Mark each M5 criterion in the K7 implementation cell with bold formatting, for example **M5.4**. Update the roadmap counts if splitting a row. Review changes to IDs against historical evidence.

**A trial copy is not a sandbox.** It isolates ordinary edits made through relative paths. Commands inherit the environment, filesystem permissions and network access of the invoking process. Review inputs and commands for side effects. Never pass secrets or untrusted programs. Keep raw logs private.

## Coordinator workflow

1. **Plan one claim.** Check the roadmap row and applicable prerequisite records. Freeze the scope, assumptions, witness, expected observations and semantic rejection after an independent specification challenge. Keep an unresolved dependency open and label dependent experiments provisional.
2. **Assign coherent work.** Keep an implementation and its regression tests together. When delegation is authorised, start a fresh context for each unit, including sequential assignments. Give at most three independent scopes to workers at once, with one writer per path and no recursive delegation. Match reasoning effort to the difficulty of the obligation. Send the short role packet, permitted paths, fixed requirement and evidence references. Use the references to inspect sources and failures directly. Wait for completion or a blocker instead of repeatedly polling or forwarding logs.
3. **Integrate before the full run.** Use focused tests while editing. Freeze the combined candidate, inspect tracked and untracked changes, and check the replay instructions, tool availability and pins. Run `./dev impact ID` and assess actual semantic dependencies. Run the witness, each mutation with its predicted rejection, restoration, clean replay and affected checks. When the verifier already ran a check on that candidate, inspect its recorded result once.
4. **Hand off by reference.** Give a fresh independent reviewer the original requirement, complete candidate, controls and reproduction commands. The reviewer checks the full change and reproduces it in a separate clean checkout against the same input digest and pins. A short handoff names the base and candidate digest, changed paths, commands and outcomes, evidence paths and digests, open findings and untested claims. Keep raw logs and failed runs private. For a material fix, freeze the new candidate and repeat affected checks and independent review. For a possible reporting edit, follow [the comparison rules](#compare-a-later-candidate).
5. **Keep release authority explicit.** Only the maintainer can accept the claim. If publication is authorised, use one workstream for the authorised release actions and destination.

### Role packets

```sh
./dev packet K0.3 --role spec-reviewer --brief
./dev packet K0.3 --role implementer --brief
./dev packet K0.3 --role reviewer --brief
```

Each brief identifies the local checkout, HEAD, worktree status and input digest, then gives the requirement, control, prerequisites and role instructions. Run `./dev packet ID --role ROLE` with the same step and role for the full handoff checklist. Record the comparison base if it differs from HEAD. A prerequisite marked `present` still needs a scope and acceptance check. Printing a packet grants no permissions.

### Compare a later candidate

Use the SHA-256 of the prior record **file** from the reviewed handoff. Set `prior_record` to its local path and `reviewed_sha256` to that independently recorded digest.

```sh
./dev compare K0.3 "$prior_record" --sha256 "$reviewed_sha256"
```

A finished `trial.json` requires its adjacent `output.log` with the recorded digest. A matched K0.3 `summary.json` supplies the previous verifier's reported results. Inspect its supporting evidence to establish what ran. Use regular evidence files and physical parent directories. On macOS, `/tmp` and `/var` can be symlinks. Resolve the containing directory and append the literal filename to keep the file's own symlink check effective.

```sh
prior_dir=$(cd -P /tmp/prior-run && pwd -P) &&
  ./dev compare K0.3 "$prior_dir/summary.json" --sha256 "$reviewed_sha256"
```

The comparison lists added, removed and modified trial inputs, including modes. Its digest covers tracked and nonignored untracked working files. Inspect exclusions, external tools, pins and environment separately. Exit status 0 confirms that the comparison completed, including when it reports that replay is required.

The only possible reporting edits are same-mode content changes to an existing `README.md` and, for K0.3, a same-mode text append within the existing final maintainer decision in `evidence/K0.3.md`. A change to instructions in one of those files can still be material. Any change to `docs/harness.md` requires replay of affected results.

A possible reporting edit requires `./dev check` and human review of the complete delta and the previous independent reproduction. The reviewer may carry the earlier proof evidence forward only when the edit reports an already reproduced result and preserves its scope and meaning. Bind the decision to both candidate digests and the reviewed record. For changes to the contract, profile, checker, tools, assumptions, exclusions or environment, or any uncertain difference, replay affected obligations and renew review. Equal input digests alone establish file identity. The command cannot authorise evidence reuse or acceptance.

## Replay K0.1

Follow the [pinned installation instructions](../evidence/K0.1.md#reproduction) for Lean 4.24.0 on ARM64 macOS. Verify the archive digest before extraction. The harness checks the executable digest and version. It relies on the rest of the distribution, including libraries and bundled Init, and on the host.

```sh
./dev verify K0.1
```

The default executable is `.cache/lean-4.24.0-darwin_aarch64/bin/lean`. Use `--lean PATH` to point to the same executable in another installation of the pinned distribution. Each trial command has a 60-second timeout. If it expires, the harness terminates the command’s process group and records the trial as inconclusive.

The sequence starts with the witness and proof. It runs `write-store`, `read-peer` and `execute-data` with a clean restore after each, then finishes with a clean replay. Each trial starts in a fresh copy. The [verifier](../tools/verify_k01.py) checks the pinned proof source, driver, contract and evidence record, compares input manifests across runs and checks each finished record, log digest and exact transcript.

* Each of the six clean runs must exit 0 and match seven observations and nine named theorem reports with no axioms.
* Each mutation must exit 1 and show the changed decision against the fixed policy and the expected `authority_exact` failure. Disregard theorem reports that use `sorryAx` during error recovery.

The overall command exits 0 only if all nine trials match. On a timeout or mismatch, inspect the reported trial directories and preserve the failure. Lean checks the theorems. Review the statements, assumptions and tools independently. Only the maintainer decides acceptance. Processor enforcement remains open.

## Track local effort

`./dev metrics K0.2` reads local records without writing. It groups trial counts and elapsed seconds by kind and process outcome, including harness errors. Incomplete, malformed or skipped records have unknown durations.

To measure Codex tokens for a task, pass one complete local session JSONL for the coordinator and one for each distinct worker. The file order identifies workers in the output. Set the variables below to the session paths and UTC window for the work.

```sh
./dev metrics K0.3 --usage "$coordinator_session" "$reviewer_session" \
  --since "$start_utc" --until "$end_utc"
```

Use timestamps such as `2026-12-25T12:00:00Z`. Bounds are optional. The start is inclusive and the end exclusive. For a window within a session the command subtracts its last cumulative sample before the start from the last sample inside. A session starting within the window begins at zero.

The report reads the selected files locally and prints counts per session and in total without saving or uploading the logs. If a valid session lacks a required sample, the report prints `worker=N usage=unknown` with the reason and still shows measured worker usage, trial totals and manual totals. It prints `selected_total=unknown` and exits nonzero. Duplicate sessions, malformed or unreadable session files and invalid inputs are rejected. Cached input is included in input tokens. Keep manual increments, including any manually recorded tokens, separate. These counts do not establish a bill or savings.

To add measured work, supply nonnegative integer increments. For example, if a review took 12 human minutes and found one issue, run the following once.

```sh
./dev metrics K0.2 --record human_minutes=12 review_findings=1
```

Use each field at most once per invocation. The available fields are `agent_minutes`, `tokens`, `human_minutes`, `interventions`, `proof_repairs`, `change_minutes`, `spec_findings` and `review_findings`.

Each invocation with `--record` adds a new file in `.evidence/metrics/`. This directory must be private to its owner, ignored by Git and untracked. Repeating the command adds the same amounts again. Check totals before retrying. Omit unmeasured fields. An unrecorded field stays `unknown`. Record an explicit zero if you measured zero. Totals include only valid entries and the report counts skipped files.

## Roadmap checker example

These three `rehearsal` trials test the roadmap checker separately from the [K0.1 model proof](../evidence/K0.1.md). Run each command individually. The middle command introduces a self-dependency in a fresh copy and should be the only command to exit nonzero.

```sh
./dev trial K0.1 rehearsal -- ./dev matrix
./dev trial K0.1 rehearsal -- python3 -c 'from pathlib import Path
import subprocess
p = Path("docs/steps/00-foundation.md")
p.write_text(p.read_text().replace("| K0.2 | K0.1 |", "| K0.2 | K0.2 |"))
raise SystemExit(subprocess.call(["./dev", "matrix"]))'
./dev trial K0.1 rehearsal -- ./dev matrix
```

Check the reported run directories. Require the original matrix, the specific `cycle at K0.2` diagnostic and the restored matrix. Compare the input lists and both clean logs. A command that never ran, changed inputs, absent diagnostics or a different error gives no evidence for this control.

## Running a trial

* Prepare a packet and create the versioned decision record at `evidence/<ID>.md` using the [record fields](proofs.md#record-format). Follow the [evidence ownership rules](ai-development.md#evidence-ownership). Keep independent specification review and final reproduction separate.
* For each `witness`, `proof`, `mutation`, `restore` or `replay`, supply a reviewed noninteractive command explicitly. Make the mutation inside that one trial, with a versioned driver when possible. The harness never takes commands from the roadmap. Use reviewed time limits for expensive tools. The general `trial` command has no timeout.
* Use the repository root without Git directory, worktree or index overrides. Ensure the system temporary directory is outside the checkout. Every launch uses a new copy of tracked and nonignored untracked files from the working tree. It excludes Git history and local ignored outputs. A missing tracked file, symlink, submodule or special input can block copying. Global Git excludes may omit untracked files. Check that the input manifest covers every intended source, including the checker. Provide required external toolchains separately. The copy is removed on completion. Emit essential diagnostics to standard output or standard error.
* Inspect the new `.evidence/<ID>-<kind>-*/` directory. It contains `packet.md`, the combined output in `output.log` and a `trial.json` record. A completed record includes input checksums and modes, command arguments, timestamps, harness Python version, raw process status and log checksum. Check that `state` is `finished`, `exit_code` matches the expected child status and the log shows the required semantic outcome.
* A manifest describes the initial files only. Inspect the actual mutation, resolved tools, environment, proof scope, assumptions and output independently.
* Reviewers replay from a separate clean checkout and pinned tools. Do not trust author-supplied logs, mutable harness code or labels on their own. Only a maintainer may record acceptance after the proof and review requirements have been met.

## Trial status

| Wrapper result | Meaning |
| --- | --- |
| 0 | Child exited zero. Inspect its output and proof scope. |
| 1–125 | For a finished trial, the child's own status. Invocation errors such as malformed CLI arguments can also return nonzero without a trial. |
| 126 | Setup, launch or recording error. Inspect the diagnostic and any `harness_error` record. If the command never ran its `exit_code` is null. |
| 127 | Child returned a higher status or was terminated by a signal. Inspect the original value in the record. |

An unfinished, missing or invalid record never counts as a negative control. An interrupted process or a storage failure may prevent even an error record. Compare source manifests for witness, mutation and restore. Record the actual altered behaviour and verify restoration in addition to the initial manifest match.

## Harness test coverage

The [regression suite](../tools/test_dev.py) checks positive graph traversal, intermediate dependency branches, malformed rows, stage and headline counts, cycles, unknown or missing M5 labels, incomplete release coverage, repository overrides, launch failures versus child failures, restoration and isolation of relative edits with Python optimisation enabled. Add a distinguishing failure for every new harness rule.

The [verifier tests](../tools/test_verify_k01.py) simulate records and transcripts, including wrong theorem names, missing reports, unexpected axioms and incorrect rejections. The [metrics tests](../tools/test_dev_metrics.py) use disposable local records. `./dev check` does not run Lean. Run the pinned replay separately.
