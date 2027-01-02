# Development harness

[AI principles](ai-development.md) · [Review rules](proofs.md) · [Roadmap](../ROADMAP.md)

The harness checks the roadmap structure, lists dependencies and records local trials. It cannot certify a theorem or approve a step.

Run `./dev` from the repository root with a POSIX shell, Git and Python 3.10 or later on `PATH`. The harness works before the first commit and needs no network or AI account. Use a normal checkout with no active writer throughout a trial or replay sequence.

```sh
./dev check --structure
./dev check --only test_dev_handoff test_dev_metrics
./dev packet K0.1
./dev impact K0.1
./dev matrix
```

| Command | Result | Limit |
| --- | --- | --- |
| `check --structure` | Validate counts, row fields, IDs, dependencies, release coverage and M5 labels | Roadmap structure only |
| `check --only MODULE ...` | Run selected harness tests | Use one or more exact test module basenames without `.py` |
| `check` | Validate the roadmap and run the full harness suite | Independent review at a [checkpoint](#checkpoints). Does not check proofs |
| `packet ID [--role ROLE [--brief]]` | Print the step, prerequisites and control. The brief role packet includes the trial input digest | Check the applicable evidence record for each prerequisite |
| `impact ID` | Print the step and all its transitive dependants in document order | Include other affected work if the graph is incomplete. Reassess all steps when the common contract or tooling changes |
| `matrix` | List M5 gates, their prerequisite closure and the whole K7.11 release closure | The order includes workflow dependencies. Review the actual theorem dependency graph separately |
| `coverage` | Print the coverage table for `README.md` | Counts finished records and proved instructions. A branch shows the counts after its merge. `check` fails if the README has another table |
| `trial ID KIND -- COMMAND ...` | Run one explicitly chosen command in a temporary copy and capture a local record | The kind labels the intended check. Inspect the actual output |
| `verify K0.1` | Replay the finite user-mode memory model and its three negative controls with Lean | A match cannot approve a result. For K0.3 use the [pinned verifier](k03-tools.md#replay-the-candidate) |
| `compare ID PATH --sha256 HEX` | Compare the current trial inputs to a pinned trial or K0.3 summary | Advisory. Review the actual changes and the prior evidence |
| `metrics ID` | Summarise local trials, manual counts and optional usage from selected Codex sessions | A nonzero trial exit may be deliberate. Token counts measure only the selected sessions |

Use one row per line in the five-column step tables. Separate dependency IDs with comma and space. Mark each M5 criterion in the K7 implementation cell with bold formatting, for example **M5.4**. Update the roadmap counts if splitting a row. Review changes to IDs against historical evidence.

**A trial copy is not a sandbox.** It isolates ordinary edits made through relative paths. Commands inherit the environment, filesystem permissions and network access of the invoking process. Review inputs and commands for side effects. Never pass secrets or untrusted programs. Keep raw logs private.

## Coordinator workflow

Items 1–3 apply to every step. Items 4–6 apply once per [checkpoint](#checkpoints).

1. **Plan one claim.** Check the roadmap row. For each prerequisite verify the maintainer’s merge of the reviewed PR and its evidence, or a historical acceptance record. Check scope and applicability at the required revision. Freeze the scope, assumptions, witness, expected observations and semantic rejection after an independent specification challenge. Keep an unresolved dependency open and label dependent experiments provisional.
2. **Assign coherent work.** Keep an implementation and its regression tests together. When delegation is authorised, start a fresh context for each unit, including sequential assignments. Give at most three independent scopes to workers at once, with one writer per path and no recursive delegation. Match reasoning effort to the difficulty of the obligation. Send the short role packet, permitted paths, fixed requirement and evidence references. Use the references to inspect sources and failures directly. Wait for completion or a blocker instead of repeatedly polling or forwarding logs.
3. **Check only what changed during development.** Inspect the diff and untracked files. Check edited text and links, use `--structure` for roadmap structure and select relevant tests with `--only`. Use `./dev impact ID` to plan. Trace actual dependencies and rerun only affected commands and proofs, including the witness, each predicted rejection and restoration where applicable. Before the next step starts, complete the [step checks](#checkpoints).
4. **Freeze for independent review.** Check the inputs, tool pins and reproduction instructions. For every step in the checkpoint, identify the claim proposed for acceptance and any gaps in its [record](proofs.md#record-format). Give a fresh independent read-only reviewer the original requirement, complete candidate and controls. The reviewer inspects the whole change first. Fix the findings, repeat the affected checks, freeze again and have the independent reviewer check the fixes. When nothing remains to fix, bring the branch up to date with `main`. Then the reviewer runs the full verification once on that final candidate, including the full `./dev check`, in a separate clean checkout at the same input digest and pins. The author does not duplicate this run, but may run a new or changed phase alone to check that the verifier works. After the full run only a reporting edit under [the comparison rules](#compare-a-later-candidate) keeps its result. Any other change needs a new full run.
5. **Open the PR.** Within the permissions given, commit, push and open the PR once the review is complete and the full run matched its expected outcomes. Confirm that the pushed commit has the verified input digest or differs only by a disclosed reporting edit. State the base, that digest, the run record’s SHA-256, commands, expected and observed outcomes, findings, untested claims, any failed or incomplete full run and any edit made after the full run. Keep review references and run results outside the frozen inputs. Keep raw logs and local paths private. The maintainer reviews the PR and its evidence. No manual rerun is needed before merge.
6. **Approval by merge.** The maintainer approves the change by merging the reviewed PR. Acceptance covers only the proposed claim supported by the evidence. Open issues and provisional results remain unresolved. Passing tests and unmerged PRs confer no approval. No separate sign-off, decision or status edit is required. Do not repeat checks solely for a commit, push, PR, merge or release. Use one workstream for separately authorised release actions.

### Checkpoints

A checkpoint is one to three steps that are verified, reviewed and merged together in one PR. Choose it before its first step starts and record it in the stage document. End a checkpoint at a design decision, or earlier if waiting for its merge would hold up other work. Also end it early if a step stalls or the change becomes too large to review. Finished steps that do not depend on the stalled one can then merge after a checkpoint review and full run without it. A separate harness or documentation change is its own checkpoint. Its full run is `./dev check` and any affected replay.

| When | Required |
| --- | --- |
| Every step | Independent specification challenge before implementation. Witness, proof, each control with its named rejection, and restoration, using focused checks. Assumption report. Evidence record. A short read of the statement, change and record by a fresh independent reviewer. A separate commit when committing is authorised |
| Checkpoint | Independent review of the whole change. Then one independent full run on the final candidate in a clean checkout, covering every step in it. It compiles every new or changed proof and [loads the others](#reuse-compiled-proofs). It audits the assumption report of every proof and runs each control, its restoration and `./dev check`. Then the PR, the maintainer’s review and merge |
| End of a stage, release, or a change of the model or the proof tools | The checkpoint's full run compiles every machine proof again and adds one universal recheck of all of them |

* **Provisional until merge.** A later step may build on an earlier one in the same checkpoint. Work outside it waits for the merge, apart from experiments labelled provisional. If a later step changes an earlier one, repeat the affected step checks and have the change read again.
* **One [universal recheck](#recheck-in-one-file) per stage.** It repeats all machine proofs in one file, with the 83 functions that the model leaves undefined as variables. In between, every checkpoint audits the assumption report of each theorem. It lists the functions that the proof uses and shows that nothing else is unproved. Such a proof uses only the type of each function, so it holds for all functions of these types, and K0.3 showed that they exist. Only the recheck confirms this by machine. It alone compares which functions each finished theorem takes and checks the restated obligations, so report these as open until then. Run it earlier if a step changes the model, the undefined functions or how proofs depend on them. Every definition and theorem needs a name of its own across all machine proofs, or the one file does not compile. `tools/k2_verify.py` looks for names used twice in every full run. A clash that it misses, or a lack of memory for the one file, shows only at the end of the stage.
* **What counts as a change of the proof tools.** A change of the pinned tools, of `tools/proofs.py`, or of a script that earlier proofs are also checked with. Adding new proofs, with their entries in the lists of `tools/k1_rocq.py`, `tools/k1_slot.py` or `tools/k2_rocq.py` and their trials and pins in `tools/k1_verify.py` or `tools/k2_verify.py`, is no such change, as long as the code that checks the earlier proofs stays as it is.
* **Time decides nothing.** A slow proof is as good as a fast one. Give the time of each compiled proof in the PR, so that growth stays visible. Compare totals only between runs that compiled the same proofs, such as those with `--fresh`. Rocq sometimes never finishes, so `tools/proofs.py` stops a file after two hours. That leaves the result open and does not refute the proof. The limits of 8 GiB per process and 20 GiB of storage remain. The time limits in the K0 records and tools applied to K0 and stay there.
* **One verifier.** Give the checkpoint a single command with phases that can run separately. Extend it for each step instead of copying the previous one.

### Reuse compiled proofs

[`tools/proofs.py`](../tools/proofs.py) checks the machine proofs of K0.5 to K0.12, the
[shared definitions](k11-rocq.md) in front of them and the proofs of stage K1 ([regions](k1-regions.md),
[entries](k1-entries.md), [register values](k1-encoding.md), [the routine for one slot](k1-slot.md),
[whole windows](k1-window.md), [the routine that installs a window](k1-switch.md) and
[the wrapper that commits it](k1-commit.md)). In K2 it checks the [manifest encoder and parser](k2-manifest.md)
and the [host check against the trusted profile](k2-check.md).
It keeps each compiled proof in a store. It loads a proof when its source,
its imports, the model, the flags and the tools all have the digests they had when it was compiled. Otherwise
it compiles it. A step that adds machine proofs adds them to this command.

```sh
cache="$HOME/dev/kuzelan/kernel-k03-tools-v1/cache"
lean=PATH_TO_THE_PINNED_LEAN
store="$HOME/dev/kuzelan/kernel-proofs/draft"
mkdir -p "$store"
./dev trial K2.3 proof -- python3 -I -B tools/proofs.py "$cache" "$lean" "$store"
./dev trial K2.2 mutation -- python3 -I -B tools/proofs.py "$cache" "$lean" "$store" --control overlong
```

* **Every run** links the images again, prints the output of every proof and audits its assumption report and examples, also for loaded proofs. It refuses a proof file with a word such as `Axiom` or `Admitted`, because the audit compares only the names of assumptions. The last two lines say how many proofs were loaded and which were compiled. Give them in the PR for each trial.
* **A control** compiles only what its change reaches. Compare the names with those you expect. Its restoration has to print the same `proof` lines, with the key and object of each proof, as the clean run before it. Success alone is not enough, because the store may hold several good versions.
* **Keep two stores.** Use `draft` during development. Only the independent full run uses `accepted`, so it compiles everything that no earlier full run has compiled. Start one run at a time on a store. A second one may stop with an error.
* **`--fresh`** compiles every proof and requires the stored results again. Use it at the end of a stage and when [shared proof tools change](#checkpoints).
* **This is one part of the full run.** For K2 the independent reviewer runs `python3 -I -B tools/k2_verify.py CACHE LEAN STORE` with the reference tools and the `accepted` store. The [verifier](../tools/k2_verify.py) checks pins and names. K2.3 adds K1 to the Rocq command for every K2 file. The full run compiles the direct proofs through K2.3 with `--fresh`, runs all K2 controls and selected earlier controls, restores the proofs and rechecks through K1.12 in one file. It audits the records, compares the trials and runs `./dev check`.

For one trial add `--phase NAME`. [`tools/k1_verify.py`](../tools/k1_verify.py) still takes any single
phase of K1. Without `--phase` it stops before the first trial and points to `tools/k2_verify.py`.
[`tools/k12_verify.py`](../tools/k12_verify.py) replays the original K0.11 and K0.12 checkpoint.

### Recheck in one file

```sh
./dev trial K1.12 proof -- python3 -I -B tools/k1_recheck.py "$cache" "$lean"
```

[`tools/k1_recheck.py`](../tools/k1_recheck.py) puts the model, the machine proofs of K0.5 to K0.10 and K0.12, the shared definitions and the proofs of K1 into one file. The files with fixed obligations stay out of it and are proved again on top. The tool uses no store. `tools/k2_verify.py` runs it as its last phase, after the restoration.

The recheck still ends at K1.12. The direct count must equal the recheck count plus the closed reports of K2.1 to K2.3. The K2 files join the recheck at the end of the stage.

* **Names and texts.** No name of K1 may stand in the other proofs, the model or the libraries that the file imports. Two names of K1 also stand in a library, so the generated file has others for them. This does not look at the names of the shared definitions. The combined file and the files with the fixed obligations have pinned digests.
* **Proofs.** The 83 functions that the model leaves undefined are variables of the one file. Rocq has to accept one term made of all its theorems, and for each type of function a value of that type, without an axiom. The fixed obligations, seven files of K0 and the one of K1.12, are proved again in files of their own, for any functions of these types. The other steps of K1 have no such file.
* **Functions.** Each theorem has to take every function in its direct report as an argument. It may take more, because a tactic can keep a variable that the proof does not need. The log says how many do. Neither list says which functions a run calls.

### Role packets

```sh
./dev packet K0.3 --role spec-reviewer --brief
./dev packet K0.3 --role implementer --brief
./dev packet K0.3 --role reviewer --brief
```

Each brief identifies the local checkout, HEAD, worktree status and input digest, then gives the requirement, control, prerequisites and role instructions. Run `./dev packet ID --role ROLE` with the same step and role for the full handoff checklist. Record the comparison base if it differs from HEAD. A prerequisite marked `present` still needs a scope and acceptance check. Printing a packet grants no permissions.

### Compare a later candidate

Use the SHA-256 of the prior record **file** from the reviewed PR or handoff. Set `prior_record` to its local path and `reviewed_sha256` to that independently recorded digest.

```sh
./dev compare K0.3 "$prior_record" --sha256 "$reviewed_sha256"
```

A finished `trial.json` requires its adjacent `output.log` with the recorded digest. A matched K0.3 `summary.json` supplies the previous verifier's reported results. Inspect its supporting evidence to establish what ran. Use regular evidence files and physical parent directories. On macOS, `/tmp` and `/var` can be symlinks. Resolve the containing directory and append the literal filename to keep the file's own symlink check effective.

```sh
prior_dir=$(cd -P /tmp/prior-run && pwd -P) &&
  ./dev compare K0.3 "$prior_dir/summary.json" --sha256 "$reviewed_sha256"
```

The comparison lists added, removed and modified trial inputs, including modes. Its digest covers tracked and nonignored untracked working files. Inspect exclusions, external tools, pins and environment separately. Exit status 0 confirms that the comparison completed, including when it reports that replay is required.

Only content edits to the existing `README.md` and, for K0.3, an append within the existing final maintainer decision in `evidence/K0.3.md` qualify for consideration as reporting edits. File modes must stay unchanged. All other evidence changes and all roadmap edits are material.

For possible reporting edits run lightweight checks on the delta. A human must inspect the entire diff, the earlier independent reproduction, the pinned `trial.json` and log (or K0.3 summary and supporting evidence), source and tool pins and environment. Carry evidence forward only for an already reproduced result with unchanged meaning and scope. Reference both candidate digests and the prior record digest in the PR. Comparison is advisory and cannot grant acceptance. For material or uncertain differences, including changed instructions, assumptions, exclusions or tools, replay affected obligations and freeze again for independent review.

## Replay K0.1

Follow the [pinned installation instructions](../evidence/K0.1.md#reproduction) for Lean 4.24.0 on ARM64 macOS. Verify the archive digest before extraction. The harness checks the executable digest and version. It relies on the rest of the distribution, including libraries and bundled Init, and on the host.

```sh
./dev verify K0.1
```

The default executable is `.cache/lean-4.24.0-darwin_aarch64/bin/lean`. Use `--lean PATH` to point to the same executable in another installation of the pinned distribution. Each trial command has a 60-second timeout. If it expires, the harness terminates the command’s process group and records the trial as inconclusive.

The sequence starts with the witness and proof. It runs `write-store`, `read-peer` and `execute-data` with a clean restore after each, then finishes with a clean replay. Each trial starts in a fresh copy. The [verifier](../tools/verify_k01.py) checks the pinned proof source, driver, contract and evidence record, compares input manifests across runs and checks each finished record, log digest and exact transcript.

* Each of the six clean runs must exit 0 and match seven observations and nine named theorem reports with no axioms.
* Each mutation must exit 1 and show the changed decision against the fixed policy and the expected `authority_exact` failure. Disregard theorem reports that use `sorryAx` during error recovery.

The overall command exits 0 only if all nine trials match. On a timeout or mismatch, inspect the reported trial directories and preserve the failure. Lean checks the theorems. Review the statements, assumptions and tools independently. Processor enforcement remains open.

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

* Prepare a packet and create the versioned evidence record at `evidence/<ID>.md` using the [record fields](proofs.md#record-format). Follow the [evidence ownership rules](ai-development.md#evidence-ownership). Keep independent specification review and final reproduction separate.
* For each `witness`, `proof`, `mutation`, `restore` or `replay`, supply a reviewed noninteractive command explicitly. Make the mutation inside that one trial, with a versioned driver when possible. The harness never takes commands from the roadmap. The general `trial` command has no timeout. Give a tool that can hang a guard of its own. A trial that it stops is inconclusive.
* Use the repository root without Git directory, worktree or index overrides. Ensure the system temporary directory is outside the checkout. Every launch uses a new copy of tracked and nonignored untracked files from the working tree. It excludes Git history and local ignored outputs. A missing tracked file, symlink, submodule or special input can block copying. Global Git excludes may omit untracked files. Check that the input manifest covers every intended source, including the checker. Provide required external toolchains separately. The copy is removed on completion. Emit essential diagnostics to standard output or standard error.
* Inspect the new `.evidence/<ID>-<kind>-*/` directory. It contains `packet.md`, the combined output in `output.log` and a `trial.json` record. A completed record includes input checksums and modes, command arguments, timestamps, harness Python version, raw process status and log checksum. Check that `state` is `finished`, `exit_code` matches the expected child status and the log shows the required semantic outcome.
* A manifest describes the initial files only. Inspect the actual mutation, resolved tools, environment, proof scope, assumptions and output independently.
* Reviewers replay from a separate clean checkout and pinned tools. Do not trust author-supplied logs, mutable harness code or labels on their own.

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
