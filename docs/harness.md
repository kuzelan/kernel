# Development harness

[AI principles](ai-development.md) · [Review rules](proofs.md) · [Roadmap](../ROADMAP.md)

The harness checks the roadmap structure, lists dependencies and records local trials. It cannot certify a theorem or approve a step.

Run `./dev` from the repository root with a POSIX shell, Git and Python 3.10 or later on `PATH`. The harness works before the first commit and needs no network or AI account. Use a normal checkout with no active writer during a trial.

```sh
./dev check
./dev packet K0.1
./dev impact K0.1
./dev matrix
```

| Command | Result | Limit |
| --- | --- | --- |
| `check` | Validate the headline and stage counts, nonempty row fields, IDs, declared dependencies, release coverage and presence of all five M5 labels. Run the harness tests in disposable directories | Checks structure. A wrong theorem or missing semantic dependency can still pass |
| `packet ID` | Print a Markdown template with the step, prerequisites, control and review fields | The template always says “Open work packet”. Check the applicable evidence record for each prerequisite |
| `impact ID` | Print the step and all its transitive dependants in document order | Include other affected work if the graph is incomplete. Reassess all steps when the common contract or tooling changes |
| `matrix` | List M5 gates, their prerequisite closure and the whole K7.11 release closure | The order includes workflow dependencies. Review the actual theorem dependency graph separately |
| `trial ID KIND -- COMMAND ...` | Run one explicitly chosen command in a temporary copy and capture a local record | The kind labels the intended check. Inspect the actual output. The harness has no proof adapter |

Use one row per line in the five-column step tables. Separate dependency IDs with comma and space. Mark each M5 criterion in the K7 implementation cell with bold formatting, for example **M5.4**. Update the roadmap counts if splitting a row. Review changes to IDs against historical evidence.

**A trial copy is not a sandbox.** It isolates ordinary edits made through relative paths. Commands inherit the environment, filesystem permissions and network access of the invoking process. Review inputs and commands for side effects. Never pass secrets or untrusted programs. Keep raw logs private.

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
* For each `witness`, `proof`, `mutation`, `restore` or `replay`, supply a reviewed noninteractive command explicitly. Make the mutation inside that one trial, with a versioned driver when possible. The harness never takes commands from the roadmap. Use reviewed time limits for expensive tools. The harness does not enforce a deadline.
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

The [regression suite](../tools/test_dev.py) checks positive graph traversal, intermediate dependency branches, malformed rows, stage and headline counts, cycles, unknown or missing M5 labels, incomplete release coverage, repository overrides, launch failures versus child failures, restoration and isolation of relative edits with Python optimisation enabled. Add a distinguishing failure for every new harness rule. Before relying on a real prover, add tests for wrong theorem names, missing dependencies, unexpected axioms, zero checked obligations, stubs, timeouts and stale binaries using the chosen toolchain. Until then, inspect those conditions independently.
