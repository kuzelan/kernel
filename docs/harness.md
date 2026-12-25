# Development harness

[AI principles](ai-development.md) · [Review rules](proofs.md) · [Roadmap](../ROADMAP.md)

The local harness uses a POSIX shell, Git and Python 3.10 or later from PATH. Use a normal checkout with no active writer during a trial. It works before the first commit. It needs no network or AI account. Run from the repository root.

```sh
./dev check
./dev packet K0.1
./dev impact K0.1
./dev matrix
```

| Command | Result | Limit |
| --- | --- | --- |
| `check` | Validate the headline and stage counts, nonempty row fields, IDs, declared dependencies, release coverage and presence of all five M5 labels. Run the harness tests in disposable directories | Checks structure. A wrong theorem or missing semantic dependency can still pass |
| `packet ID` | Print an open Markdown work packet with the actual step, prerequisites, control and handoff fields | Inspect applicable evidence for each prerequisite yourself. Printing a packet cannot approve work |
| `impact ID` | Print the step and all its transitive dependants in document order | Include other affected work if the graph is incomplete. Reassess all steps when the common contract or tooling changes |
| `matrix` | List M5 gates, their prerequisite closure and the whole K7.11 release closure | The order includes workflow dependencies. Review the actual theorem dependency graph separately |
| `trial ID KIND -- COMMAND ...` | Run one explicitly chosen command in a temporary copy and capture a local record | The kind labels intent. A command returning zero cannot certify a proof. No automatic approval or proof adapter exists |

Use one row per line in the five-column step tables. Separate dependency IDs with comma and space. Mark each M5 criterion in the K7 implementation cell with bold formatting, for example **M5.4**. Update the roadmap counts if splitting a row. Review changes to IDs against historical evidence.

## Rehearse the workflow

These commands exercise the roadmap checker alone. Use the dedicated `rehearsal` label to keep them separate from the [K0.1 model proof](../evidence/K0.1.md). The middle command deliberately makes a self-dependency in a fresh copy. Run the lines individually and expect the middle command to exit nonzero.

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

## Use during development

* Prepare a packet. Follow [evidence ownership](ai-development.md#evidence-ownership) for the implementer, reviewer and maintainer handoffs. When work starts, keep the small versioned decision record at `evidence/<ID>.md` using the [record fields](proofs.md#record-format). Keep independent specification review and final reproduction separate.
* For each `witness`, `proof`, `mutation`, `restore` or `replay`, supply a reviewed noninteractive command explicitly. Make the mutation inside that one trial, with a versioned driver when possible. The harness never takes commands from the roadmap. Use reviewed time limits for expensive tools. The harness does not enforce a deadline.
* Use the repository root without Git directory, worktree or index overrides. Ensure the system temporary directory is outside the checkout. Every launch uses a new copy of tracked and nonignored untracked files from the working tree. It excludes Git history and local ignored outputs. A missing tracked file, symlink, submodule or special input can block copying. Global Git excludes may omit untracked files. Check that the input manifest covers every intended source, including the checker. Provide required external toolchains separately. The copy is removed on completion. Emit essential diagnostics to standard output or standard error.
* Inspect the new `.evidence/<ID>-<kind>-*/` directory. It contains the open packet, combined output log and a JSON record with input checksums and modes, command arguments, timestamps, harness Python version, raw process status and log checksum for a completed trial. A missing or incomplete record is inconclusive. Require a finished record, the expected raw child status and specific semantic evidence together. See the status table below.
* The copy protects against ordinary relative file edits. **It provides no sandbox.** Commands inherit the environment, filesystem permissions and network access of the invoking process. Review inputs and commands for side effects. Never pass secrets or untrusted programs. Keep raw logs private. A manifest describes the initial files only. Inspect the actual mutation, resolved tools, environment, proof scope, assumptions and output independently.
* Reviewers replay from a separate clean checkout and pinned tools. Do not trust author-supplied logs, mutable harness code or labels on their own. Only a maintainer may record acceptance after the proof and review requirements have been met.

## Trial status

| Wrapper result | Meaning |
| --- | --- |
| 0 | Child exited zero. Inspect its output and proof scope. |
| 1–125 | For a finished trial, the child's own status. Invocation errors such as malformed CLI arguments can also return nonzero without a trial. |
| 126 | Setup, launch or recording error. Inspect the diagnostic and any `harness_error` record. If the command never ran its `exit_code` is null. |
| 127 | Child returned a higher status or was terminated by a signal. Inspect the original value in the record. |

An unfinished, missing or invalid record never counts as a negative control. An interrupted process or a storage failure may prevent even an error record. Compare source manifests for witness, mutation and restore. Record the actual altered behaviour and verify restoration in addition to the initial manifest match.

## Test plan

The [regression suite](../tools/test_dev.py) checks positive graph traversal, intermediate dependency branches, malformed rows, stage and headline counts, cycles, unknown or missing M5 labels, incomplete release coverage, repository overrides, launch failures versus child failures, restoration and isolation of relative edits with Python optimisation enabled. Add a distinguishing failure for every new harness rule. Before relying on a real prover, add tests for wrong theorem names, missing dependencies, unexpected axioms, zero checked obligations, stubs, timeouts and stale binaries using the chosen toolchain. Until then, inspect those conditions independently.
