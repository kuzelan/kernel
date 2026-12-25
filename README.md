# Kuzelan Kernel

**Goal** — Run two mutually distrustful clients and a read service on one RV64 hart. Prove every supported deployment has a certified bootable image. Prove all accepted instances enforce the read policy, protect every ungranted cell and preserve peer progress under stated external machine assumptions.

**Status** The maintainer has accepted [K0.1](evidence/K0.1.md) for the finite U-mode memory model only. Processor enforcement remains open. There is no kernel, verified image or accepted M5 result yet. The first engineering decision is whether we can machine-check an actual linked RV64 call path, a denied access, a timer interrupt at each boundary and a whole class of loads with symbolic operands.

[Roadmap](ROADMAP.md) · [Kernel contract](docs/contract.md) · [How to close a step](docs/proofs.md) · [Research and M5 correspondence](docs/research.md)

## Why a separate repository

This is a new implementation with its own trusted code, tooling, build history and release criteria. The [pinned research record](docs/research.md) supplies the questions, exact read behaviour and examples that could disprove our claims. Its seL4 patches, generated images, acceptance labels and proof results stay in their original history. There is no checkout dependency between the projects.

Keep the kernel, its executable specification, proofs, image builder, target service and replay scripts together here so a change to a machine instruction can be reviewed with the affected proof. Keep raw runs under `.evidence/` and version the instructions, expected results and small review records. Record provenance and check licensing before bringing in any source.

## How to work

Read the [shared instructions](AGENTS.md), [AI development principles](docs/ai-development.md) and [harness guide](docs/harness.md). From the repository root, use a POSIX shell, Git and Python 3.10 or later.

```sh
./dev check
./dev packet K0.2
./dev matrix
```

The harness checks the roadmap and records local trials. It has no kernel proof adapter or automatic acceptance authority.

1. Pick the first open row whose prerequisites have passed. Write down the property and a case that would break it.
2. Change the smallest piece of behaviour. Prove its contract, run the witness and the altered case, restore it and replay affected proofs.
3. Record the exact proof boundary, assumptions and remaining work. Advance only on the evidence specified in the [proof process](docs/proofs.md).

The first execution target is QEMU. Physical CVA6 qualification and custom instructions have separate exit criteria [after the baseline](ROADMAP.md#after-the-baseline). This plan makes no performance or silicon claims.
