# Kuzelan Kernel

Kuzelan Kernel studies how to isolate two mutually distrustful clients that share a read service on one 64-bit RISC-V hardware thread (RV64 hart). The goal is to prove that neither client can learn the contents or presence of ungranted store cells through its architectural observations, or prevent its peer from making progress under the stated machine assumptions.

The proposed kernel identifies the caller and reserves time for each client and the service. The service checks which cells the caller may read. The [kernel contract](docs/contract.md) defines what a client can observe, including registers, memory, faults and replies, and the machine assumptions needed to bound reply times.

Kuzelan's [other research](https://github.com/kuzelan/kuzelan) builds on the seL4 microkernel. This repository works towards a separate kernel of our own, which uses no seL4 code and inherits no seL4 proofs.

## What has been proved

**There is no running kernel, verified kernel image or accepted M5 result yet.** So far there are definitions, proofs and three small kernel routines. The third contains the second. Nothing else calls them yet. On `main`, the maintainer has accepted each step below for the claim in its record.

### Coverage

<!-- coverage: printed by ./dev coverage -->
| Measure | Covered |
| --- | --- |
| Roadmap steps accepted | 27 of 90 |
| Enabled instructions proved for any operands | 7 of 61, the loads |
| Kernel code covered by a theorem | 68 of 68 linked instructions |
| Checks on the target machine | 0 of 16 |
| M5 criteria | 0 of 5 |
<!-- end of coverage -->

The [kernel code](kernel/README.md) consists of the routines of K1.8, K1.10 and K1.11. The last one contains the 33 instructions of K1.10, which count once. The table counts what the merged records and proofs cover. It cannot tell whether a theorem says the right thing. K0.12 also sorts every 32-bit word into loads, other enabled instructions and illegal encodings, but only the loads have a proof of what they do, under one fixed protection window.

### Groundwork (K0)

* **[K0.1](evidence/K0.1.md)** covers a finite model of user-mode memory permissions.
* **[K0.2](evidence/K0.2.md)** covers the [candidate machine specification](docs/k02-profile.md) and an abstract handoff model.
* **[K0.3](evidence/K0.3.md)** covers one linked RV64 ADDI.
* **[K0.4](evidence/K0.4.md#maintainer-decision)** covers host-side image extraction under load profile v1.
* **[K0.5](evidence/K0.5.md#maintainer-decision)** covers a linked MRET and the first User instruction under the stated conditions in one Sail model fixture.
* **[K0.6](evidence/K0.6.md)** proves in the same fixture that a linked User ECALL then traps into a linked Machine handler.
* **[K0.7](evidence/K0.7.md)** follows that call through the handler and back to User, at every allowed base, with linked files at two of them.
* **[K0.8](evidence/K0.8.md)** compares those two files with one single-stepped QEMU run each. This is test evidence and not a proof about QEMU.
* **[K0.9](evidence/K0.9.md)** proves in the Sail fixture that linked code installs one protection window and that one User load it forbids traps without changing its destination register or memory.
* **[K0.10](evidence/K0.10.md)** starts in the same fixture with the machine timer enabled and its deadline set. One timer interrupt arrives at any instruction boundary of a round trip like K0.7's, with a handler that also serves the timer. It is acknowledged once within a stated number of calls and changes nothing that the interrupted code can notice. The clock rule belongs to the simulator and says nothing about real time.
* **[K0.11](evidence/K0.11.md)** defines what an accepted deployment, image and state are and proves that the premises shared with test images never require a grant to match its request. Its definitions are now [in Rocq](docs/k11-rocq.md), for direct use by the machine proofs from K1 on.
* **[K0.12](evidence/K0.12.md)** covers one step of any of the seven load instructions in the same Sail model, under one fixed window and with any operands and alignment. Two machine states that agree on what User may read, on the trap vector and on the other listed inputs show the same result, also when the load is denied or faults half-way.

### Memory protection (K1)

Physical memory protection (PMP) is the processor check that limits which addresses User code may use. K1.4 to K1.12 are proved against the pinned Sail model. K1.8, K1.10 and K1.11 cover kernel code. With K1.12 this stage is finished.

* **[K1.1](evidence/K1.1.md)** defines checked physical addresses and proves that the check accepts exactly what it should.
* **[K1.2](evidence/K1.2.md)** does the same for regions.
* **[K1.3](evidence/K1.3.md)** does the same for a test whether two regions share a byte. The test takes a list of the address ranges that a board redirects to others, and nothing here proves such a list right for a board.
* **[K1.4](evidence/K1.4.md)** checks which regions one PMP entry can describe exactly.
* **[K1.5](evidence/K1.5.md)** checks which rights an entry may give and takes those that each role needs from the shared table of permissions.
* **[K1.6](evidence/K1.6.md)** computes the address value of such an entry for each of these regions.
* **[K1.7](evidence/K1.7.md)** reads any register values of an entry as off, as a region with rights, or as refused, and accepts the values of all 16 entries exactly if they are the settings that were asked for.
* **[K1.8](evidence/K1.8.md)** is about the first linked routine of the kernel. It programs one PMP entry and reads it back. From every state that meets its entry conditions it returns, the entry holds what was asked for, and the other entries are unchanged. If a value that it reads back differs, the hardware thread goes to the last instruction and stays there in Machine mode, as long as interrupts are masked and it can fetch the instructions on this way.
* **[K1.9](evidence/K1.9.md)** proves what PMP allows for a whole window of A, B or S. In any layout that fits, a single User PMP check for a data load, data store or fetch of 1 to 4096 bytes passes exactly when one part covers the range and the role has the right there. Under the [store premises](evidence/K1.9.md#claim-proposed-for-acceptance), the model's `checked_mem_write` issues only writes within a part the role may write, even before a fault.
* **[K1.10](evidence/K1.10.md)** proves that, under its entry conditions, the linked routine clears all 16 PMP slots before writing any address, installs and checks the requested window, then returns. For a layout that fits and the exact arguments for A, B or S, the User PMP checks of K1.9 then give that role's permissions, whatever unlocked window was there before.
* **[K1.11](evidence/K1.11.md)** puts a wrapper around that routine. Under its entry conditions, the number of A, B or S leads to a return with that role's window installed and checked. The first instruction clears the marker in `mscratch`. The number of the role goes into it after all checks, just before the return. Any other number ends in a loop, with the PMP registers unchanged. Once the first four instructions have run and until the return, a Machine exception between two instructions also ends in the loop. Before that the caller's trap vector is still in place.
* **[K1.12](evidence/K1.12.md)** proves this for every finite history of switches in one fixed layout that fits, from any PMP settings without a lock. Every committed window is that of the requested role. A wrong number, or an exception that ends in the loop, also ends the history. As long as the memory stays the same, every later call of the model's `try_step` then starts and ends in Machine mode, so no User instruction runs. Between two switches the caller has to leave the PMP registers alone and meet the entry conditions again.

K1 says what each single PMP check allows and that a switch installs the right window or stops. It does not cover whole User instructions, the kernel's own trap handler, saving and restoring registers, boot, a reset or real hardware. Which code encodes the addresses that the switch loads is also still open.

### Configuration and boot (K2)

* **[K2.1](evidence/K2.1.md)** fixes the [448-byte manifest format](docs/k2-manifest.md#the-format) and gives its encoder in Rocq. In the larger example, withdrawing one grant changes the policy but leaves the manifest bytes unchanged.
* **[K2.2](evidence/K2.2.md)** proves that the independent parser accepts exactly one byte string for each [outline](docs/k2-manifest.md#what-the-manifest-contains) whose numbers fit in 64 bits and refuses all other strings. Encoding the outline it returns gives back the same bytes.
* **[K2.3](evidence/K2.3.md)** gives the [host check](docs/k2-check.md) in Rocq and proves it exact. It checks the revision, budget and layout against a trusted profile. Each client's stated code and data lengths must fit their parts. All four bytes at the entry must lie within the stated code length. An entry in padding fails even if the instruction fits in the part.

### The first steps in more detail

In the K0.1 model, client A may write its own data. If A tries to read B’s private data, the permission check returns `false`. The [Lean proof](proof/k01/Authority.lean) covers all 90 combinations of three roles, three operations and ten objects. The theorem `authority_exact` shows that the decision function allows exactly the 14 permissions in a separately written list.

One [negative control](evidence/K0.1.md#fixed-counterexamples) gave A permission to read B’s data while keeping the list fixed. Lean rejected the theorem for that precise mismatch. The proof concerns named objects. It leaves physical addresses, processor enforcement, calls, confidentiality and progress open.

The [handoff model](proof/k02/Profile.lean) checks the state before the first trusted instruction. Consider two changes to a matching state with full evidence. Locking physical memory protection slot 15 while it stays inactive violates the entry requirements even with boot code access intact. Losing the ability to fetch the boot code puts the state outside the minimum conditions for local checks.

Under the stated entry, bus, device and loader premises, the [K0.3 proof](evidence/K0.3.md) covers the fetch and retirement of one linked ADDI at `0x80000000` in the pinned, translated and repaired Sail model. The proof accounts for the register and program counter updates, the pending bit, the retirement counter and the ordered callback sites. Relinking with x6 as the destination made the fixed x5 theorem fail in both proof environments.

The [K0.4 Lean proof](evidence/K0.4.md#implementation-and-checked-scope) shows that the extractor accepts exactly the files that meet the profile. It recovers the declared entry point. At each address it distinguishes a byte from the file, a zero from segment fill and a gap outside all segments. Moving a data segment by one page preserved its contents and declared permissions. Lean rejected the assertion that its first byte still occupied the old address.

All 16 [QEMU qualification checks](docs/k02-profile.md#target-qualification-checklist) remain open. Actual loading, machine entry, boot and processor enforcement remain unproved.

## Where to start

* The [roadmap](ROADMAP.md) traces the work from the first linked instructions to M5, the shared-kernel acceptance criteria.
* The [research comparison](docs/research.md) explains where the read policy and M5 tests come from. This implementation has its own proof and release history. It inherits no seL4 results and needs no separate research checkout.
* The [K0.1 reproduction instructions](evidence/K0.1.md#reproduction) identify the pinned Lean toolchain and the commands for checking the proof, changing individual permissions and replaying the original. With the pinned toolchain installed, run [`./dev verify K0.1`](docs/harness.md#replay-k01) to replay the proof and all three controls.

## Inspect the roadmap locally

Run these commands from the repository root with a POSIX shell, Git and Python 3.10 or later.

```sh
./dev check --structure
./dev packet K0.2
./dev matrix
```

`check --structure` validates the roadmap. `packet` prints a step’s requirements, prerequisites and control. `matrix` lists the declared dependencies of each M5 criterion and the final release. None of these commands checks a proof or approves a result.

To check the proofs, [replay them on your own machine](docs/replay.md). You need ARM64 macOS or x86-64 Linux, and all tools come from public sources. Some [other checks](docs/replay.md#what-this-shows), such as the comparison with QEMU in K0.8, still need the maintainer’s machine.

## Contributing

Questions, counterexamples and corrections are welcome as issues. Code and proofs from outside are not accepted yet. Report a suspected vulnerability [privately](https://github.com/kuzelan/.github/blob/main/SECURITY.md).

Use [focused checks](docs/harness.md#coordinator-workflow) during development. At each [checkpoint](docs/harness.md#checkpoints) an independent reviewer runs the full verification, including `./dev check`, once on the final candidate. The maintainer reviews the PR and its evidence. The merge itself records approval.

AI assistants draft this project’s code, proofs and documents. The maintainer is a person, directs the work and decides on every merge.

“Independent” means that the reviewer did not write the change. It does not mean a person. So far the independent reviews and the reviewers’ runs come from [separate AI sessions](docs/ai-development.md#independent-review). They use the same machine, the same tools and often the same model family as the work they check, so errors common to both remain possible.

Keep the implementation, executable specification, proofs, image builder, service and replay scripts together so reviewers can trace changes from instructions to proofs. Version the reproduction instructions, expected results and review records. Keep raw logs private under `.evidence/`. The records cite unpublished logs and review reports by path and digest. Record provenance in [the third-party list](THIRD_PARTY.md) and check licensing before importing source code.

See the [project instructions](AGENTS.md), [development harness](docs/harness.md), [proof and review rules](docs/proofs.md) and [AI development principles](docs/ai-development.md).

## Licensing

Copyright © 2026 Kuzelan contributors.

| Material | Licence |
| --- | --- |
| Code, proofs, tests and configuration | [BSD-2-Clause](LICENSE) |
| Documentation, meaning all Markdown files | [CC BY 4.0](LICENSES/CC-BY-4.0.txt) |

Two files contain more than short fragments from other projects. The [third-party list](THIRD_PARTY.md) names them and has their notices. [REUSE.toml](REUSE.toml) maps the files to licence identifiers.
