# Kuzelan Kernel · Roadmap to M5

**90 planned increments across eight stages.** On `main`, the maintainer has accepted each step listed below for the claim in its record. All 16 [QEMU qualification groups](docs/k02-profile.md#target-qualification-checklist), actual loading, machine entry, boot, processor enforcement and all five [M5 criteria](docs/research.md#m5-acceptance-requirements) remain open. The [README](README.md#coverage) counts what is covered.

## Accepted so far

### Groundwork (K0)

* **[K0.1](evidence/K0.1.md)** covers the finite user-mode memory model.
* **[K0.2](evidence/K0.2.md)** covers the candidate machine specification and abstract handoff model.
* **[K0.3](evidence/K0.3.md)** covers one linked ADDI at `0x80000000` in the pinned, translated and repaired Sail model under its stated premises.
* **[K0.4](evidence/K0.4.md#maintainer-decision)** covers host-side extraction under load profile v1. The proof covers the declared entry point, segment bytes, zero-fill and permission flags.
* **[K0.5](evidence/K0.5.md#maintainer-decision)** covers a linked MRET and the first User instruction under the stated conditions in one Sail model fixture.
* **[K0.6](evidence/K0.6.md)** covers the trap from a linked User ECALL to the first Machine handler instruction in that fixture.
* **[K0.7](evidence/K0.7.md)** covers the complete call and return at every allowed base, with linked files at two of them.
* **[K0.8](evidence/K0.8.md)** proves a decoder for that call and compares the two files with QEMU. It proposes one change to the pinned launch.
* **[K0.9](evidence/K0.9.md)** covers one protection window that linked code installs, for every allowed base, and a User load that it denies.
* **[K0.10](evidence/K0.10.md)** covers one timer interrupt arriving at any instruction boundary of the call and return, for every allowed base and under a declared step-to-tick rule of the simulator.
* **[K0.11](evidence/K0.11.md)** defines acceptance, entry, structure, budgets and existence for every later step and proves that no shared premise requires a grant to match its request. The definitions are now [in Rocq](docs/k11-rocq.md), next to the machine proofs.
* **[K0.12](evidence/K0.12.md)** proves a total partition of the pinned decoder and, for every load with symbolic operands, one-step confinement and equal observations in two related states. It proposes to proceed with the instruction proof route.

### Memory protection (K1)

Steps that share a specification share an entry.

* **[K1.1 to K1.3](docs/k1-regions.md)** give exact checks for physical addresses, regions and disjointness, for the PMP encoder and the layout checker to use.
* **[K1.4 and K1.5](docs/k1-entries.md)** do the same for the regions and the rights that one PMP entry can express.
* **[K1.6 and K1.7](docs/k1-encoding.md)** compute the address value of an entry, read any register values as off, a region with rights or refused, and compare all 16 entries with what was asked for.
* **[K1.8](docs/k1-slot.md)** is about the first linked routine of the kernel. It proves that, under its entry conditions, the routine programs one entry, reads it back and returns with the requested values in it. It also proves, under other conditions, that the hart stays in Machine mode after a failed comparison.
* **[K1.9](docs/k1-window.md)** proves the priority and default rules for one PMP check in the pinned model, for any settings that the comparison of K1.7 accepts, and what it allows in User for each role's window. It also proves that, under the stated conditions, `checked_mem_write` issues only authorised writes, even before a fault.
* **[K1.10](docs/k1-switch.md)** proves that, under its entry conditions, the linked routine clears all 16 PMP slots, installs the requested window, checks both configuration words and all eight requested addresses, and returns. With a layout that fits and the selected role's arguments, the User PMP checks of K1.9 then give exactly that role's permissions.
* **[K1.11](docs/k1-commit.md#one-switch)** proves that, under its entry conditions, a wrapper around that routine returns with the requested window and its number in the marker, or ends in a loop if the number is wrong. After its first four instructions and up to its return, a Machine exception between two instructions leads to the same loop. A failed comparison leads to one of two loops and a fetch that PMP denies to the first, under conditions of their own.
* **[K1.12](docs/k1-commit.md#histories)** proves by induction over any finite history of switches, in a layout that fits, that every committed window is that of the requested role. A wrong number, or an exception that leads to the loop, ends the history, and no User instruction runs after it. The caller has to preserve the PMP registers between two switches and meet the entry conditions again.

This finishes K1. K2 has to provide boot and the first entry conditions. K3 has to provide the kernel's trap handler, the saving and restoring of registers and the return to User. K3.6 must account for the effects of whole User instructions. Which code encodes the addresses for the switch is still open.

### Configuration and boot (K2)

* **[K2.1](evidence/K2.1.md)** gives the manifest encoder in Rocq. For every checked candidate whose profile revision fits in 64 bits, it writes 448 bytes.
* **[K2.2](evidence/K2.2.md)** proves that the independent parser accepts exactly the encodings of outlines whose numbers fit in 64 bits. Under the [profile and image conditions](docs/k2-manifest.md#one-image-one-candidate), two checked candidates for the same image agree in every field, with requested access compared one request at a time.
* **[K2.3](evidence/K2.3.md)** gives the [host check](docs/k2-check.md) in Rocq. Assume `profile_revision T < 2^64`. For every candidate C, `Checked T C` holds exactly when the check returns C's outline on C's own encoding and C's grants are well formed. The manifest omits the grants.

No later [K2 step](docs/steps/02-boot.md) is ready. K2.4 waits for [K5.1](docs/steps/05-calls.md), which needs [K4.1](docs/steps/04-time.md). K2.7 also needs [K3.1](docs/steps/03-execution.md).

## Design and proof scope

The target is a kernel for one RV64 hart with two mutually distrustful clients, A and B, and an immutable read service, S. The kernel binds each call to the running client, controls physical memory protection (PMP) and reserves time for all three roles. S checks the caller’s grants and interprets tenant keys.

A fixed rights table, three role-specific memory windows and a cyclic schedule limit the state that can change on a switch. Messages fit in registers and each client can have one pending request. Dynamic processes, general capability transfer, virtual machine hosting, multicore execution and custom instructions are outside the baseline.

The [contract](docs/contract.md#acceptance-and-existence) defines the supported deployments independently of the image generator. M5 requires two complementary results.

1. Every supported deployment has a certified, bootable image. The proof must cover every supported combination of layout, sizes, grants, data, budgets and initial phase, and all fitting client programs.
2. Every accepted image at every admissible entry enforces the read policy, confines each client and preserves peer progress under the stated machine assumptions. Confidentiality requires comparing pairs of accepted instances.

Each released image also needs independent configuration checks and live trials. The first target is QEMU. No performance or physical processor claim follows from that target.

## Plan at a glance

| Stage | Steps | Working result | Proof required to exit |
| --- | ---: | --- | --- |
| [K0 · First machine instructions](docs/steps/00-foundation.md) | 12 | A minimal program enters user mode, traps and returns under QEMU | The exact linked instructions cover the round trip, a forbidden load and timer arrival at each boundary. Check paired behaviour across the entire load class |
| [K1 · Physical memory](docs/steps/01-memory.md) | 12 | Install and replace role-specific PMP windows | Access is exact, all switch prefixes are safe and failures remain contained |
| [K2 · Configuration and boot](docs/steps/02-boot.md) | 10 | Build a checked image and release only a fully prepared system | Policy, manifest and installed state agree for all accepted inputs and startup orders |
| [K3 · Execution and traps](docs/steps/03-execution.md) | 10 | Switch three isolated contexts and contain user faults | Arbitrary user instructions and every return preserve memory, register and processor authority |
| [K4 · Time reservations](docs/steps/04-time.md) | 11 | Preempt a busy client and reserve time for its peer and service | Prove frame bounds, indistinguishable outcomes across the cutoff and matching host and boot budget decisions |
| [K5 · Protected calls](docs/steps/05-calls.md) | 12 | Two clients call a stand-in service through fixed routes | Prove identity binding, service quarantine and paired outcomes through delivery |
| [K6 · Tenant read](docs/steps/06-service.md) | 12 | Run the actual immutable read service | Prove the M1 contract, confidentiality of ungranted cells through a call and bounded progress under external assumptions |
| [K7 · M5 acceptance](docs/steps/07-m5.md) | 11 | Rebuild and replay a release covering M5.1–M5.5 | Compose all earlier proofs, discharge local premises, check instances and independently repeat |

## Dependencies across stages

The **Needs** column in each stage lists direct prerequisites. The stage numbers give a reading order. For example, the pure read function can be proved before the machine can deliver a call.

| Work | Dependencies and points of integration |
| --- | --- |
| Schedule and read policy | K4.1 and K6.1–K6.3 can start from K0.1. K5.1 uses the retry rule from K4.1 and the minimum invocation identifier capacity from K0.11. K6.4 needs that call interface to parse delivered requests. |
| Machine and configuration | K0.3 and K0.11 branch from K0.2. K0.11 supplies the shared definitions for K2.1–K2.3. K1.1 and K3.1 require both K0.11 and the instruction proof decision at K0.12. |
| Boot and traps | K2.3 uses the K2.2 parser and requires K1.7 and K1.9. For every layout that fits, K1.9 shows that eight PMP slots suffice for each role's window. K2.4 checks the user and kernel operations defined at K5.1. K2.6 needs K1.12 and the loader handoff from K2.5. K2.7 needs K3.1. K3.2 uses the boot result from K2.10. |
| Timing and calls | K4.2 needs K4.1, K0.11 and the timer experiment at K0.10. K2.9 uses the timing model. K4.3 integrates the timer after K3.10. K5.2–K5.3 use K2.4 to define routes and pending calls for K4.6. K4.11 connects the host and boot budget checks to K4.6 before K5.4 links the call path. |
| Service and release | K6.5 uses the parser from K6.4 and the handoff from K2.5 to certify grant selection. K6.6 also needs K5.12. K6.11 and K6.12 establish separate confidentiality and progress results for K7.1. |

Each step pairs a change with a proof obligation and a control that should expose an incorrect implementation. The [proof rules](docs/proofs.md) require a witness, the expected failure, restoration, clean replay and independent review. A failed obligation keeps the step open. Later work must preserve earlier results and recheck affected proofs when assumptions change.

## What the proofs must rule out

* **A proof that works at only one address.** K0.7 checks an address-dependent instruction at every allowed base. K0.12 also requires the linked round trip, a denied load, timer delivery across instruction boundaries and paired observations for the full symbolic load class within the recorded limits. K4.2 separately checks the timing model and clock.
* **A leak outside the reply.** K4.6 defers a late call without a visible refusal. K4.10 and K5.11 compare outcomes across the cutoff. K7.6 compares each client’s visible steps across runs, independently of frame numbers. Grant policy is public. Changing an ungranted cell, even in the caller’s own row, must reveal nothing through registers, memory, faults or replies. Elapsed time and microarchitectural side channels are outside the [comparison](docs/contract.md#paired-machine-executions).
* **A bound that assumes the service succeeds.** K2.9, K3.9, K4.7 and K5.9 extend the boot proof as state is added. K6.8–K6.10 establish service costs and fit on the final bytes and check both budget validators. K6.12 must exclude internal stops and prove completion from [external assumptions](docs/contract.md#progress-assumptions-and-guarantees). K7.9 tests progress under load in both directions.
* **Confusing two service failures.** A synchronous fault attributable to an active invocation before its deadline quarantines S until cold boot. Earlier committed outcomes survive. Unfinished calls and later valid calls receive a transport error. If the deadline arrives without a committed outcome, global containment prevents further user entry and delivery. K6.10 must replay both cases on the final kernel. K6.12 must rule out both failures in production under the external assumptions.

## Release decision

[Stage K7](docs/steps/07-m5.md) requires evidence for the exact bytes of each variant. Production images, paired executions, grant diagnostics, service-fault fixtures and rejected candidates have [distinct evidence requirements](docs/steps/07-m5.md#evidence-by-instance). K7.7 and K7.8 can proceed after K7.5 while K7.6 remains open. K7.10 brings all five criteria together.

**Release requires K7.11.** An independent reviewer must rebuild the images and replay the proofs, controls, restored cases and timing runs from a clean checkout. The [harness](docs/harness.md) lists declared dependencies with `./dev matrix`. Compare them with the actual theorem dependencies at K7.2 and again at K7.11. A missing proof, failed control or unknown criterion blocks acceptance.

## After the baseline

1. **CVA6 qualification.** Choose an exact RV64 RTL revision and configuration. Check real PMP behaviour, timer, boot, instruction surface and device map against the contract. Run the same images where possible in RTL simulation and then on an FPGA. Relink and recertify where the memory map changes. Track which behaviours are proved in hardware and which remain assumptions.
2. **Performance.** Freeze an equal-work comparison for switch, protected call and end-to-end read. Report instructions, measured cycles, latency distribution and worst-case bounds separately. Maintain the same policy, results, fault handling and progress contract. No speedup is assumed.
3. **Custom instructions.** Only after profiling, choose one measured bottleneck. Specify its ISA meaning, prove equivalence against the accepted software path, add the QEMU model and RTL, then prove decode, state effects, fault and interrupt behaviour. Replay M5 and compare costs before admitting a new profile.
