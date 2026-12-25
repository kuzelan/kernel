# Kuzelan Kernel · Roadmap to M5

**90 planned increments across eight stages.** The maintainer has accepted [K0.1](evidence/K0.1.md) for the finite U-mode memory model only. [K0.2](docs/steps/00-foundation.md) is the next open row. Each row specifies a change, a mathematical obligation and a control designed to expose an incorrect result.

**Destination** — One single-hart RV64 kernel runs two isolated clients and a store service. For every deployment in the independently defined [supported family](docs/contract.md#acceptance-and-existence), prove a certified, bootable image exists. For every accepted image and admissible entry, prove the M5 guarantees under their stated assumptions. For confidentiality, compare pairs of instances. Each released image must also pass independent configuration checks and live trials.

[Kernel contract](docs/contract.md) · [Proof and review rules](docs/proofs.md) · [Research correspondence and exact M5 tests](docs/research.md)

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

## How to execute it

**For each row, specify → implement → prove → run → change one thing → restore → replay → review.** The proof accompanies the behaviour from its first appearance. A failed obligation keeps the row open. If it exposes a design problem, simplify the mechanism or split the row and keep the parent open. Every later stage must preserve the already established properties.

The **Needs** column defines direct prerequisites. Stage numbers give a reading order. The main dependency is the proof of actual privileged instructions. Shorter independent paths can run alongside it.

| As soon as this closes | Work that can proceed independently | Where the results join |
| --- | --- | --- |
| K0.1 | K4.1 schedule and K6.1–K6.3 read contract. K5.1 ABI follows K4.1’s retry rule and K0.11’s capacity minimum | K4.3 timer integration, K5.4 call path, K6.4 delivered parser |
| K0.2 | K0.3 machine experiment and K0.11 predicate interfaces independently. K2.1–K2.2 follow K0.11. K4.2 also needs K4.1 and K0.10 | K2.3 layout checker and K4.3 real timer |
| K0.11, K0.12 | K1.1–K1.12 PMP and K3.1 context representation | K2.6 trusted entry and K3.2 actual traps |
| K2.4 (requires K5.1) | K5.2–K5.3 route and pending-state model, K6.5 issuance and diagnostic certificates after K2.5 and K6.4 | K4.6 admission, K5.4 linked call and K6.6 service memory |

Follow the [AI principles](docs/ai-development.md) and [harness guide](docs/harness.md). Use `./dev check` to validate the plan, `./dev packet K0.2` to prepare work, and `./dev matrix` to trace the release gates. The graph includes cross-stage prerequisites. K7.7 and K7.8 may proceed after K7.5 while K7.6 remains open. Every branch must rejoin at K7.10.

Use a [review record per increment](docs/proofs.md#record-format). A proof of the pure read function can close its own row while the target implementation remains open. A passing QEMU demonstration cannot close a machine proof. Treat changes to assumptions like changes to code.

## Review changes in proposal v0.5.1

* K0.7 must cover an address-dependent instruction at every allowed base. K0.12 stays open until the proof route meets its recorded limits. K5.1 now waits for K0.11’s identifier minimum.
* K6.8–K6.10 build, check and replay both service-fault fixtures on the final kernel. K7.1 must derive the same image-specific evidence for each new variant. Quarantine preserves delivery. A missed service deadline blocks all further user entry.

## Review changes in proposal v0.5

* K0.12 tests a complete symbolic instruction class before choosing the proof route. K4.2 checks the timed machine relation and target clock before timer integration.
* K2.9 proves bounded startup for all admitted entries and phases. K3.9, K4.7 and K5.9 extend it. K6.12 and K7.2 compose it with the progress proof. K0.11 and K7.1 require useful client time and enough invocation IDs.
* K5.1 supplies kernel-initiated transitions as well as user operations to K2.4. K6.8 links production, both grant diagnostics and both service-fault fixtures before K6.9 freezes costs. K6.10 certifies those same bytes.
* K0.11 adds a symbolic footprint and a separate service-fault certificate. K6.9 checks both costs and sizes on the final bytes. K6.10 separately replays quarantine and expiry on the final kernel.
* The confidentiality theorem treats grant policy as public and aligns each client’s observations independently of frame numbers. All ungranted cells remain protected.

## Review changes in proposal v0.4

Three new increments bring the plan to 89. All earlier IDs remain stable.

| Requirement | Where to prove it | Control |
| --- | --- | --- |
| Protect every ungranted cell, including the caller’s own | K6.3, K6.5, K6.7 and K6.11 lead to the two-run proof in K7.6 | Change A1 or an omitted A0 and reveal a bit outside the decoded reply |
| Derive progress from external conditions | K6.8–K6.10 discharge the service premise. K6.12 excludes every internal stop and proves completion. K7.9 checks both clients | Park the hart on a malformed A operation while the hardware still meets its bounds |
| Check the actual operations and slot budgets | K5.1 precedes K2.4. K5.9 covers the linked dispatcher. K4.11 ties both K2 checks to K4.6. K6.9 replays them with final costs | Omit an operation, reduce a tight budget by one tick or supply a stale profile |
| Define every call after a service fault | K5.8–K5.12 prove and exercise quarantine until cold boot. K6.12 rules it out in production | Fault S for A, preserve a prior reply and require later B calls to fail without entering S |

## Review changes in proposal v0.3

The original 80 IDs are stable. Six new rows add proof obligations. K0.11 branches off the machine experiment to specify the shared interfaces. Each change below addresses a design finding and still needs its stated evidence.

| Finding | Where to verify the change |
| --- | --- |
| 1. A late refusal could reveal peer activity | K4.1 fixes the policy before K5.1. K4.6 defers without a visible refusal. K4.10 and K5.11 compare outcomes across the cutoff. |
| 2. A valid layout could lack a buildable image | K0.2 and K0.11 define entry and the family schema. K0.7 checks relocation. K2.5 owns the trusted loader handoff. K7.1 requires existence for every supported deployment. |
| 3. The initial proof omitted denial and asynchronous events | K0.9 checks a denied load. K0.10 covers each interrupt boundary before selecting the proof route. |
| 4. The first authority lemma allowed unintended rights | K0.1 requires exact membership for all role, memory operation and object combinations. K5.1 and K2.4 cover invocation rights. |
| 5. Single-run refinement leaves confidentiality open | K3.5–K3.6, K4.10, K5.11, K6.11 and K7.6 compose a relation between two machine executions. |
| 6. Boot omitted future state and failed checks | K0.2 defines the wider entry envelope. K2.6 covers rejection. K4.7 and K5.9 extend boot before user release. |
| 7. Interrupt handling and phase dependencies were implicit | K3.2–K3.9 distinguish trap origin and polling. K4.4 proves bounded preemption. K2.9 and K4.6 declare cross-stage prerequisites. |
| 8. Timing assumptions could be vacuous | K4.2 and K4.8 model symbolic uniform costs. K6.9 freezes the numbers and checks joint machine witnesses. K7.9 separates measurement verdicts. |
| 9. Production and diagnostic evidence could be mixed | K0.11 separates shared premises. K6.5 owns the diagnostic certificates completed by K6.10. K7.2, K7.4 and K7.10–K7.11 check inputs and coverage. |
| 10. Terminal failures and reply lifetime were ambiguous | K5.3 and K5.6–K5.8 specify terminal outcomes, no reuse and unreachable client actions. The v0.4 progress proof above replaces the former health condition. |

## Why this kernel is small

* Keep privilege separation, explicit authority, protected calls and checked refinement. Precompute a fixed rights table and three windows. Every additional right or mutable binding creates another proof obligation.
* Bind identity and schedule in the kernel. Keep tenant keys, grants and read semantics in S. This keeps a change to the data policy local when the interface, timing and layout contracts still hold.
* Start with one hart, fixed memory, bounded register messages, one pending request per client and a cyclic schedule. Defer dynamic processes, general capability transfer, VM hosting, multicore and instruction extensions.
* Freeze an independent policy before generating the image. Prove the validator sound for the whole supported family and certify the actual bytes and state of every release. A change outside that family reopens the affected proofs.

## Planning checkpoints

| When | Decision to make |
| --- | --- |
| First 72 hours | Attempt K0. Measure the trap path, protection denial and asynchronous timer proof. Record the first unsupported rule if it does not |
| End of week 2 | Re-estimate from accepted steps, proof replay time, reviewer time and change cost. Separate machine proofs, model proofs and integration work in the estimate |
| Every two weeks | Rebuild the latest accepted configuration from scratch. Identify the longest unresolved proof dependency, retire unused features and revise the forecast |
| Day 90 stretch review | Aim to demonstrate the M5 request history on our kernel. Report exactly which executable, configuration and system properties have been proved. Keep any incomplete criterion open |
| Release | Accept only after K7.11. A date cannot waive a theorem, an independent replay or a failed control |

The earlier three days of AI-assisted research give a useful pace for experiments. They do not measure the cost of proving a new implementation. Use the first privileged proof, first whole switch and first integrated service proof to revise the forecast. An unsupported ISA detail or an unbounded timer path can dominate the schedule.

## After the baseline

1. **CVA6 qualification.** Choose an exact RV64 RTL revision and configuration. Check real PMP behaviour, timer, boot, instruction surface and device map against the contract. Run the same images where possible in RTL simulation and then on an FPGA. Relink and recertify where the memory map changes. Track which behaviours are proved in hardware and which remain assumptions.
2. **Performance.** Freeze an equal-work comparison for switch, protected call and end-to-end read. Report instructions, measured cycles, latency distribution and worst-case bounds separately. Maintain the same policy, results, fault handling and progress contract. No speedup is assumed.
3. **Custom instructions.** Only after profiling, choose one measured bottleneck. Specify its ISA meaning, prove equivalence against the accepted software path, add the QEMU model and RTL, then prove decode, state effects, fault and interrupt behaviour. Replay M5 and compare costs before admitting a new profile.

Hardware procurement, public repository creation and any change to the original research history are separate decisions.
