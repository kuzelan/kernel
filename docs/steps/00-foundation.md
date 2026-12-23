# K0 · Prove the first machine instructions

[Roadmap](../../ROADMAP.md) · [Contract](../contract.md) · [Step rules](../proofs.md)

**Exit** — Rebuild a tiny linked program and machine-check a bounded U-mode round trip, an actual protection denial, a timer arrival at every boundary of the short routine and a paired proof for symbolic loads. Use this to select a proof route before expanding the trusted code. Keep this experiment isolated from release images.

| ID | Needs | Implement | Prove | Control |
| --- | --- | --- | --- | --- |
| K0.1 | — | Pin the checker and implement the finite memory authority relation independently of the specification table. | Prove exact membership for every subject, operation and object. Derive confinement and positive witnesses. | Separately allow A to write Store, read B’s data or execute private data. Require each incorrect edge to fail. |
| K0.2 | K0.1 | Pin a candidate profile, QEMU version, settings and clock mode, time base, interrupt sources and the minimum boot envelope. Enumerate Entry fields using an abstract initial byte map. | Exhibit admissible and rejectable initial states with one hart, adequate PMP capacity, disjoint RAM and devices. Do not assume boot succeeds. | Leave a control unclassified. Distinguish detectable locked slots from inaccessible boot code. |
| K0.3 | K0.2 | Pin the ISA semantics and translation to the checker. Assemble and link one RV64 integer instruction in a fixed segment. | Fetching these actual bytes at the declared aligned PC changes exactly the specified register and PC under explicit fetch conditions. | Change the destination register with the same entry conditions and break the postcondition. |
| K0.4 | K0.3 | Write a reproducible image extractor covering load segments, zero-fill, entry and execution permissions. | Accepted extracted bytes match the declared in-memory segment at each address. Reject ambiguous overlapping destinations and out-of-range offsets. | Modify a segment address while keeping its contents intact. |
| K0.5 | K0.4 | Set up a tiny user page, M-mode trap vector and fixed legal protection state in a fixture with all individual interrupt sources disabled. Execute a linked return to U-mode. | From those explicit conditions, the first U instruction executes at the chosen user PC with the intended privilege and trap target. | Change the return privilege and show the U-mode postcondition fails. |
| K0.6 | K0.5 | Execute a U-mode environment call and enter a tiny M-mode handler. | The exact instruction traps with the specified cause, saved PC, previous privilege and vector address. | Substitute an illegal instruction and require a different cause. |
| K0.7 | K0.6 | Advance the saved PC for that call, set a constant result and resume the test code. | Compose to the first resumed instruction. Replay at a second legal base. For one address-dependent instruction prove fetch and effect at every allowed base symbolically or by a checked total derivation. Measure relocation proof effort, frame conditions and step bounds. | Omit the PC advance and witness a repeated call. |
| K0.8 | K0.7 | Replay from a fresh build in QEMU, capture entry and exit state, and build a trace decoder. | The decoder maps the certified start and end states to the stated call and result. Recheck the composed theorem with the rebuilt bytes. | Exchange the pre-trap and post-trap PC observations. Require a named mismatch. |
| K0.9 | K0.7 | Program and read back one PMP window, fence where required, then attempt one forbidden aligned U-mode load. | Prove the linked PMP writes install the intended access. The load raises the expected fault at that PC. The load changes neither destination nor memory. | Change only the PMP permission to allow the load and observe the known word. |
| K0.10 | K0.9 | Add one enabled machine timer interrupt and derive a tick bound on acknowledgement under a declared step-to-tick rule. Vary its arrival across the short round trip. | At each instruction boundary, including masked M-mode sections and both returns, prove correct pending state and exactly one logical expiry with preserved PC and result under bounded assertion and deassertion. | Drop the saved PC or clear the pending event prematurely. Show a repeated call or a missed delivery. |
| K0.11 | K0.2 | Specify Supported, Valid, Linked, Entry, Structural, Accepted, Diagnostic and FaultFixture on abstract inputs. Parameterise footprint f and split c into external Env(c) bounds and derived costs. Specify bounded boot, BudgetOK(c,b), minimum user work, public ID capacity and G(X). | Prove the abstract decomposition into shared low-level premises and policy-specific obligations for all three branches. State the existence and layout obligations that later rows instantiate. | Substitute the production grant-match condition into a shared premise. A well-formed mismatched diagnostic witness must expose the mistake. |
| K0.12 | K0.8, K0.10 | Exercise the pinned decoder on the full enabled integer load class with symbolic operands and fixed protection. Measure replay and change cost. | Prove a total decode partition into loads, other enabled instructions and illegal encodings. For every load prove one-step confinement and matching observable effects in two related states, including denied and faulting loads. Close only with all route limits met, controls checked and a recorded decision to proceed. K3.6 owns the other classes. | Omit a load width or change a fault destination in one run. Require a coverage or paired-state failure. An exceeded limit must also block closure. |

## First change to make

Start K0.1 with a finite relation over roles, operations and named objects. Give each role its own Code and Data objects, with separate Store, Grants, Kernel and Devices objects. Transcribe the [authority table](../contract.md#allowed-authority-after-release) into an explicit enumerated list of allowed triples. Implement the decision function separately using role and object rules. Prove its output equivalent to list membership without deriving one representation from the other. Keep physical addresses out of this first proof.

Use a closed object type with no implicit “other” access. For U-mode roles the decision function must satisfy

```text
for every r in {A, B, S}, op in {Read, Write, Execute} and object o
    allowed(r, op, o) iff
        (o = Code(r) and op in {Read, Execute}) or
        (o = Data(r) and op in {Read, Write}) or
        (r = S and o in {Store, Grants} and op = Read)
```

The first record covers memory permissions only. K5.1 and K2.4 own call, receive and reply rights. Derive A and B local writes, S reading Store, no peer writes and no access to Kernel or Devices. Hold the table fixed and require the three individual controls in K0.1 to identify the exact offending triple. Remove each change and replay. The first record should explicitly say that processor enforcement remains open.

## Route decision

Before running the probes, record time and resource limits for proof replay and a one-instruction change. Require all K0.7–K0.10 and K0.12 proofs within those limits, a complete assumption report and the expected controls. Include PMP configuration and address writes, readback, any required fence, and the acknowledgement tick derivation. K4.2 must justify the time rule against the full machine model. Never classify other enabled instructions as traps to simplify the load proof. K3.6 still owns their full coverage. A missing result, exceeded limit or failed probe keeps K0.12 open and blocks K1.1 and K3.1. A decision to proceed covers the instruction proof route only. K4.2 must still qualify the timed model.

## First 72 hours

* **Day 1** — Try K0.1–K0.3. Export the exact checker assumptions and count every manually supplied fact. The most useful result is a checked instruction at its linked address.
* **Day 2** — Try K0.4–K0.6. Check the model against the selected target's trap and protection semantics. Record unsupported configuration options and any model changes needed.
* **Day 3** — Attempt K0.7–K0.10. K0.9 can proceed from K0.7 independently of the QEMU decoder. Begin K0.12 once those branches join. Defer the route decision until the second placement, universal address-dependent instruction, decoder, denial, timer and symbolic load proofs are complete. Rebuild in a fresh directory and collect proof time, proof maintenance effort after a one-instruction change and observer limitations.

K0.11 branches from K0.2 for the configuration work. It need not delay the instruction experiment. Universal placement coverage is required for every placement in the declared family. Two bases test feasibility and cannot establish the general result.

These are experiment timeboxes. If the proof route fails, record the last checked statement, the first missing semantic rule and a smaller reproducer. Resolve that before adding more privileged code. K1 and K2 must establish the real PMP conditions. K0.5–K0.8 use a deliberately restricted fixture. K0.10 and K3 replace that interrupt premise. For the timer case set the individual enable in `mie`, ensure the source is not delegated and distinguish pending `mip` from delivery. Clearing `mstatus.MIE` alone does not mask machine interrupts while executing U-mode. Check delivery immediately after privilege returns. [RISC-V machine-level specification](https://docs.riscv.org/reference/isa/v20240411/priv/machine.html)

The single-arrival model includes late arrival during the last instruction. Extend the observation through acknowledgement and the next safe return. Allow repeat trap entries due to delayed clearing of the timer pending bit. Prove they produce no second logical expiry. K3 and K4 must still cover arbitrary repeated arrivals and the real timer device. [Machine timer semantics](https://docs.riscv.org/reference/isa/v20240411/priv/machine.html)
