# K0 · Prove the first machine instructions

[Roadmap](../../ROADMAP.md) · [Contract](../contract.md) · [Step rules](../proofs.md)

**Exit criteria**

Rebuild a minimal linked program and machine-check a bounded U-mode round trip, a protection denial, timer arrival at each instruction boundary and paired observations for symbolic loads. Select the instruction proof route before expanding the trusted code. Keep the experiment separate from release images.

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

<a name="first-change-to-make"></a>

## K0.1 memory authority model

The maintainer accepted [K0.1](../../evidence/K0.1.md) for the finite U-mode memory model only. Each role has its own Code and Data objects. Store, Grants, Kernel and Devices complete the closed set of objects. The model excludes physical addresses. Processor enforcement remains open. K5.1 and K2.4 cover call, receive and reply rights separately.

The specification lists the permitted triples from the [authority table](../contract.md#allowed-authority-after-release). An independent decision function applies role and object rules. Neither representation depends on the other. The checked equivalence covers all 90 queries, with 14 permissions and 76 denials.

```text
for every r in {A, B, S}, op in {Read, Write, Execute} and object o
    allowed(r, op, o) iff
        (o = Code(r) and op in {Read, Execute}) or
        (o = Data(r) and op in {Read, Write}) or
        (r = S and o in {Store, Grants} and op = Read)
```

A and B may write their own Data. S may read Store and Grants. No role may access another role’s Code or Data. All access to Kernel and Devices is denied. Each of the three K0.1 controls adds one permission to the decision function with the table fixed. Each must identify the offending triple and break `authority_exact`. Restore and replay after each change.

## Dependencies and measurements

* **K0.1–K0.3.** Export the exact checker assumptions and count every manually supplied fact. Check the first instruction at its linked address. K0.11 depends on K0.2 and can proceed independently of the instruction proofs. Its definitions were accepted in Lean and are now [in Rocq](../k11-rocq.md).
* **K0.4–K0.6.** Compare the model’s trap and protection semantics with the selected target. Record unsupported configuration options and any required model changes.
* **K0.7–K0.10.** Replay the round trip at a second legal base. Two placements test feasibility. K0.7 also requires a proof for one address-dependent instruction at every allowed base. Later machine proofs must cover every placement in the declared family.
* **K0.12.** After K0.7, the QEMU decoder (K0.8) and protection denial (K0.9) can proceed independently. K0.10 follows K0.9. K0.12 requires both K0.8 and K0.10.
* **[Checkpoints](../harness.md#checkpoints).** K0.7–K0.8 complete one call and compare it with QEMU. K0.9–K0.10 cover the protection denial and the timer. K0.11–K0.12 supply the shared definitions and the proof route, which K1.1 and K3.1 both need. K0.9 waits for the first merge. K2.1, K4.2 and K5.1 wait for the third.

Rebuild in a fresh directory and record proof and replay times, resource use, the effort to update the proof after a one-instruction change and the limits of the observer.

## Fixture and timer scope

K0.5–K0.8 assume a fixed legal physical memory protection (PMP) state with all individual interrupt sources disabled. K1 and K2 must establish the PMP conditions. K0.10 and K3 replace the interrupt assumption.

For K0.10, enable the machine timer interrupt in `mie` and keep the source undelegated. Distinguish a pending interrupt in `mip` from delivery. Clearing `mstatus.MIE` alone does not mask machine interrupts in U-mode. Check delivery immediately after each privilege return against the interrupt eligibility and trap-return rules in [RISC-V Machine-Level ISA 1.12 §§3.1.9 and 3.3.2](https://docs.riscv.org/reference/isa/v20211203/_attachments/riscv-privileged.pdf#nameddest=subsection.3.1.9). The [K0.2 specification baseline](../k02-profile.md#specification-baseline) pins the architecture. K0.3 will pin the executable semantics for the proof.

Cover a single arrival at every instruction boundary, including masked M-mode sections and both returns. Include a late arrival during the last instruction. Observe through acknowledgement and the next safe return. [Machine-Level ISA 1.12 §3.2.1](https://docs.riscv.org/reference/isa/v20211203/_attachments/riscv-privileged.pdf#nameddest=subsection.3.2.1) allows repeated trap entries while the machine timer interrupt pending bit (`MTIP`) clears. Prove exactly one logical expiry despite those entries. K3 and K4 must cover arbitrary repeated arrivals and the actual timer device.

## Route decision

Record time and resource limits for proof replay and a one-instruction change before running the experiments. K0.12 requires all K0.7–K0.10 and K0.12 proofs within those limits, a complete assumption report, the expected control results and a recorded decision to proceed.

Check both placement obligations, the trace decoder, protection denial, timer delivery and the full symbolic load class. Include PMP configuration and address writes, readback, any required fence and the derivation of the acknowledgement bound in ticks. The decoder must distinguish other enabled instructions from illegal encodings. Never classify other enabled instructions as traps to simplify the load proof. K3.6 covers those classes.

A missing result, exceeded limit or failed experiment keeps K0.12 open and blocks K1.1 and K3.1. If the route fails, record the last checked statement, the first missing semantic rule and a smaller reproducer. Resolve the failure before adding privileged code. A decision to proceed covers only the instruction proof route. K4.2 must still qualify the timed model and justify the step-to-tick rule against the full machine model.
