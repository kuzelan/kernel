# Proof and review requirements

[Roadmap](../ROADMAP.md) · [Target claims](contract.md)

Each roadmap step starts open. Its review covers one precise claim, a replayable proof and a control that exposes an incorrect implementation. Split a step if its proof cannot be reviewed as one argument. Keep the parent open until the smaller proofs compose.

## Evidence required at every step

1. **Specify first.** Write a quantified statement, including observations, assumptions, allowed failure and termination conditions. Give a satisfying instance and a failing example. Ask a reviewer to challenge the statement independently of the implementation.
2. **Build and prove together.** Implement the row and check the theorem in the pinned prover. At a model step prove a model property. At a machine step prove the behaviour of the relevant linked bytes against the selected semantics. At an integration step compose existing theorems and discharge their preconditions. Carry a working example forward.
3. **Run the negative control.** Hold the specification and approved policy fixed. Change one instruction, value, binding or observation in a disposable copy. Require the named rejection or counterexample. For a proof mutation, demonstrate the wrong semantic outcome and a failed proof obligation. A timeout, broken build or mismatched file digest alone is inconclusive.
4. **Restore and replay.** Rebuild cleanly, replay the original proof plus all affected descendants, rerun the positive example and check observations. Compare exact bytes for each deterministic build. Record which checks are genuinely independent. The full replay runs at the [checkpoint](harness.md#checkpoints). It may [load compiled proofs](harness.md#reuse-compiled-proofs) and their recorded output if their inputs have not changed.
5. **Review the evidence.** Inspect the proof's complete assumptions. Exclude admitted lemmas, unchecked solver answers, abandoned cases, inconsistent premises, hidden kernel axioms and unrecorded trust changes. An independent reviewer must check the specification, implementation boundary and controls before the maintainer can accept the step. A self-review remains provisional.

A machine routine can be proved under an explicit entry predicate before its caller exists. Record where that predicate will be established. A later integration theorem must supply it. A premise equivalent to the desired conclusion is a failed step. No new unproved kernel behaviour may enter the accepted build.

## Write proofs for reuse

A finished proof stays valid until its text or something it depends on changes. Arrange new proofs so that a change reaches few of them.

* **Prove what the bytes are apart from what the instructions do.** One short proof says that these bytes are these instructions. Another says what the instructions do, at every address they may have. Moving or relinking code then repeats only the first.
* **Give each routine a contract:** what it needs at its entry and what it guarantees at its exit. Its callers use the contract and never its body.
* **Keep general results in files of their own,** apart from the proofs about one program.
* **Generalise at the second use.** Do not guess in advance what a later step needs.
* **Never weaken a theorem to make it faster or easier to reuse.**

The proofs of K0 stay as they are. If a later step needs a result that sits in a file about one program, move it then.

## Obligations that grow with the kernel

* For every new component of state, extend K3.1’s observation projection and public state list, then reprove that the projection covers all accessible observations. In particular include K4’s schedule inputs and K5’s counter, deferred calls and pending replies. Update the initialisation lemma for every initial phase, preservation, restoration and failure paths. Record where its concrete representation is checked. Reprove boot in the same increment that adds the state.
* At each client-observable boundary, prove preservation of the [paired relation](contract.md#paired-machine-executions), including error outcomes. Record the code and data allowed to differ between the two certified inputs. A successful forward simulation of each run leaves this obligation open.
* Each machine row states and proves its own layout quantifier, including bases, relocation, segment bounds and all address-dependent instructions. K0.7 replays a second placement and proves one address-dependent instruction for every allowed base. From K1 on, prove each claimed routine for every admitted placement or provide a checked, total per-layout derivation. K7.1 composes those results. A single-layout prototype stays provisional.
* From K1.8 on, the first step with a linked kernel routine, list each kernel instruction in the image as covered by a named theorem or as not covered. Put the counts in the [coverage table](../README.md#coverage).
* K0.11 owns the shared predicate interfaces. They are [Rocq definitions](k11-rocq.md). Import them and never restate one. K1–K5 use the applicable grant-independent structural assumptions. Separate production, grant diagnostics and FaultFixture certificates. Fix final costs and footprints at K6.9. K6.10 confirms agreement with the exact bytes and repeats both fault tests.
* Keep the mathematical supported family independent of the generator. Prove existence of certified implementations for the entire family and correctness for every accepted instance. Verify client byte placement separately from proving confinement for arbitrary client instructions.
* Separate the [external premises](contract.md#progress-assumptions-and-guarantees) from derived software costs. Record uniform constants and a joint model witness. Check both budget validators at the final costs. Trace every possible internal halt, quarantine or wait to a proof of exclusion or bounded completion. A software failure under those premises fails progress. Attribute late measurements to the observed cause or mark them unresolved. Rejection on an unsupported platform requires explicit minimum entry conditions.
* Keep production, paired, grant diagnostic, service-fault and rejected cases in different evidence records as described in [K7](steps/07-m5.md#evidence-by-instance). Link each result to its exact inputs. The roadmap graph is the planning inventory. Check the full transitive set against the prover’s dependency report. During development replay only the affected results.

## Proposed machine proof route

The accepted [K0.1 proof](../evidence/K0.1.md) uses Lean to check the finite U-mode memory authority model. It establishes which accesses the model permits. Processor enforcement remains open.

For machine proofs, evaluate the [RISC-V Sail model](https://github.com/riscv/sail-riscv) and its Rocq generation path first. Pin the model sources, configuration, generator, prover, axiom report, compiler, linker and simulator. Measure proof replay cost.

The [K0 route decision](steps/00-foundation.md#route-decision) is the merge of [K0.12](../evidence/K0.12.md#decision-on-the-route), which proposes to proceed with direct instruction proofs. That record has the measurements, the limits and the known weaknesses of the route. The decision covers only this route. K4.2 must still qualify the timed model.

* Prefer direct machine proofs for entry, traps, PMP and context switching. Use exact instruction bytes and relocation results. For a source proof, add a checked bridge to the linked bytes before accepting an executable claim. Assembly, ABI conventions, linker output and startup all need coverage.
* A smaller instruction model is acceptable only with a checked correspondence to the selected semantics over every reachable case. Proving the trusted program uses a subset still leaves the full enabled U-mode instruction set to confine. If a translation tool or external oracle is trusted, expose it and justify its exact role.
* Where a missing ISA feature blocks proof, reduce the supported profile, extend the semantics with review, or change the proof route. Record the gap. Do not model a timer, protection update or exception as already satisfying its kernel invariant.
* A host-side Rust or Verus proof may help with the read function. It provides a source result with its own assumptions. Require target correspondence or reprove the routine directly. Keep one authoritative behavioural specification.

## Release evidence chain

| Link | What to check | Failure that must remain visible |
| --- | --- | --- |
| Human intent → policy | Independently review allowed rights, platform operations, expected grants, reserved memory and public observations | The wrong intent can satisfy a correct theorem |
| Policy → manifest | Independent parser and comparison against approved policy, plus constructive acceptance witnesses | Shared generator and checker bug |
| Manifest → binary | Check program certificates, loader destinations, entry, segment bounds, zero-fill, immutable data and every executable byte | A correct source file linked at a wrong address |
| Binary → entry | Independently compare actual loaded memory and entry registers with the certified instance | Wrong loader, changed data or unobserved memory |
| Entry → running state | Proof over all transitions and read-only live comparisons at boot, switches, traffic, faults and recovery points | Correct startup followed by a stale mapping |
| Running state → M5 | Project raw observations into the proved events. Check identity, status, value, authority and delay independently | A serial success message with the wrong caller |

For confidentiality, state which store cells are fixed and derive that set from policy. Include a paired witness varying an ungranted own-row cell and one varying a peer cell. Check the full architectural observation even when decoded results agree. Keep the K5.12 service-fault fixture distinct from M5.2 grant cases and production evidence.

A digest indexes evidence. It cannot establish semantic equivalence. Treat the live observer as a diagnostic instrument outside the guest. It may pause a diagnostic run, read state and decode bytes. It must never repair state. Use separate unpaused runs for progress measurements. Any required but unobservable right leaves acceptance open.

## Record format

Create one record per step at `evidence/<ID>.md` when work begins. Start it with the line `**Status: open.**` and remove that line when the step is finished. The [coverage table](../README.md#coverage) leaves open steps out. Keep large traces and disposable images in ignored local storage. Version small reproducible inputs, checkers and enough instructions to regenerate the observations. A release must have a clean rebuild route.

| Field | Required information |
| --- | --- |
| Identity | ID, dependencies and their revisions, code revision, policy and profile IDs, exact configuration and image identifiers |
| Statement | Theorem name and file, quantifiers including the machine layout range, preconditions, public observations, guarantee and remaining limits |
| Implementation | Changed paths, entry and exit conditions, exact verified routines or model, link to callers that establish each premise |
| Trust | Tool and model pins, complete axiom report, trusted device and boot assumptions, changes since previous record |
| Replay | Commands, inputs, checker output, expected witness, duration, resources and fresh run information |
| Control | One change, expected failure, actual failing condition, evidence that it ran, restored result |
| Scope at freeze | Exact claim proposed for acceptance, if any, and all open issues, provisional results and exclusions |

Include independent review references in the [PR](harness.md#coordinator-workflow). Keep these and the results of the full run outside the frozen record. The maintainer approves the supported scope by merging the reviewed PR. For dependencies check that merge and its evidence or an applicable historical acceptance record. Open or provisional claims remain unresolved.

A changed contract, profile, layout, toolchain, proof assumption or binary invalidates the corresponding record and dependent uses until replayed or covered by a checked transport theorem. Preserve the historical record. Separate quick local checks from a clean, pinned replay. Require both before release.

## AI assistance

Follow the [AI development principles](ai-development.md) and prepare a [work packet](harness.md) for each step. AI can draft a routine, propose lemmas, generate examples or explain failing obligations. Review the theorem against the original requirement before reading a proposed proof. Ask an independent reviewer to challenge the assumptions and controls. Only the pinned proof checker and reproducible observations count as technical evidence. Never weaken a statement to make automation succeed.
