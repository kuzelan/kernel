# How to close one increment

[Roadmap](../ROADMAP.md) · [Target claims](contract.md)

**One change, one precise claim, one replayable proof and one way to catch a wrong implementation.** Every roadmap row is open initially. A row is a review unit. Split it further if its proof cannot be reviewed as one argument. Keep its parent open until the smaller proofs compose.

## Evidence required at every step

1. **Specify first.** Write a quantified statement, including observations, assumptions, allowed failure and termination conditions. Give a satisfying instance and a failing example. Ask a reviewer to challenge the statement independently of the implementation.
2. **Build and prove together.** Implement the row and check the theorem in the pinned prover. At a model step prove a model property. At a machine step prove the behaviour of the relevant linked bytes against the selected semantics. At an integration step compose existing theorems and discharge their preconditions. Carry a working example forward.
3. **Try to break the claim.** Hold the specification and approved policy fixed. Change one instruction, value, binding or observation in a disposable copy. Require the named rejection or counterexample. For a proof mutation, demonstrate the wrong semantic outcome and a failed proof obligation. A timeout, broken build or mismatched file digest alone is inconclusive.
4. **Restore and replay.** Rebuild cleanly, replay the original proof plus all affected descendants, rerun the positive example and check observations. Compare exact bytes for each deterministic build. Record which checks are genuinely independent.
5. **Review and close.** Inspect the proof's complete assumptions and the evidence. No admitted lemmas, unchecked solver answers, abandoned cases, inconsistent premises, hidden kernel axioms or unrecorded trust changes. An independent reviewer must check specification, implementation boundary and controls before acceptance. A self-review remains provisional.

A machine routine can be proved under an explicit entry predicate before its caller exists. Record where that predicate will be established. A later integration theorem must supply it. A premise equivalent to the desired conclusion is a failed step. No new unproved kernel behaviour may enter the accepted build.

## Obligations that grow with the kernel

* For every new component of state, extend K3.1’s observation projection and public state list, then reprove that the projection covers all accessible observations. In particular include K4’s schedule inputs and K5’s counter, deferred calls and pending replies. Update the initialisation lemma for every initial phase, preservation, restoration and failure paths. Record where its concrete representation is checked. Reprove boot in the same increment that adds the state.
* At each client-observable boundary, prove preservation of the [paired relation](contract.md#paired-machine-executions), including error outcomes. Record the code and data allowed to differ between the two certified inputs. A successful forward simulation of each run leaves this obligation open.
* Each machine row states and proves its own layout quantifier, including bases, relocation, segment bounds and all address-dependent instructions. K0.7 replays a second placement and proves one address-dependent instruction for every allowed base. From K1 on, prove each claimed routine for every admitted placement or provide a checked, total per-layout derivation. K7.1 composes those results. A single-layout prototype stays provisional.
* K0.11 owns the shared predicate interfaces. K1–K5 use the applicable grant-independent structural assumptions. Separate production, grant diagnostics and FaultFixture certificates. Fix final costs and footprints at K6.9. K6.10 confirms agreement with the exact bytes and repeats both fault tests.
* Keep the mathematical supported family independent of the generator. Prove existence of certified implementations for the entire family and correctness for every accepted instance. Verify client byte placement separately from proving confinement for arbitrary client instructions.
* Separate the [external premises](contract.md#progress-assumptions-and-guarantees) from derived software costs. Record uniform constants and a joint model witness. Check both budget validators at the final costs. Trace every possible internal halt, quarantine or wait to a proof of exclusion or bounded completion. A software failure under those premises fails progress. Attribute late measurements to the observed cause or mark them unresolved. Rejection on an unsupported platform requires explicit minimum entry conditions.
* Keep production, paired, grant diagnostic, service-fault and rejected cases in different evidence records as described in [K7](steps/07-m5.md#evidence-by-instance). Link each result to its exact inputs. The roadmap graph is the planning inventory. Compare it with the prover’s dependency report and check the full transitive set.

## Proof route to test first

Start with the [RISC-V Sail model](https://github.com/riscv/sail-riscv) and its Rocq generation path. K0.7 must measure relocation. K0.9 and K0.10 must cover an actual PMP denial and pending timer delivery at every instruction boundary before selecting this route. K0.12 requires confinement and paired observations for an entire symbolic instruction class, all predeclared route limits met and a recorded decision to proceed. Pin model sources, configuration, generator, prover, axiom report, compiler, linker and simulator. Measure proof replay cost. Treat the feasibility of this route as an open engineering question.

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

Keep one record per step under `evidence/<ID>.md` when work begins. Keep large traces and disposable images in ignored local storage. Version small reproducible inputs, checkers and enough instructions to regenerate the observations. A release must have a clean rebuild route.

| Field | Fill in before closing |
| --- | --- |
| Identity | ID, dependencies and their revisions, code revision, policy and profile IDs, exact configuration and image identifiers |
| Statement | Theorem name and file, quantifiers including the machine layout range, preconditions, public observations, guarantee and remaining limits |
| Implementation | Changed paths, entry and exit conditions, exact verified routines or model, link to callers that establish each premise |
| Trust | Tool and model pins, complete axiom report, trusted device and boot assumptions, changes since previous record |
| Replay | Commands, inputs, checker output, expected witness, duration, resources and fresh run information |
| Control | One change, expected failure, actual failing condition, evidence that it ran, restored result |
| Decision | Open, provisional, accepted or superseded, independent review reference and unresolved issues |

A changed contract, profile, layout, toolchain, proof assumption or binary invalidates the corresponding record and dependent uses until replayed or covered by a checked transport theorem. Preserve the historical record. Separate quick local checks from a clean, pinned replay. Require both before release.

## Division of work with AI

Follow the [AI development principles](ai-development.md). Prepare a [work packet](harness.md) for each increment. Use AI to draft a small routine, propose lemmas, generate examples or explain failing obligations. Review the theorem against the original requirement before reading a proposed proof. Have someone else challenge the assumptions and control design. Only the pinned proof checker and reproducible observations count as technical evidence. Never weaken a statement simply to make automation succeed.
