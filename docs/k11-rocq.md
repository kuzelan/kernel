# K0.11 in Rocq · One home for the shared definitions

[K0.11 specification](k11-spec.md) · [Contract v0.5.1](contract.md) · [Evidence](../evidence/K0.11-rocq.md)

## Decision

**From K1 on, the shared definitions are the Rocq files in [`proof/k11`](../proof/k11/Shared.v).** Every machine proof imports them. No later step restates one of them or uses the Lean version. K0.2's list of what an observer has to read, `Key` and its classification, is no shared definition and stays in Lean for K2.10.

K0.11 was accepted with its definitions in Lean, while the machine proofs are in Rocq. Its specification therefore planned that the rows of K1 to K5 copy the fields they need into Rocq by hand, and that a reviewer compares each copy by eye. That would have been a trusted link in every one of those rows. This change makes the comparison **once**, for all definitions together, and before anything depends on them.

This page replaces these parts of the K0.11 specification: *Where the definitions live*, *Correspondence with the Rocq state* and *Trust and replay*. All its other sections stay in force, with the [differences](#what-differs-from-the-lean-text) below. The Lean files and their record stay unchanged as history. `tools/k12_verify.py` still replays them.

## Claim

1. **The definitions say the same.** Each predicate, cost rule and obligation of the K0.11 specification has a definition in Rocq with the meaning that the specification gives it. The one exception is `BoundedBoot`, [below](#what-differs-from-the-lean-text). This is compared by a reader and not proved.
2. **What was proved of them holds here too.** Each claim of K0.11 and each satisfying and failing instance is proved again in Rocq, without any axiom and without any function that the model leaves undefined. The one exception is `entry_generalises`, [below](#what-differs-from-the-lean-text).
3. **The state is the machine's.** `Entry` and `Envelope` speak of the register file of the pinned model and of RAM as the proofs of K0.5 to K0.12 use them, and of a `board` for the ten things that K0.2 observes and the model has no register for. `Entry` holds whatever the registers contain that it does not mention.
4. The mandatory control of K0.11 has the same effect.

No machine step, encoder, checker, image, cost or boot is claimed.

## Files

| File | Content | Uses the model |
| --- | --- | --- |
| `Shared.v` | Authority, policy, manifest, layout, costs, `Checked`, `Agrees`, `Valid`, image bytes, `Linked`, G(X) and the obligations that speak of no state | No |
| `Handoff.v` | The state, `Envelope`, `Entry`, `Accepted`, `Structural`, `Diagnostic`, `FaultFixture`, `Buildable`, `BoundedBoot` | Its register file only |
| `Sample.v` | The decision procedures for the clauses of `Checked`, the example profile and the two theorems of the control | No |
| `Facts.v` | What holds for every profile and policy | Its register file only |
| `Instances.v` | A satisfying and a failing instance of each predicate | Its register file only |

## What differs from the Lean text

| Lean | Rocq | Why |
| --- | --- | --- |
| K0.2's `State`, with a field for each register that a loader can observe | `regs`, the model's register file. `memory`, a byte at every address. `board`: the number of harts, whether the ISA is the right one, the four access flags, the number and the grain of PMP entries, and the enable and threshold words of the PLIC | No register is left to transcribe |
| `mcounteren`, `mcountinhibit` and `mvendorid` have 64 bits | They have 32, as in the model | The upper halves do not exist |
| An event selector is absent or zero | All 29 are zero | The model has all of them |
| Free fields for `x1` to `x31`, `mtime`, the counters and the trap saves | Not mentioned | Every register that `Entry` leaves out is free |
| K0.2's `Entry` and `BootEnvelope`, applied to a view of the state through the image's four pages | The same conditions, written with the image's page addresses in place | No view to define |
| `entry_generalises`: with K0.2's four pages at K0.2's four addresses, `Entry` is K0.2's | Not repeated. It compares with K0.2's Lean text | It stays proved for the Lean version, whose shape this one has |
| Stores, grant tables, layouts, slot lengths and the clients' data are functions | They are records with one field for each argument. The access that a manifest requests stays a function | Two records are equal when their fields are, without an axiom. For the requested access `Shape` compares every value, and K2.2 has to state its round trip in the same way |
| `BoundedBoot` ranges over every `Structural` state | It ranges over those whose registers also satisfy `target`, a new argument that says what the machine fixes in the `platform_registers`. For every `Structural` state there has to be one that satisfies `target` and differs in no other register, nor in the board or memory. So `target` cannot leave out an image, a grant table, a service variant or a value that K0.2 allows, such as a pending timer. The definition does not stop a `target` from reading other registers too, and so from choosing another platform for each start. A reader of K2.9 has to check that its `target` speaks of the listed registers only | K0.2's `State` has no such registers, so nothing could go wrong in them. The register file has. With an empty memory map, for example, the machine cannot fetch and never boots |
| `linked_unique` says that the two images are equal | It says that they agree at every address and in their four page starts | Equality of functions needs an axiom |
| `unseen_free` builds the store in which one cell changes | It takes any store that differs from the first in no other cell | The same claim, without a function that updates a store |
| `K01.allowed` | `authorised`, with `authority_exact` and the three denials of K0.1 proved again | K0.1 is in Lean |
| Short names such as `Case`, `Slot`, `Holds`, `allowed` | `GrantCase`, `ScheduleSlot`, `HoldsBytes`, `authorised` and so on. The names of the contract stay | Every name is unique across all machine proofs |

`Entry` has **no** condition for these model registers, which are the `platform_registers` of `Handoff.v`: entries 16 to 63 of `pmpcfg_n` and `pmpaddr_n`, entries 0 to 2 of `mhpmevent`, `hart_state`, `elp`, `minstretcfg`, `mcyclecfg`, `pma_regions`, `htif_tohost_base`, `medeleg`, `mideleg`, `hedeleg`, `hideleg`, `senvcfg`, `mseccfg`, `satp`, `vtype`, the external interrupt signals, the trigger records, `written_trigger_index` and `written_event_index`. K0.2's state has no field for them. Most stand for what K0.2 requires of the target itself, such as no delegation and no translation. A theorem that needs one of them states it as a premise about the platform and reports it, as before. K2.9 states them as the `target` of `BoundedBoot`. A register that is in neither K0.2's state nor this list stays free there too, until a row adds it to the list. The proofs of K0.7 to K0.12 need several, among them all 64 PMP entries.

## What stays trusted

* **The definitions themselves.** A wrong one gives a correct theorem about the wrong thing.
* **`board`.** The model has no register for these ten things, so only the check of the real board can support them. For two of them it has constants that agree: `sys_pmp_count` is 16, and `sys_pmp_grain` is 0, which means 4 bytes.
* **The four access flags of `board`.** The model decides each access itself, from the PMP registers, `pma_regions`, `mstatus` and the privilege, and no flag has an effect on it. Under `Entry` its answer follows from the zero PMP entries and a premise on `pma_regions`. Under `Envelope` alone it does not: a locked PMP entry that forbids the fetch is compatible with `can_fetch = true`. K2.6 and K2.7 speak of every state in the envelope, so they have to state that the model grants what the flags say, as a reported premise about the platform, or put such a condition in place of the flags.
* **The bytes of an image, and where there are none.** `image_byte` stands for what K0.4's extractor reads out of a file. The extractor and its proof are in Lean, so K2.5 will take the bytes and the gaps from what it prints, as the machine proofs of K0 do. With the derivation in Lean, as planned before, this link could have rested on the extractor's theorem. It is one kind of link, set up in K2.5 and used again in K5.12 and K6.5, in place of a hand copy in many rows.

## What this means for later rows

* K1 to K7 state their premises and results with these definitions.
* K2 builds its encoder, its checkers and the derivation of `Structural` for the same definitions, so in Rocq. K0.11 had planned them in Lean. How a checker runs on a host is K2's decision, and an answer computed outside Rocq is trusted as such.
* A row that has to change a definition changes it here, and the proofs that use it are compiled again. K1.2 did so: `in_part` is now the case of a new definition, `in_extent`, for the extent of a part, with the same meaning.

## Control

As in the [K0.11 specification](k11-spec.md#mandatory-control). In a disposable copy the shared condition on grants also requires that each grant **matches its request**. Require Rocq to accept the changed definitions and `matched_checked`, and to reject `mismatched_checked` in its last step, with `Unable to unify "true" with "false"` at that position. It means that the decision of `GrantsFormed` for this table is `false`. `Facts.v` and `Instances.v` are left out of that run, because the changed condition also breaks theorems in them, such as `mismatch_formed`.

## Checks

[`tools/proofs.py`](harness.md#reuse-compiled-proofs) compiles or loads these five files in front of the other machine proofs and requires that every theorem in them reports no assumption. `--control match` applies the control. The files need no [universal recheck](harness.md#checkpoints) of their own, because they use nothing that the model leaves undefined. The recheck at the end of K1 imports them.
