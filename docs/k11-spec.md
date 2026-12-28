# K0.11 · Shared definitions for every later step

[Requirement](steps/00-foundation.md) · [Contract v0.5.1](contract.md) · [K0.2 profile](k02-profile.md) · [Diagnostic instances](research.md#diagnostic-instances) · [Evidence](../evidence/K0.11.md)

## Claim

K0.11 defines the predicates of the contract's [acceptance and existence](contract.md#acceptance-and-existence) section on abstract inputs and proves how they divide. The claim is about these definitions only. No machine step, encoder, checker, image, cost or boot is claimed.

1. **One shared premise, three uses.** `Structural` holds for production images, grant diagnostics and service-fault fixtures alike, and never mentions whether a grant matches its request.
   * `Accepted(P,C,I,s)` holds exactly when `Structural` holds with the production service and C agrees with the policy P.
   * `Diagnostic(case,P,C,I,s)` holds exactly when `Structural` holds with the production service and C agrees with P in all but the one changed grant of the case.
   * `FaultFixture(case,C,I,s)` holds exactly when `Structural` holds with the test service of the case and C is a manifest that some policy approves.
2. **Nothing hides in the shared premise.** For **every** checked manifest, **every** well-formed grant table put into it and every service variant there are an image and a state satisfying `Structural`. So the shared premise cannot constrain grants, not even by accident.
3. **All three branches are inhabited** for every manifest that some policy approves. Production approval, under any policy, refuses every diagnostic manifest and refuses every fault image presented with its manifest. At one layout no image is both an accepted and a diagnostic one, whatever manifests come with it.
4. **Both directions of existence**, at the level of these definitions. Every accepted instance realises a supported deployment. For every supported deployment there are C, I and s that realise exactly it and are accepted.
5. The [obligations](#obligations-for-later-rows) that later rows must discharge are stated as named propositions. Points 2, 3 and 4 hold under the ones listed there, which are premises and not results.

## Where the definitions live

**In Lean**, in `proof/k11`, on top of the unchanged K0.1 and K0.2 files. The definitions quantify over policies, manifests and layouts, and K0.1, K0.2 and K0.4 already have the authority relation, the handoff and the load view in Lean. The host checkers of K2 will compare with them.

**The machine proofs are in Rocq, and nothing checked connects the two.** That is a trusted link and is recorded as one:

* A Rocq theorem of K1 to K5 states the part of `Structural` that it needs as a Rocq record over the generated register file and RAM. Each field carries the name of the Lean field it transcribes.
* The [correspondence table](#correspondence-with-the-rocq-state) fixes the register or address behind each field. The evidence of the row that adds a field compares the two texts by eye. A reviewer checks it.
* `Env`, `BudgetOK`, `Derived` and `BoundedBoot` meet the step relation of K4.2, which projects to the pinned model and is therefore in Rocq. K2.7, K2.9, K4.2, K4.5, K4.6 and K4.11 restate them there in the same way. The transcription is then trusted for a conclusion as well as for a premise.
* A Rocq premise without a Lean field is **not** supplied by `Structural`. It is a premise about the platform, the External row of K0.2, and each theorem reports it as such.
* K2.5 derives `Structural` in Lean. Using that result for a Rocq theorem rests on the transcription. No step may call the pair one checked proof.
* A later row can shrink the link, for example by generating both texts from one source. K0.11 does not promise it.

## Inputs

| Input | Meaning | Left to |
| --- | --- | --- |
| Policy P | Three yes/no answers, one for each grant of the approved maximum: A0, A2 and B0. The approved store: two rows of three optional 32-bit values. The initial data of each client | Reviewed outside the proof |
| Manifest C | The **candidate**: profile revision, subjects, routes, requested access, layout, initial phase, four slot lengths, grant table, store, and each client's code, initial data and entry address | K2.1 encodes it |
| Grant table | For each client and readable key an optional pair of numbers (tenant, key). **Any** pair can be written down | K6.6 encodes it |
| Layout | Start and size of 15 parts: boot, kernel text, fixed kernel data, kernel state (contexts, pending records, counters, release flag), stack, scratch, manifest input, store, grants, and code and data of A, B and S | K1, K2.3 |
| Image I | A byte or nothing at every address, as [K0.4's](../evidence/K0.4.md) lookup gives it, and where the four K0.2 pages start | K2.5 |
| State s | K0.2's register and device fields, and a byte at every address | K2.5, K2.10 |
| Profile T | The **trusted**, versioned constants: revision, cost vector c, footprint f, the pinned boot, kernel, fixed-data and service bytes for each layout, and the three encodings | K2.1, K4.6, K6.6, K6.9 |

T is one argument of every predicate below. A candidate cannot choose any of it. The service bytes come in three variants: production, synchronous fault and expiry. The image carries store and grant table preloaded in their parts. Whether boot copies or only checks them is left to K2.7.

A policy can express neither a mismatched grant nor (B,2): approving key 0 for A means the pair (A,0) and nothing else. The candidate's table can. This is what makes the two separable.

### Costs

c has three parts with different types.

* **Hardware** bounds one instruction with its fetch, the data accesses of one instruction, one timer access, one interrupt delivery, the delay between a timer comparison and its pending bit, and the stall bound, the number of operations in a row that are sure to take at least one tick together.
* **Software** has one number per routine: boot, trap, switch, reset, service, cleanup.
* **Demand** has the slot times that K4.6 derives from the other two, [below](#budget).

`Env(c)` takes **only the hardware part** as its argument, so no software cost can be assumed through it. It says of a finite sequence of timed operations: none is an outside write, reset or hardware failure, each takes at most the bound of its kind, and any run as long as the stall bound takes at least one tick. The delay of the pending bit overlaps other operations, so K4.2's step relation has to state that bound. That the machine follows its ISA is that relation too, and not part of `Env`.

`Derived` says that every run of a routine's linked paths, finished or not, that satisfies `Env` takes at most the routine's software cost. It takes those paths as a parameter, which proofs about linked code supply. This is an obligation and never a premise.

### Footprint and fit

`Fits(f,L)` is arithmetic only. Every part has at least the size f demands, starts on f's alignment and lies in [`0x80000000`, `0x87e00000`), K0.2's RAM below the FDT. Any two parts are at least f's guard distance apart. Boot starts at `0x80000000`. Boot, stack, scratch and input each hold at least the 4096 bytes that K0.2 observes. Every part that some role may access has a power-of-two size of at least 8 bytes, the smallest NAPOT region, and is aligned to it.

### Budget

`BudgetOK(c,b)` for the four slot lengths b in the order A, S for A, B, S for B. It uses these demands of c:

| Demand | Covers |
| --- | --- |
| Opening | The trap and switch that open a client slot, up to the first user instruction |
| Admission | The trap and switch of one call, or of one deferred retry |
| User work | A **number of instructions**, each charged with its fetch and data accesses at worst-case cost |
| Service | The trap and switch that open a service slot, the reset, the service, the trap that takes the reply and the cleanup |
| Transition | The delay of the pending bit, interrupt delivery, trap and switch at the end of any slot |
| Guard | The ticks before a wrap in which no deadline is set |

**Rule.** The number of user instructions is positive. Each client slot holds opening, admission and user work together. Each service slot holds the service demand. Each length together with the transition is at most the guard, so that a deadline set outside the guard cannot wrap. Each length plus the guard is below 2^64.

K0.11 fixes these names and this rule. The numbers and their derivation are K4.6's. A retry happens at the opening of a fresh slot in place of a new admission, so it is not added to it.

### Public minima

* **User work.** From `BudgetOK`, what each client slot has left after opening and admission holds a fixed positive number of ordinary user instructions at worst-case cost.
* **Identifiers.** `EnoughIds`: each client's limit is at least 2 and at least the longest release history it needs. K5.1 chooses the limit and K7.1 measures the histories.

### G(X)

`G(X)` is the set of cells (X,k) with k in {0,2} for which the table has exactly the pair (X,k) in X's slot for k. Two stores **agree for X** when they are equal, in presence and value, on G(X). Everything else may differ: X's key 1, X's keys without a grant, and the peer's whole row. The same set computed from a policy equals the one computed from any manifest that agrees with it.

## Predicates

| Predicate | Definition |
| --- | --- |
| `Checked(T,C)` | Shape: the subjects are exactly 0, 1, 2, the routes exactly A→S and B→S, and the requested access exactly K0.1's `allowed` for the object each part belongs to. The profile revision matches. `BudgetOK`. `Fits`. Client code and data fit their parts, and each client's entry address is a multiple of 4 whose four bytes lie inside its code, not in the zero fill behind it. Every grant is **well formed**: both numbers are below 256 |
| `Agrees(P,C)` | The grant table of C is the one P approves, and the store of C and the initial data of each client are P's. P fixes no client code, entry address, layout, phase or slot length, so none of these is compared |
| `Valid(T,P,C)` | `Checked` and `Agrees`. K2.4's host checker decides it |
| `Linked(T,P,C,I)` | Byte level only. Every byte of every part is the pinned, encoded or client byte for it, followed by zeros. Store and grants are the encodings of what **P** approves, and the initial data of each client is P's. No content is longer than its part and no byte lies outside the parts. The four K0.2 pages start where C's layout puts them |
| `Entry(I,s)` | State fields only. [K0.2's `Entry`](#entry) for the four pages of I, and RAM holds every byte of I |
| `Accepted(T,P,C,I,s)` | `Valid`, `Linked` and `Entry` |
| `Structural(T,v,C,I,s)` | `Checked(T,C)`, the bytes as in `Linked` with service variant v and with store, grants and initial data from **C**, and `Entry` |
| `Diagnostic(T,case,P,C,I,s)` | `Checked`. C agrees with P except that the case replaces one grant: case 6 puts (A,2) into A's slot for key 0, case 7 puts (A,0) into A's slot for key 2. Whatever P has there is replaced, so exactly one slot differs. The bytes as for production, with the grants of C. `Entry` |
| `FaultFixture(T,case,C,I,s)` | Some policy makes C `Valid`. The bytes as for production but with the test service of the case, synchronous fault or expiry. `Entry` |
| `Supported(T,d)` | A deployment d is a policy, layout, phase, slot lengths and each client's code, data and entry address. `Fits`, the client bytes and entries fit, `BudgetOK`, and the clients' data is the policy's |

No definition mentions a build, a proof, a certificate, a checker's answer, a boot or an execution. The contract also asks a diagnostic for its **code certificates**. They are results about linked code, so K6.5 adds them as a separate conjunct over this `Diagnostic`.

### Entry

K0.2 compares four pages at four fixed addresses. K0.11 keeps that predicate and **changes only where it looks**: the four pages are read from RAM at the starts that the image gives, and K0.2's `Entry` is applied to the result unchanged. All further bytes of the image are compared directly.

Prove that this is a generalisation. For the image with K0.2's four starts and exactly its four pages, the new `Entry` holds of a state exactly when K0.2's holds of the same state. K0.2's four access flags now speak of whole parts: every byte of boot can be fetched, every byte of scratch read and written, and every byte of the stack written.

K0.2's `BootEnvelope` is used through the same view and follows from `Entry`. Like K0.2's it compares the first page of boot only. K2.6 adds what it needs of a longer boot and of the kernel text.

### Bounded boot

A specification over a step relation and a slot-opening predicate that K4.2 and K4.7 supply. It ranges over every state that is `Structural`, with **every** service variant and grant table, so a boot that stops at a mismatched grant fails it. For every finite run of steps from there that satisfies `Env`:

* if the run has not reached the opening of the initial phase, some further step exists and the run extended by it still satisfies `Env`, and
* if the run has taken more ticks than the software cost of boot, it reached that opening within that cost.

`Env` must also hold of the empty run. This excludes a stall bound of zero, under which `Env` holds of no run and the rest would say nothing. An opening of an idle slot counts. The bound is the *derived* software cost and appears in no premise.

### Obligations for later rows

| Proposition | Says | Owner |
| --- | --- | --- |
| `Sized` | For every fitting layout, every checked manifest and each of the three service variants, the pinned and encoded contents are no longer than f demands for their parts | K2.1, K6.6, K6.8 |
| `Faithful` | Followed by zeros, the encodings of two different stores differ, and so do those of two different well-formed grant tables | K6.6 |
| `Distinct` | On every fitting layout each test service, followed by zeros, differs from the production service | K5.12 |
| `Priced` | Opening, admission, service and transition are each at least the sum of the bounds and software costs that their row names | K4.6 |
| `Derived` | Software costs cover the linked paths | K4.5, K6.9 |
| `Buildable` | A given builder and a given loader turn every supported deployment into a manifest that realises it, an image and a state that are `Accepted` | K2.5, K7.1 |
| `BoundedBoot` | Above | K2.6 to K2.9, K6.12 |
| `Nonempty` | Some deployment is supported under the frozen c and f | K7.1 |

Every existence statement in points 2, 3 and 4 uses `Sized`. The refusal of a fault image uses `Distinct`, and that of a diagnostic image under another manifest uses `Faithful`. All are shown to hold for the example profile.

## Witnesses

One small example profile with short made-up byte strings, simple encodings and made-up costs. It is a model of the definitions, not a proposal for K2, K4 or K6.

**Each predicate has a satisfying and a failing instance**, and each failing one changes exactly one thing:

| Predicate | Failing change |
| --- | --- |
| `Checked` | A fourth subject. A route A→B. Read access of A to the store. Another revision. A client slot one tick short. A service slot one tick short. A slot one tick too long for the guard. No user instruction. A part one byte too close to its neighbour. A stack one byte too small. A window of 4 bytes. Client code one byte too long. An entry address in the padding. A first instruction that ends in the padding. A grant number of 256 |
| `Valid` | The policy approves one grant less. One store value differs. A client's initial data differs. (B,2) in the table |
| `Linked` | One byte of kernel text. One byte of zero fill. One extra byte outside every part. A policy with other client data |
| `Entry` | One byte of RAM. `mie` set to `0x80` |
| `Structural` | One byte of the production service, which is no fault variant either |
| `Diagnostic` | The unchanged production manifest. A manifest with both grants changed |
| `FaultFixture` | The production image. A manifest with a mismatched grant |
| `Supported` | A slot one tick short. Client data that differs from the policy's |
| `Nonempty` | A profile without user work, under which no deployment is supported |
| `Env` | One operation a tick too slow. One outside write. A clock that stands still |
| `EnoughIds` | A limit of 1. A limit below the history |
| `BoundedBoot` | On a toy step relation, boot that takes one tick too long, boot that gets stuck, boot whose clock stands still, boot that stops at a mismatched grant and a stall bound of zero |
| `Sized`, `Faithful`, `Distinct`, `Priced`, `Derived`, `Buildable` | A profile whose kernel is one byte too long. A grant encoding that forgets the table. A test service equal to the production one. A service demand of 0. A path one tick too long. A builder that forgets one byte |
| Agreement for X | Two stores that differ in every cell outside G(A) agree for A and not for B |

## Mandatory control

In a disposable copy add one conjunct to the grant part of the shared premise `Checked`: every grant in the table must **match its request**, tenant equal to the caller and key equal to the requested key. This is what production guarantees and what a hurried author might put there. Nothing else changes.

Two fixed theorems come after the definitions and before every other theorem of K0.11. `matched_checked` says that the production manifest satisfies `Checked`. `mismatched_checked` says the same of the well-formed mismatched manifest of case 6. Require Lean to accept the changed definitions and the first theorem, which shows that the added condition is not simply false, and to reject **only** the grant part of the second, with the message that the decision procedure proved this proposition **false**. An unsolved goal, a type error, another theorem or a timeout supplies no control. The changed text is compiled up to and including that theorem, because later proofs use the changed premise too and would add further errors. Restore and reproduce the original result.

## Correspondence with the Rocq state

For the K1 to K5 proofs. The left column is the Lean field, and the right one its counterpart in the pinned model as K0.3 to K0.10 use it.

| Lean | Rocq |
| --- | --- |
| `pc`, `mode` | `PC`, `cur_privilege` = `Machine` |
| `status`, `misa`, `mie`, `mip`, `mtvec`, `menvcfg`, `mhartid`, `mimpid`, `mconfigptr`, `marchid`, `mscratch`, `mepc`, `mcause`, `mtval` | The registers of these names (`mstatus` for `status`), 64 bits on both sides |
| `mcounteren`, `mcountinhibit`, `mvendorid` | The registers of these names, 32 bits in the model and 64 in K0.2. The upper half is zero |
| `cfg`, `pmpaddr` | Entries 0 to 15 of `pmpcfg_n` and `pmpaddr_n`, which have 64 |
| `count`, `granularity` | The model constants `sys_pmp_count` = 16 and `sys_pmp_grain` = 0, which means 2^(0+2) = 4 bytes |
| `event`, `counters` | `mhpmevent` 3 to 31, and `mcycle`, `minstret` and `mhpmcounter`. The [model](k03-sail.md) makes all 29 selectors accessible, so its value stands for a *readable* zero. The Lean state also allows an absent selector, which has no counterpart |
| `mtimecmp`, `mtime`, `msip` | The model's own registers of these names |
| `x` | `x1` to `x31` |
| `ram` at a | `mem a`, an argument of the reply relation and not part of the register file |
| `enable`, `threshold` | None. The model has no PLIC |
| `isa`, `hartCount` and the four access flags | None. The model has one hart and decides access itself |

These Rocq premises have **no** Lean field, so `Structural` does not supply them: `hart_state`, `elp`, `minstretcfg`, `mcyclecfg`, `pma_regions`, `htif_tohost_base`, `medeleg`, `mideleg`, `hedeleg`, `hideleg`, `senvcfg`, `mseccfg`, `satp`, `vtype`, the external interrupt signals, the trigger records, `written_trigger_index`, `written_event_index` and the configuration constants. Most of them stand for K0.2's statements that translation, delegation and counter filtering are absent on the target.

## Trust and replay

Lean 4.24.0 as [pinned for K0.1](../evidence/K0.1.md), with the K0.2 command line options. No Mathlib. The Lean input is the unchanged K0.1 and K0.2 files followed by K0.11's. List every axiom that every reported theorem uses. Only Lean's own `propext`, `Quot.sound` and `Classical.choice` may appear, and each use is reported.

The clean trial, the control and the restoration are phases of the checkpoint's one verifier and take seconds.

## Outside this claim

The meaning of any byte: no encoder, parser or format (K2.1, K2.2, K6.6). No checker and no equivalence with one (K2.3, K2.4, K2.7, K4.11). No number for a cost, footprint, slot or identifier limit (K4.6, K5.1, K6.9). No relation between two running machines: K0.11 defines G(X) and agreement of stores, and K3 to K7 define and prove the paired executions. No execution in the boot envelope outside `Entry` (K2.6, K2.7). No loader and no claim that a real state satisfies `Entry`. No state facts at a routine boundary after entry: trap, switch, reset, service and cleanup have only their costs here. K2.7 states the invariant that boot establishes, and K1 and K3 to K6 those facts for their own routines. Nothing says that one image cannot be read as two manifests with different layouts (K2.2). No checked link between Lean and Rocq. All 16 K0.2 target groups stay open.
