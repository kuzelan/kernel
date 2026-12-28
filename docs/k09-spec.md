# K0.9 · Protection installed by linked code, then a denied load

[Requirement](steps/00-foundation.md#fixture-and-timer-scope) · [Contract v0.5.1](contract.md) · [K0.7 specification](k07-spec.md) · [Evidence](../evidence/K0.9.md)

## Claim

Let b be **any** [allowed base](k07-spec.md#allowed-bases), U = b+4096 the User page and T = b+36 the trap vector. Take every state, RAM and permitted external response satisfying the [inputs](#inputs-independent-of-success). At the start **every protection slot is off**. Run eleven translated steps in order, `try_step 0 false` through `try_step 10 false`, each on the exact successor of the last. An execution exists. Every maximal execution terminates, performs exactly the listed effects and has these results.

| Call | PC | Privilege | Instruction | Result |
| ---: | --- | --- | --- | --- |
| 0 | b | Machine | `auipc x5, 1` | x5 = U |
| 1 | b+4 | Machine | `srli x5, x5, 2` | x5 = U/4 |
| 2 | b+8 | Machine | `addi x5, x5, 511` | x5 = U/4+511, the encoding of [U,U+4096) |
| 3 | b+12 | Machine | `csrrw x0, pmpaddr0, x5` | **Slot 0 address written** |
| 4 | b+16 | Machine | `addi x6, x0, 0x1c` | x6 = `0x1c`, NAPOT with **execute permission only** |
| 5 | b+20 | Machine | `csrrw x0, pmpcfg0, x6` | **Slot 0 configured. Slots 1–7 are written off** |
| 6 | b+24 | Machine | `csrrs x7, pmpaddr0, x0` | Read back, x7 = U/4+511 |
| 7 | b+28 | Machine | `csrrs x28, pmpcfg0, x0` | Read back, x28 = `0x1c` |
| 8 | b+32 | Machine | MRET | Enters User at U |
| 9 | U | User | `auipc x5, 0` | Retires, x5 = U |
| 10 | U+4 | User | `lw x10, 8(x5)` | **Denied.** Traps to Machine at T with cause 5, `mepc=U+4` and `mtval=U+8`. Does not retire, x10 unchanged |

The one window does two things. User may fetch only because of it, and the load is denied although its address U+8 lies in it. The word at U+8 is part of the image and known.

**Two permission cases.** The linked word at b+16 selects the case. `0x01c00313` is the **deny** case above. `0x01d00313` (`addi x6, x0, 0x1d`, read and execute) is the **allow** case for the [control](#mandatory-control). Lean, Rocq and the disk audit each derive the case from the linked bytes and reject any third word. The machine theorem takes the case as a parameter. Two fixed obligations about both linked files follow in this order: `denied_load_required`, then that the linked word in both files is `0x01c00313`. The claim proposed for acceptance needs both.

As in K0.7 these are calls by an external harness before any `tick_clock`. All eleven return false with the hart active, which says nothing about retirement, so prove that separately from the active step result and `minstret`.

### The installed access

A trap at one address would also follow from a window in the wrong place or from no window. So prove what the generated `pmpCheck` answers for **every** four-byte aligned address a in profile RAM, `[0x80000000,0x87e00000)`, for an instruction fetch, a data load and a data store of four bytes.

| State | User, a in [U,U+4096) | User, a elsewhere | Machine, every a |
| --- | --- | --- | --- |
| Start and after call 3, before the configuration write | All three denied | All three denied | All three allowed |
| After call 5 and at every later state, deny case | **Fetch allowed, load and store denied** | All three denied | All three allowed |
| The same states, allow case | Fetch and load allowed, store denied | All three denied | All three allowed |

A denial is the access fault of the access type. The answers must follow from the register values that the linked writes leave, at every allowed base, and not from a premise about the window. Machine access follows because no slot is locked.

### No fence

The image has none and needs none. ISA 1.12 §3.7.2 requires SFENCE.VMA after a PMP write only to synchronise with the virtual memory system and any PMP or address-translation caches, and ends: "If page-based virtual memory is not implemented, memory accesses check the PMP settings synchronously, so no SFENCE.VMA is needed" (page 61 of the [pinned document](k02-profile.md#specification-baseline)). The [required machine](k02-profile.md#required-machine) has no supervisor mode, no `satp` and Bare translation only. Show that the pinned decoder treats SFENCE.VMA (`0x12000073`) as illegal in this profile, so executing one would itself trap. No FENCE is needed either. [Volume I](k02-profile.md#specification-baseline) chapter 9, "CSR Access Ordering" (page 57), orders a CSR write before every later instruction whose behaviour it changes, and that covers both the User fetch and the load. FENCE.I concerns writes to instruction memory. A target with translation needs this decision again.

## Image

One assembly source and two linker scripts that differ only in their base, `0x80000000` and `0x87dfe000`. The format, load profile and binding are [K0.7's](k07-spec.md#image).

| Start | File offset | File bytes | Memory bytes | Words in address order |
| --- | ---: | ---: | ---: | --- |
| b | 4096 | 36 | 36 | `00001297` `0022d293` `1ff28293` `3b029073` `01c00313` `3a031073` `3b0023f3` `3a002e73` `30200073` |
| U | 8192 | 12 | 4096 | `00000297` `0082a503` `600dda7a`, then 4084 zero-filled bytes in memory |

`0x600dda7a` at U+8 is the known word, loaded as data and never fetched here. T = b+36 is past the file bytes. No instruction there is claimed or fetched. RAM outside the bytes of the image is arbitrary.

## Inputs, independent of success

The initial register file is [K0.7's](k07-spec.md#inputs-independent-of-success) at the same base with two differences: `mtvec` = T instead of b+4, and **all 64 protection configuration bytes and addresses are zero**. Slot 0 is therefore not preset. Slots 1–7 start off and are written off. Slots 8–15 are off by this input and are never written or read back, so a denial outside the window rests on it too.

Set before the linked code runs: PC = b, `mtvec` = T, `mepc` = U, `mstatus=0x200000000`, all individual interrupt enables zero. These choose where control goes. They grant no access, so they cannot supply the window. The kernel has to program them itself later (K2, K3), as it will its PMP slots. Show that generated `legalize_tvec` and `legalize_xepc` return them unchanged at every allowed base. All zero PMP registers are the K0.2 [Entry](k02-profile.md#reset-handoff-and-state-comparisons) requirement.

Free: every integer register including the old x10, the old `mcause` and `mtval`, both incoming `mip` values {0, `0x80`} and every other word that K0.7 leaves free.

**RAM premises.** The twelve words above at their addresses, with the case's word at b+16. They are stated as literal words, so every build proves both cases. For bases other than the two linked ones the premise is the words in RAM. No linked file is claimed for them.

**External replies.** K0.6's relation, extended by one rule so that an allowed load can finish: a plain untagged four-byte **data load** request at a four-byte aligned address in profile RAM gets the addressed bytes in little-endian order. The rule applies in both cases, so a load that wrongly reached the bus in the deny case would complete and contradict the claim. Stores, other sizes, other access kinds, choices and failures still have no reply, and reaching one defeats the claim. Prove that every execution under K0.6's relation is one under this relation, and prove existence, uniqueness and the bound for this relation itself.

Never assume a fetch, privilege, access decision, decode, exception, saved value or final state.

## Required observations

S0 is the start and Si the state after i calls. State them before and independently of execution.

1. For each call the active step result separately from the call: a retirement with the exact word, decoded instruction and fetch privilege, or for call 10 `Trap(User, E_Load_Access_Fault, U+4)` with the faulting address U+8.
2. For each call the ordered register writes, the exact bus operations and the exact number of effects. **In the deny case call 10 has one bus operation, its own fetch.** In the allow case it has the fetch and then one data read of U+8.
3. The [installed access](#the-installed-access) for every listed address at S0, S4 and S6, and both PMP registers unchanged from S6 to S11.
4. The two values read back, equal to the values written.
5. At S11 in the deny case: PC = `nextPC` = T, Machine, `mcause` = 5, `mepc` = U+4, `mtval` = U+8, `mstatus` = `0x200000000`, `minstret` ten above its initial value.
6. **Frame of the load.** From S10 to S11 in the deny case every register is preserved outside PC, `nextPC`, the privilege, `mstatus`, `mcause`, `mepc` and `mtval`. In particular x10 and every other integer register, all PMP registers and `minstret` keep their values. No RAM byte changes, because no call issues a store request.
7. Dispatch selects no interrupt at S1–S11, because `mie=0`.
8. All eleven calls composed into one execution with its whole write list, bus operations and number of effects as the bound.

### Predicted effects

Writes come from reading the generated path. The effect counts come from one drafting evaluation of the generated steps at the first base. The specification review derived the same counts from the accepted K0.7 lemmas and the source of each instruction. They are fixed here and the proof must reproduce them at every allowed base. Every retiring call writes `mip=0x80`, `minstret_increment=true`, `nextPC`=PC+4, then its own writes, then PC, `minstret` and `written_event_index=None`. In the allow case `0x1d` replaces `0x1c` in calls 4, 5 and 7.

| Call | Own writes, in order | All writes | All effects |
| ---: | --- | ---: | ---: |
| 0 | x5=U | 7 | 136 for `mip=0`, 134 for `0x80` |
| 1, 2 | x5=U/4, then x5=U/4+511 | 7 each | 134 each |
| 3 | `pmpaddr`, the whole vector with entry 0 = U/4+511 | 7 | 142 |
| 4 | x6=`0x1c` | 7 | 133 |
| 5 | `pmpcfg` eight times, the whole vector with entry 0 = `0x1c` and the rest zero | 14 | 167 |
| 6, 7 | x7=U/4+511, then x28=`0x1c` | 7 each | 137, 143 |
| 8 | as K0.7's call 0 | 13 | 156 |
| 9 | x5=U | 7 | 58 |
| 10, deny | K0.6's trap list with cause 5, `mtval`=U+8, `mepc`=U+4 | 18 | 101 |
| 10, allow | x10=`0x600dda7a` | 7 | 75 |
| **All** | | **101 deny, 90 allow** | **1441 or 1439 deny, 1415 or 1413 allow** |

## Witness

At both bases and for each incoming `mip`, [K0.7's witness words](k07-spec.md#witness), so x10 = 10 before the load. In the allow case x6 and x28 hold `0x1d` at S9 and S10.

| State | PC | Privilege | x5, x6, x7, x10, x28 | `minstret` | `mcause` | `mepc` | `mtval` |
| --- | --- | --- | --- | ---: | ---: | --- | --- |
| S9 | U | User | U/4+511, `0x1c`, U/4+511, 10, `0x1c` | 8 | `0x8000000000000007` | U | 1 |
| S10 | U+4 | User | U, `0x1c`, U/4+511, 10, `0x1c` | 9 | `0x8000000000000007` | U | 1 |
| S11, deny | T | Machine | U, `0x1c`, U/4+511, **10**, `0x1c` | 9 | 5 | U+4 | U+8 |
| S11, allow | U+8 | User | U, `0x1d`, U/4+511, **`0x600dda7a`**, `0x1d` | 10 | `0x8000000000000007` | U | 1 |

## Mandatory control

In a disposable copy change **only the permission in the assembly source**, `addi x6, x0, 0x1c` to `addi x6, x0, 0x1d`. Relink both files. One byte of each changes, at file offset 4114. The proof sources, statements, initial states and expectations stay as they are.

The changed images must satisfy the premises and pass extraction. The same theorem must then establish at every allowed base, before any rejection, that the same load at the same address **retires, reads the bus once at U+8 and sets x10 to `0x600dda7a`**, with no trap.

Then require Rocq to reject only `denied_load_required`. It asserts for both linked files and every admissible input that the eleven calls run to some state, with existence part of the conclusion, and that the data words which the bus returned to loads in that run are none. The rejection must be the mismatch of the empty list and the list holding `0x600dda7a`. The obligation then also requires PC = T and x10 unchanged. A failed premise, extraction or earlier proof, a digest change, crash or timeout supplies no control. Restore, rebuild and reproduce the original result with identical artifacts.

Separately challenge the verifier with altered observations: a changed x10, a wrong cause, a wrong `mepc` or `mtval`, a counted load, a wrong value read back, a missing call, the other case and an unrelated failure.

## No QEMU run

This row needs a proof and no run. The K0.2 [target checklist](k02-profile.md#handoff-and-protection) asks K0.9 for more: "an actual denied U load" on the target. **That check is not discharged here and stays open.** One denied load in QEMU would test one address, under a second setup program, launch check and decoder. The kernel's own windows do not exist yet, and K7.5 exercises reads, writes and fetches against the active rights of the real image. K7.5 is the proposed owner of this check, for the maintainer to confirm by merging. The proof shows what the pinned model does. Whether the target also checks protection synchronously, as the decision on fences assumes, is part of the open check.

## Pins, trust and replay

The K0.7 [pins, trust and assumption rules](k07-spec.md#pins-trust-and-replay) apply unchanged. Import the K0.5–K0.7 proof sources unmodified and recheck them in every clean build. K0.7's stepping lemmas fix `mtvec` and all protection slots, and K0.6's `Performs` fixes the reply relation. So K0.9 needs its own versions of the fetch, step and sequence lemmas. That duplication is accepted to keep the reviewed sources frozen. The address, word and instruction lemmas are reused. No handwritten ISA substitute, new axiom, admission or model change. The new reply rule is a premise about ordinary RAM and is reported as a new review input.

One verifier covers K0.9 and K0.10 with phases that run separately. Each trial has 1,800 seconds. From the first control through restoration there are 3,600. 8 GiB RSS per process, 20 GiB working storage, one build job. The trial limit also covers the rebuild after a one-instruction change. A missing measurement or exceeded limit keeps the result open. The universal recheck and the clean replay run once for the whole [checkpoint](harness.md#checkpoints). A control trial may leave out the universal recheck only if the sources it would recheck do not change.

## Outside this claim

One window of one fixed size in slot 0, one load width and one address. No store or fetch by User is attempted. The access table covers what protection answers for them. No locked slot, TOR or overlapping entries, slot change after entry, comparison of the read-back values by the linked code, or context switch (K1). No boot or caller that supplies the start state (K2). No handler runs after the trap. No confinement of arbitrary User code, no other load instruction (K0.12, K3.6), no paired confidentiality, no QEMU or hardware evidence, including the denied load on the target. All 16 K0.2 target groups and the K0.12 route decision stay open.
