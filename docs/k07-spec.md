# K0.7 · Return from the call

[Requirement](steps/00-foundation.md#fixture-and-timer-scope) · [Contract v0.5.1](contract.md) · [K0.6 specification](k06-spec.md) · [Evidence](../evidence/K0.7.md)

## Claim

Let b be **any** [allowed base](#allowed-bases), T = b+4 and U = b+4096. Take every state, RAM and permitted external response satisfying the [inputs](#inputs-independent-of-success). Run nine translated steps in order, `try_step 0 false` through `try_step 8 false`, each on the exact successor of the last. An execution exists. Every maximal execution terminates, performs exactly the listed effects and has these results.

| Call | PC | Privilege | Instruction | Result |
| ---: | --- | --- | --- | --- |
| 0 | b | Machine | MRET | Retires, enters User at U |
| 1 | U | User | `addi x5, x0, 42` | Retires, x5 = 42 |
| 2 | U+4 | User | ECALL | Traps to Machine at T with cause 8 and `mepc=U+4`. Does not retire |
| 3 | T | Machine | `csrrs x10, mepc, x0` | Retires, x10 = U+4 |
| 4 | T+4 | Machine | `addi x10, x10, 4` | Retires, x10 = U+8 |
| 5 | T+8 | Machine | `csrrw x0, mepc, x10` | Retires, **`mepc` = U+8** |
| 6 | T+12 | Machine | `addi x10, x0, 291` | Retires, **x10 = 291**, the constant result |
| 7 | T+16 | Machine | MRET | Retires, **enters User at U+8** |
| 8 | U+8 | User | `auipc x11, 0` | **Retires in User, x11 = U+8** |

Calls 0–2 are K0.6's transition at a general base. Calls 3–7 are the whole handler. Call 8 is the first resumed instruction and also the address-dependent one.

**Two handler cases.** The linked word at T+4 selects the case. `0x00450513` is the **advance** case above. `0x00050513` (`addi x10, x10, 0`) is the **repeat** case for the [control](#mandatory-control). Lean, Rocq and the disk audit each derive the case from the linked bytes and reject any third word. The machine theorem takes the case as a parameter and states its RAM premises with literal words, so every build proves both. Two fixed obligations about both linked files follow in this order: `resumed_pc_required`, then that the linked word in both files is `0x00450513`. The claim proposed for acceptance needs both.

These are nine calls by an external harness starting at phase 0 of a 100-step interval, before any `tick_clock`. No equivalence to the Sail loop or a timed machine is asserted. All nine calls return false with the hart active. That Boolean says nothing about retirement, so prove retirement or its absence separately from the active step result and `minstret`.

### Allowed bases

b is allowed if b mod 4096 = 0, `0x80000000` ≤ b and b+8192 ≤ `0x87e00000`. That is every base for which the two pages fit in profile RAM below the device tree and the User page is a legal 4 KiB NAPOT region, 32,255 bases in total. b is a bound variable of the theorem. No proof step may enumerate bases or fix one.

### Two linked bases

The **first base** is `0x80000000`, the lowest allowed base and the only one of K0.5 and K0.6. The **second base** is `0x87dfe000`, the highest. Each has its own linked file. Each file must satisfy the RAM premises through its own checked extraction, and the whole round trip follows at each by applying the general theorem. For the other bases the premise is the words in RAM. No linked file is claimed for them.

### The advance comes from the saved PC

The image has one call site at a fixed distance from T. A handler that computed U+8 from its own PC would give the same values, and only the literal word at T would exclude it. Prove a separate theorem for calls 3–7 from **every** state in which the five handler words are in RAM at T, the hart is at T in Machine, `mstatus=0x200000000` as the trap leaves it, every other field that the inputs fix has its fixed value, and `mepc` holds any word w with its two low bits clear. The handler must return to User with PC = `mepc` = w+4 modulo 2^64 and x10 = 291, or to w in the repeat case. The round trip uses it at w = U+4. It makes no claim about a fetch at w+4.

### What the resumed instruction shows

AUIPC writes its own PC plus a constant. Its encoding is the same at every base and its result is not, so x11 = U+8 shows both that the hart resumed at the advanced PC and that the instruction's effect tracks the base. For this instruction prove, at every allowed base, the complete fetch path and the effect as [separate observations](#required-observations).

## Image

One assembly source and two linker scripts that differ only in their base. Static little-endian RV64 executables, entry b, exactly two RX loads, equal virtual and physical addresses, alignment 4096, no relocations or runtime fixups. Use the unchanged [K0.4 load profile v1](../evidence/K0.4.md#load-profile-v1).

| Start | File offset | File bytes | Memory bytes | Words in address order |
| --- | ---: | ---: | ---: | --- |
| b | 4096 | 24 | 24 | `30200073` `34102573` `00450513` `34151073` `12300513` `30200073` |
| U | 8192 | 12 | 4096 | `02a00293` `00000073` `00000597`, then 4084 zero-filled bytes in memory |

Bind **both whole linked files** to the checked Lean extractor on every rebuild, as K0.6 did for one. Check entry, both exact records, every loaded byte, RX flags, file offsets versus fill provenance, the gap and both ends. Prove that the two files load the same 36 bytes at the same offsets. Derive the Rocq bytes from the extracted images and compare them independently with disk. Fix the payload, header and lookup predictions separately from extraction and execution.

Faithful placement supplies exactly these bytes in RAM, including all of [U+12,U+4096). RAM elsewhere is arbitrary, including [b+24,U). U+12 holds zero, is never fetched here and has no claim attached. Actual loading and live observation remain with K2.5 and K2.10. The Lean, disk and Rocq cross-check is trusted.

## Inputs, independent of success

The initial register file is K0.5's `profile_regs` with `mstatus=0x200000000` and four address fields moved to the base: PC = b, `mtvec` = b+4 (Direct), `mepc` = U and `pmpaddr0` = U/4+511. Slot 0 stays RX NAPOT, now over [U,U+4096), and slots 1–15 stay off. At the first base this must be **equal** to K0.6's start state, not merely similar. At every allowed base show that these are legal values: generated `legalize_tvec`, `legalize_xepc` and `pmpWriteAddr` return the moved `mtvec`, `mepc` and `pmpaddr0` unchanged. Every other input is [K0.6's](k06-spec.md#inputs-independent-of-success), with the same free words, both incoming `mip` values {0, `0x80`} and any old `mcause`.

**RAM premises.** The nine words above at their nine addresses. The state and RAM are constructed jointly without reference to execution.

**External replies.** K0.6's relation, unchanged: any plain untagged four-byte physical instruction request at a four-byte aligned address in `[0x80000000,0x87e00000)` gets the addressed bytes in little-endian order. Register replies use stored values. Every other request, choice or failure has no reply, and reaching one defeats the claim. PMP and memory-attribute checks stay in the model. No tick, NMI, reset, debug, DMA, other writer or hardware failure intervenes.

Never assume a fetch, privilege, access decision, decode, exception, saved value, return target or final state. The address and PMP facts needed at a general base are lemmas from the definition of an allowed base. None may be a premise.

## Required observations

State the predicted states explicitly, before and independently of execution. S0 is the start and Si the state after i calls. S2 is the state before the ECALL, S3 is trap entry (K0.6's E), S8 is the **return** (R) and S9 follows the resumed instruction.

1. For each call prove the active step result separately from the call: a retirement with the exact word, decoded instruction and fetch privilege, or for call 2 `Trap(User, E_U_EnvCall, U+4)`.
2. For each call prove the ordered register writes, exactly one bus read at the listed PC with the listed word, no other bus operation, and the exact number of effects. Compare with the [predictions](#predicted-effects).
3. At call 8 prove, for every allowed base, effective privilege User, Bare translation, PMP slot 0 full match with execute permission, ordinary executable memory and one unsplit four-byte read.
4. At R prove PC = `nextPC` = U+8, User, x10 = 291, `mepc` = U+8, `mcause` = 8, `mtval` = 0, `mstatus` = `0x200000080` and `minstret` seven above its initial value.
5. **Frame of the call.** From S2 to R prove every register preserved outside PC, `nextPC`, x10, `mepc`, `mcause`, `mtval` and `minstret`. In particular `mstatus`, the privilege, x5 and all other integer registers have their values from before the ECALL, and no RAM byte changes. From R to S9 only PC, `nextPC`, x11 and `minstret` change.
6. MTIP is pending at every sample from call 1 on. Show `dispatchInterrupt` selects none at each of S1–S9. In User the clear MIE bit masks nothing, so the argument there is `mie=0`.
7. Compose all nine calls into one execution with the whole ordered write list, the nine bus reads and the total number of effects as the bound.
8. At the first base derive K0.6's `through_entry` conclusion for this image from its own premises, and prove that its state E is S3. The general proof must agree with the accepted one, not replace it silently.

Callbacks remain passive unit operations with no claim.

### Predicted effects

Derived by reading the generated path before the proof. n is the initial `minstret` and counts are modulo 2^64. Every retiring call writes `mip=0x80`, `minstret_increment=true`, `nextPC`=PC+4, then the instruction's own writes, then PC, `minstret` and `written_event_index=None`. The write lists are requirements. Prove the actual total for each call as its bound, then compare. Explain and record any mismatch.

| Call | Own writes, in order | All writes | All effects |
| ---: | --- | ---: | ---: |
| 0 | `mstatus` `0x200000000`, `0x200000080`, privilege User, `mstatus` `0x200000080` three times, `nextPC`=U | 13 | 158 for `mip=0`, 156 for `0x80` |
| 1 | x5=42 | 7 | 57 |
| 2 | K0.6's trap list with the addresses moved | 18 | 87 |
| 3 | x10=U+4 | 7 | 136 |
| 4 | x10=U+8, or U+4 in the repeat case | 7 | 134 |
| 5 | `mepc`=U+8, or U+4 in the repeat case | 7 | 136 |
| 6 | x10=291 | 7 | 133 |
| 7 | as call 0, with `nextPC`=U+8, or U+4 in the repeat case | 13 | 156 |
| 8 | x11=U+8 | 7 | 58 |
| **All** | | **86** | **1055 for `mip=0`, 1053 for `0x80`** |

In the repeat case call 8 is the ECALL again with 18 writes and 87 effects, so the totals are 97 writes and 1084 or 1082 effects.

## Witness

At both bases and for each incoming `mip`, K0.6's witness words: x[i]=i, `minstret=2^64−1`, `mcycle=17`, `mtime=0`, old `mcause=0x8000000000000007`, old `mtval=1`. Other free words and outside memory are zero.

| State | PC | Privilege | x5, x10, x11 | `minstret` | `mcause` | `mepc` | `mtval` | `mstatus` |
| --- | --- | --- | --- | ---: | ---: | --- | --- | --- |
| S2 | U+4 | User | 42, 10, 11 | 1 | `0x8000000000000007` | U | 1 | `0x200000080` |
| S3 = E | T | Machine | 42, 10, 11 | 1 | 8 | U+4 | 0 | `0x200000000` |
| S6 | T+12 | Machine | 42, U+8, 11 | 4 | 8 | U+8 | 0 | `0x200000000` |
| S8 = R | U+8 | User | 42, 291, 11 | 6 | 8 | U+8 | 0 | `0x200000080` |
| S9 | U+12 | User | 42, 291, U+8 | 7 | 8 | U+8 | 0 | `0x200000080` |

## Mandatory control

In a disposable copy change **only the advance in the assembly source**, `addi x10, x10, 4` to `addi x10, x10, 0`. Relink both files. Each may differ from its original only in the bytes of that instruction. One byte changes, at file offset 4106. Keep the initial states, proof sources, theorem statements, expected resumed PC and observations unchanged. The handler still runs, sets the result and returns.

The changed images must satisfy the premises and pass extraction. The same theorem must then establish all of the following, at every allowed base, before any rejection.

* The handler saves `mepc`=U+4 and returns to User at **U+4** with x10 = 291.
* Call 8 fetches and executes **the same ECALL again** in User. It traps to Machine at T with cause 8 and `mepc`=U+4, and does not retire. This is the repeated call.

Then require Rocq to reject only the fixed obligation `resumed_pc_required`. It asserts that for both linked files and every admissible input the first eight calls run to some state, with existence part of the conclusion, and that the PC read from that state, less b, is 4104. The rejection must be the mismatch of 4104 and 4100. A failed premise, extraction or earlier proof, a digest change, crash or timeout supplies no control. Restore, rebuild and reproduce the original result with identical artifacts.

Separately challenge the verifier with altered observations: a wrong resumed PC, a return in Machine, a wrong result in x10, a stale `mepc`, a changed x5, a counted ECALL, a wrong x11, a missing call, the other case and an unrelated failure. Each must be rejected for its own reason, and the restored observations accepted.

## What reaches the start state in K0.8

The start state still has no caller in this project. K1 and K2 own that. K0.8 needs it in QEMU, and the choice affects the image, so it is fixed here.

* **A separate setup program.** A small Machine-mode fixture, linked outside both images at `0x80100000`, writes `mtvec`, `mepc`, `mstatus`, `mie` and the PMP registers for the given base, puts recognisable values in the free registers and jumps to b. QEMU starts there through its loader device. The image needs no added code and stays byte for byte the file proved here.
* **Why not the alternatives.** Writing the registers through a debugger would make the observer change guest state, which the [release evidence rules](proofs.md#release-evidence-chain) forbid. Putting setup code in the image would add unproved instructions to it and move the first base.
* **What it shows.** That on the pinned QEMU guest instructions can reach the observed part of this state, and that from there QEMU agrees with the theorem in the compared fields, for the values tried. The observer reads every start-state register that QEMU exposes to it before the first image instruction. K0.8 fixes the compared fields. `mcycle` and `mtime` are excluded because QEMU advances them and the model harness does not. Only incoming `mip=0x80` occurs, and QEMU checks fetch protection per page, not per instruction.
* **What it does not show.** The setup program is unproved test scaffolding. It is not a boot path, an installation proof or a caller supplied to the theorem. It starts through the loader, so the reset ROM and the K0.2 handoff are not exercised. Zero delegation, Bare translation and the absence of triggers are not readable through QEMU's debug stub and need separate support in K0.8. Model bookkeeping (`nextPC`, `minstret_increment`, `written_event_index`) has no QEMU counterpart.
* **Launch setting.** An exploratory run found that the pinned QEMU crashes with the exact [K0.2 launch settings](k02-profile.md#reproduce-the-reset-observations) at its first privilege change. The candidate change is the CPU property `num-triggers=0`, which removes triggers that the profile already excludes. It departs from the K0.2 launch, so K0.8 must justify it, repeat the K0.2 reset comparison with it and disclose it to the maintainer. It cannot affect the image or any proof here.

## Pins, trust and replay

Use the K0.6 [pins](k06-spec.md#pins-trust-and-replay) unchanged, including the repaired `rv64d.v`. Recheck the unmodified K0.5 and K0.6 proof sources in every build. They import generated byte files. Reproduce the accepted ones (`Linked.v`, SHA-256 `1f81d7b206ad17f28f9e762b7e71d94736e335c73800a6c8eab4c220bf78b0ba`, and `Bytes.v`, `3e50191844ede0ef17cc5b1db6478ba7a3db0f9603909c06ba893b564d17e8c1`). They supply no K0.7 image evidence. Import `Replies.v` unchanged. No handwritten ISA substitute, new axiom, admission or unchecked answer. No model change is planned. If one is needed, stop and review it separately.

Allow only `propext` and `Quot.sound` in Lean and the [K0.3 external inventory](../evidence/K0.3.md#complete-direct-assumption-inventory) in Rocq. Report every theorem and its assumptions. Repeat the check with all 83 externals universally quantified at their pinned types, with separate inhabitants, and require the same control there.

**Relocation effort.** Record what a second base costs in changed lines of source, proof script and prediction, and in proof time, against the first. Record the size and time of the general-base lemmas and of the frame proof, the per-instruction cost and the cost of a one-instruction change including its rebuild.

Run serial builds in fresh harness copies: proof with the witness, mutation, then a full restoration that supplies the clean replay. Require exits 0, 1 and 0. Compare inputs, modes, deterministic bytes, observations and assumption reports. Limits, fixed before any trial: 1,800 seconds per trial, 3,600 from mutation through restoration, 8 GiB RSS per process, 20 GiB working storage, four jobs. The trial limit also covers the rebuild after a one-instruction change. A missing measurement or exceeded limit keeps the result open. The universal recheck and the clean replay run once for the whole [checkpoint](harness.md#checkpoints), in one verifier shared with K0.8.

## Outside this claim

The handler answers every trap as this call. It reads no cause, checks no argument and saves no context. No service, identity, authority or call contract follows. No second call after the resumed instruction, no loop invariant for the repeat case beyond the one repeated call. No base outside the allowed set, no change of segment distance or size. No enabled interrupt (K0.10, K3), PMP installation or boot (K1, K2), PMP denial (K0.9), general confinement, timing or paired confidentiality. No QEMU or hardware observation (K0.8). All 16 K0.2 target groups and the K0.12 route decision stay open.
