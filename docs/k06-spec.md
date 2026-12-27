# K0.6 · Enter the machine trap handler

[Requirement](steps/00-foundation.md#fixture-and-timer-scope) · [Contract v0.5.1](contract.md) · [K0.5 specification](k05-spec.md) · [Evidence](../evidence/K0.6.md)

## Claim

Take **every** state, RAM and permitted external response satisfying the inputs below. Run four translated steps in order, `try_step 0 false` through `try_step 3 false`, each on the exact successor of the last. An execution exists. Every maximal execution terminates, performs exactly the listed effects and has these four results.

1. MRET at B retires and enters User at U.
2. ADDI at U retires in User, writes x5=42 and commits U+4.
3. **ECALL at U+4 is fetched and executed in User and raises a synchronous environment-call exception. It does not retire. The hart enters Machine at the vector T with `mcause=8`, `mepc=U+4`, `mstatus.MPP=User` and the other updates [below](#trap-entry-state).**
4. The first handler instruction, at T, is fetched in Machine and retires. It copies x5 into `mscratch`.

Steps 1 and 2 are K0.5's transition. K0.6 must obtain them from the accepted K0.5 theorem by a checked argument about the new RAM and the [wider reply relation](#inputs-independent-of-success). It must not assume that the K0.5 image or its bytes at T and U+4 carry over.

**Two instruction cases.** The linked word at U+4 selects `0x00000073` (ECALL) or `0xc0001073` (the [control](#mandatory-control)). Lean, Rocq and the disk audit each derive the case from the linked bytes and reject any third word. The machine theorem takes the case as a parameter and states its RAM premises with literal words, so every build proves both cases without a premise that the linked word is ECALL. Only the placement lemma and the two obligations below mention the linked bytes. Two fixed obligations then follow in this order: `ecall_cause_required`, and that the linked word is `0x00000073`. The claim proposed for acceptance needs both.

**RAM premises.** The machine theorem constrains only the bytes it fetches. Results 1–3 need the words at B, U and U+4, and are stated as their own theorem ending at E. Result 4 also needs the word at T. All other RAM is arbitrary, so later images can reuse the result through E. A separate lemma derives these premises from faithful placement of the whole linked image.

**Entering the handler** means both of the following. They are separate observations.

* **Trap entry (E)** is the state when call 3 returns. PC and nextPC are T, the privilege is Machine and the trap CSRs hold the saved values. No handler instruction has been fetched. All claims about saved state refer to E.
* **Handler start (H)** is the state when call 4 returns. It shows that the vector reaches executable linked code under Machine access checks, and that the saved state survives that instruction.

These are four calls by an external harness starting at phase 0 of a 100-step interval, before any `tick_clock`. The indices are harness inputs. No equivalence to the Sail loop or a timed machine is asserted. All four calls return false with the hart active. That Boolean says nothing about retirement, so prove retirement or its absence separately from the active step result and `minstret`.

## Image

B = `0x80000000`, T = B+4, U = B+4096. One static little-endian RV64 executable, entry B, exactly two RX loads, equal virtual and physical addresses, alignment 4096, no relocations or runtime fixups. Use the unchanged [K0.4 load profile v1](../evidence/K0.4.md#load-profile-v1).

| Start | File offset | File bytes | Memory bytes | Payload in address order |
| --- | ---: | ---: | ---: | --- |
| B | 4096 | 8 | 8 | `73 00 20 30` (MRET), `73 90 02 34` (CSRRW x0, mscratch, x5 at T) |
| U | 8192 | 8 | 4096 | `93 02 a0 02` (ADDI x5, x0, 42), `73 00 00 00` (ECALL at U+4), then 4088 zero-filled bytes in memory |

ECALL is `0x00000073`. It has 32 bits (low bits 11), so the following address would be U+8.

The handler instruction is `0x34029073`. Its success is distinguishable. CSR `0x340` needs Machine privilege, so it would be illegal in User. The value 42 shows that x5 survived the trap. It changes no trap-save CSR, status bit or integer register. This is one instruction of a handler. T+4 lies outside both loads, is never fetched here and has no claim attached.

Bind the **whole linked file** to the checked Lean extractor on every rebuild, as K0.5 did. Check entry, both exact records, every loaded byte, RX flags, file offsets versus fill provenance, the gap and both ends. Derive the Rocq bytes from the extracted image and compare them independently with disk. Keep the literal predictions above separate from extraction and execution, with object, ELF and lookup predictions fixed separately for each case. The K0.5 image theorem is about a different file, so this image needs its own.

Faithful placement supplies exactly these bytes in RAM, including all of [U+8,U+4096). RAM elsewhere is arbitrary, including [B+8,U). Actual loading and live observation remain with K2.5 and K2.10. The Lean, disk and Rocq cross-check is trusted.

## Inputs, independent of success

The initial register file is K0.5's `profile_regs` with `mstatus=0x200000000` and its [stated inputs](k05-spec.md#inputs-independent-of-success). In particular one active RV64I hart 0 in Machine at B, `mepc=U`, Direct `mtvec=T`, `mie=0` for all individual sources, zero delegation backing, Bare addressing, no S or H, zero counter controls and filters, no triggers, no landing pad expected. Sixteen unlocked PMP entries, with only slot 0 active as RX NAPOT [U,U+4096).

Vary independently, as in K0.5, all of x1…x31, `mcycle`, `minstret`, `mtime`, inactive HPM counters, `mscratch`, `mcause` over K0.5's 20 legal words (six are interrupts), `mtval`, `nextPC`, `minstret_increment`, all RAM outside the premised words, and incoming `mip` in {0, `0x80`}. Construct the whole state and RAM jointly, without reference to execution.

**External replies.** Register replies use stored values and single-register updates. Coherent executable ordinary RAM answers any plain untagged four-byte physical instruction request at a four-byte aligned address in `[0x80000000,0x87e00000)` with the addressed bytes in little-endian order and no fault. This is wider than K0.5's list of two addresses, so the premise no longer hints at where control goes. Every other request, choice or failure has no reply, and reaching one defeats the claim. PMP and memory-attribute checks stay in the model. No tick, NMI, reset, debug, DMA, other writer or hardware failure intervenes.

Never assume the fetch, privilege, access decision, decode, exception, cause, routing, vector or final state.

## Trap entry state

Check the generated path through sampling, dispatch, translation, access, fetch, decode, execution, delegation, trap entry, PC update and the skipped retirement. At E prove the **complete** register file equal to the state after call 2 with just these changes. All RAM is unchanged.

| Register | After call 2 | At E | Reason |
| --- | --- | --- | --- |
| PC, nextPC | U+4 | T | Direct vector. `nextPC` passes through U+8 first |
| Privilege | User | Machine | No delegation, no S |
| `mcause` | any legal word | 8 | Interrupt bit cleared, then the code written |
| `mepc` | U | **U+4** | PC of the ECALL. The transient U+8 is not saved |
| `mtval` | any word | 0 | [Volume II](k02-profile.md#specification-baseline) §3.1.16 sets zero for this cause |
| `mstatus` | `0x200000080` | `0x200000000` | MPIE takes the old MIE (0), MIE stays 0, MPP takes User (0). MPRV stays 0 |
| `mtval2`, `mtinst`, `mstatus` bits 38–39 | 0 | 0 | Sail writes them although H is absent |
| `minstret`, initially n | n+2 | n+2 | The ECALL does not retire (§3.3.1). `minstret_increment` stays true, unused |

The table and item 1 give the ECALL case. The illegal case differs only in the active result, `mcause` and `mtval`, as listed under the [control](#mandatory-control).

1. The active step result is `Trap(User, context, U+4)` with exception type `E_U_EnvCall`. Its `instr_info` has fetch privilege User, trigger reentrance false, word `0x00000073`, ECALL as both fetched and executed instruction, and is not compressed. It is not a retirement, an interrupt, a fetch failure or a trigger.
2. At the call 3 fetch prove effective privilege User, Bare translation, PMP slot 0 full match with execute permission, ordinary executable memory and one unsplit four-byte read. At call 4 prove the same for T with effective privilege Machine and no PMP match.
3. MTIP is pending at every sample from call 1 on. Show `dispatchInterrupt` selects none before call 3, before call 4 and at both E and H. In User the clear MIE bit masks nothing, so the argument there is `mie=0`.
4. Prove the ordered register writes of calls 3 and 4 equal to the [predictions](#predicted-effects), including transient and repeated writes. Exactly one bus read per call, four in total, at B, U, U+4 and T. No data access, memory write, retry or fetch at U+8 or T+4.
5. At H the complete register file is E with PC and nextPC at T+4, `mscratch=42` and `minstret` one higher. The active result is a retirement with fetch privilege Machine, trigger reentrance true and word `0x34029073`, not compressed. `mcause`, `mepc`, `mtval` and `mstatus` are unchanged.
6. State the changed-register lists for calls 3 and 4 and prove every other register preserved, including all integer registers across both.
7. Callbacks are passive unit operations. Audit the trap path statically and record erased sites. No checked callback log is claimed.

### Predicted effects

Derived by reading the generated path before any proof, with n the initial count and counts modulo 2^64. The write lists are requirements. Prove the actual total for each call as its execution bound, then compare it with the hand counts here. Explain and record any mismatch.

* **Call 3, 18 writes, both cases.** `mip=0x80`, `minstret_increment=true`, `nextPC=U+8`, `mcause`=old with bit 63 clear, `mcause`=cause, `mstatus=0x200000000` five times (MPIE, MIE, MPP, MPV, GVA), `mtval`, `mtval2=0`, `mtinst=0`, `mepc=U+4`, privilege=Machine, `nextPC=T`, PC=T, `written_event_index`=None.
* **Call 4, 7 writes.** `mip=0x80`, `minstret_increment=true`, `nextPC=T+4`, `mscratch=42`, PC=T+4, `minstret`=n+3, `written_event_index`=None.
* **All effects.** Call 3 has 87, call 4 has 137. With K0.5's first two calls the total is 439 for incoming `mip=0` and 437 for `0x80`. The two instruction cases have equal totals, so a count cannot distinguish the control.

### Saved values come from their sources

MRET leaves MPP=User, and all five status writes in call 3 carry one value. So MPP=User at E could also mean that the trap never recorded it. In the same way U+4 is also the old `mepc` plus 4, and T is a constant. The main theorem and its write list cannot exclude those sources.

Prove a separate lemma for the generated `execute_ECALL` followed by `exception_handler` on the `Trap` it returns. Vary the PC register, an independent `nextPC`, old `mcause`, `mtval` and `mepc` over all words, `mtvec` over every word with its low two bits clear, the `cur_privilege` register in {User, Machine}, and old MIE, MPIE, MPP in {User, Machine} and MPRV. Other registers are those of `profile_regs` for every free input, and other `mstatus` bits are those of `0x200000000`. State the exact final register file. The result saves the PC register, that privilege and that MIE, clears MIE, preserves MPRV, sets cause 8 or 11 to match the privilege, sets `mtval` to zero, leaves Machine as the privilege and returns `mtvec`.

This lemma adds no start state, placement or fetch claim. K0.7 can use it for a repeated call.

## Witness

For each incoming `mip`, x[i]=i, `minstret=2^64−1`, `mcycle=17`, `mtime=0`, old `mcause=0x8000000000000007` and old `mtval=1`, so that both clears are visible. Other free words and outside memory are zero.

| State | PC | Privilege | x5, x6 | `minstret` | `mcause` | `mepc` | `mtval` | `mstatus` | `mscratch` |
| --- | --- | --- | --- | ---: | ---: | --- | --- | --- | ---: |
| After call 2 | U+4 | User | 42, 6 | 1 | `0x8000000000000007` | U | 1 | `0x200000080` | 0 |
| E | T | Machine | 42, 6 | 1 | 8 | U+4 | 0 | `0x200000000` | 0 |
| H | T+4 | Machine | 42, 6 | 2 | 8 | U+4 | 0 | `0x200000000` | 42 |

Everywhere `mip=0x80`, `mcycle=17`, `mtime=0` and `mtvec=T`.

## Mandatory control

In a disposable copy change **only the ECALL in the assembly source** to `csrrw x0, 0xc00, x0`, encoded `0xc0001073`, bytes `73 10 00 c0`. Relink. The two files must differ only at the bytes of that instruction. Offsets 8197 and 8199 change. Keep the initial state, vector, proof sources, theorem statements, expected ECALL cause and observations unchanged.

This encoding is illegal by specification rather than merely reserved. Volume II §2.1 makes a write to a read-only CSR raise an illegal-instruction exception, and `0xC00` is read-only by its address. Zicntr is off here, so the CSR is also absent, and the same section gives the same exception for that. The model rejects it at `check_CSR_access`, before asking whether the CSR exists. It keeps the 32-bit width and the SYSTEM opcode.

The changed image must satisfy the premises and pass extraction. The same theorem must then establish all of the following before any rejection.

* The word at U+4 is fetched in User with the same checks and executed.
* The active result is `Illegal_Instruction`, not a trap from ECALL and not a retirement.
* Entry is to Machine at T with `mepc=U+4`, MPP=User and unchanged `minstret`.
* `mcause=2` and `mtval=0xc0001073`. Reporting the instruction bits is optional in §3.1.16. The value follows the pinned `illegal_instruction` trap-value setting. H follows with `mscratch=42`.

Then require Rocq to reject only the fixed obligation `ecall_cause_required`. It asserts that for every admissible input the first three calls on the linked image run to some E, with existence part of the conclusion, and that `mcause` read from that E is 8. The rejection must be the mismatch of 8 and 2. A failed premise, extraction or earlier proof, a digest change, crash or timeout supplies no control. Restore, rebuild and reproduce the original result with identical artifacts.

Separately challenge the verifier with altered observations. Use saved PC U+8, previous privilege Machine, vector U, a retired ECALL, a set interrupt bit, a wrong instruction word, a missing field, delivery in place of masking and an unrelated failure. Each must be rejected for its own reason, and the restored observations accepted.

## Pins, trust and replay

Use the K0.5 [pins](k05-spec.md#pins-trust-and-replay) unchanged, including the repaired `rv64d.v` (SHA-256 `f793ebe3e5caadb839562f32c7480f2a8ad2607ccfa0d651d02e94ab1fe46729`). Recheck the unmodified K0.5 proof sources in every build. They import a generated `Linked.v`. Reproduce the accepted file (SHA-256 `1f81d7b206ad17f28f9e762b7e71d94736e335c73800a6c8eab4c220bf78b0ba`). It only names constants for the K0.5 lemmas and supplies no K0.6 image evidence. No handwritten ISA substitute, new axiom, admission or unchecked answer. No model change is planned. If one is needed, stop and review it separately.

Allow only K0.4's `propext` and `Quot.sound` in Lean and the [K0.3 external inventory](../evidence/K0.3.md#complete-direct-assumption-inventory) in Rocq. Report every theorem and its assumptions. Repeat the check with all 83 externals universally quantified at their pinned types, with separate inhabitants, and require the same control there.

Run serial builds in fresh harness copies. Proof includes the witness, then mutation, then a full restoration that supplies the clean replay. Require exits 0, 1 and 0. Compare inputs, modes, deterministic bytes, observations and assumption reports. Limits: 1,800 seconds per trial, 3,600 from mutation through restoration, 8 GiB RSS per process, 20 GiB working storage, four jobs. A missing measurement or exceeded limit keeps the result open.

## Outside this claim

One layout and synthetic public values. No advance of `mepc`, call result, MRET back to User or second call (K0.7). No second base or relocation. No enabled interrupt (K0.10, K3). No PMP installation or boot (K1, K2). No QEMU or hardware run (K0.8), general confinement, timing or paired confidentiality. All 16 K0.2 target groups and the K0.12 route decision stay open.
