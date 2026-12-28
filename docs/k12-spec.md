# K0.12 · Symbolic loads and the route decision

[Requirement](steps/00-foundation.md) · [Route decision](steps/00-foundation.md#route-decision) · [Contract v0.5.1](contract.md) · [K0.9 specification](k09-spec.md) · [Evidence](../evidence/K0.12.md)

This is the last experiment before the route decision. K0.5 to K0.10 proved single linked instructions with known operands. K0.12 asks whether the same route carries a **whole instruction class** with unknown operands, and a comparison of **two** machines.

## Claim

1. **Partition.** The pinned decoder sorts all 2^32 words as the [table below](#the-table) does, which is written from the ISA text: into the seven loads, the other enabled instructions and the illegal words. For a load it returns that load with the operands of the word. Two exceptions are part of the claim: the word of [SRET](#the-table), and one [premise](#what-to-prove) about `vtype` for the words of three disabled vector instructions.
2. **One step.** Let b be any [allowed base](k07-spec.md#allowed-bases), U = b+4096 and the **window** W = [U, U+4096), which User may read and execute. Every other address is closed to User. For **every** word of the load class at **every** aligned address of W, with every value of every integer register, one call of the generated `try_step` in User has exactly the [outcome](#outcome-of-a-load) given below. It reads no byte outside W, stores nothing and changes no protection register.
3. **Two machines.** Take two states that agree on what User may see, on the trap vector, `mstatus` and the [fixed inputs](#fixed-protection-and-inputs). They may differ in everything else, memory outside W included. The same load then has the same observable effects in both, whether it succeeds, is denied or faults part of the way through. After a load that retires the two states agree again.
4. **Decision.** All results of K0.7 to K0.12 are measured against [fixed limits](#limits), and the PR proposes to proceed or not.

Points 2 and 3 are model results for one hart with interrupts disabled, about one step. They are not confidentiality of the kernel, which has a scheduler, traps, handlers and other instructions.

## Partition

### The table

One row for each instruction that the [K0.2 profile](k02-profile.md#required-machine) enables: RV64I, Zicsr, Zifencei and the Machine-mode instructions of a hart with M and U only. Each row holds the fixed bits of the encoding, transcribed from the pinned text, Volume I 20191213 chapter 24 (pages 130–131) and Volume II 20211203 chapter 9, and not from the generated decoder. The rows look like the listing in the text, so a reader can compare them line by line.

**Loads.** Opcode `0000011`:

| Row | `funct3` | Bytes | Extension |
| --- | --- | ---: | --- |
| LB, LH, LW, LD | 000, 001, 010, 011 | 1, 2, 4, 8 | Sign |
| LBU, LHU, LWU | 100, 101, 110 | 1, 2, 4 | Zero |

**Other enabled.** 54 rows, with the constructor that the decoder has to return:

| Rows | Constructor |
| --- | --- |
| LUI, AUIPC | `UTYPE` |
| JAL. JALR | `JAL`. `JALR` |
| BEQ, BNE, BLT, BGE, BLTU, BGEU | `BTYPE` |
| SB, SH, SW, SD | `STORE` |
| ADDI, SLTI, SLTIU, XORI, ORI, ANDI. SLLI, SRLI, SRAI | `ITYPE`. `SHIFTIOP` |
| ADD, SUB, SLL, SLT, SLTU, XOR, SRL, SRA, OR, AND | `RTYPE` |
| ADDIW. SLLIW, SRLIW, SRAIW | `ADDIW`. `SHIFTIWOP` |
| ADDW, SUBW, SLLW, SRLW, SRAW | `RTYPEW` |
| FENCE. FENCE.I | `FENCE` or `FENCE_TSO`. `FENCEI` |
| ECALL. EBREAK. MRET. WFI | `ECALL`. `EBREAK`. `MRET`. `WFI` |
| CSRRW, CSRRS, CSRRC. CSRRWI, CSRRSI, CSRRCI | `CSRReg`. `CSRImm` |

**Illegal.** Every word that fits no row.

`classify w` is the sort of the first row that w fits. Prove by computation that no word fits two rows, so the order does not matter.

How the text settles the doubtful words:

* **Other enabled is never illegal and never a trap.** The sort says that the encoding exists in this profile. It says nothing about executing it. MRET and WFI in User, an ECALL and a CSR instruction with any CSR number are *other enabled*, whatever they do. Their execution belongs to K3.6 and K3.7.
* **Reserved operand bits that the text tells an implementation to ignore** stay operand bits: `fm`, `rs1` and `rd` of FENCE, and the immediate, `rs1` and `rd` of FENCE.I. HINT encodings are ordinary instructions. Volume I §2.7 encodes FENCE.TSO as one of the FENCE words, `0x8330000f`, for which the decoder has a constructor of its own.
* **Illegal is this profile's answer for all other words.** Volume I leaves the effect of a reserved encoding open. The pinned model refuses each of them, and the theorem says that it does.
* **SRET is illegal.** Volume II §3.3.2 requires it "if supervisor mode is supported" and otherwise asks for an illegal-instruction exception. The generated decoder returns SRET for this one word and refuses it later. So the theorem names this word, and a separate lemma proves that executing SRET answers `Illegal_Instruction` in User and in Machine.
* **SFENCE.VMA** is illegal, as [K0.9](k09-spec.md#no-fence) proved.
* **Words whose two low bits are not 11** fit no row. The generated decoder agrees. The generated fetch never hands it such a word: it passes the low half to the decoder for compressed instructions, which is outside this claim.

### What to prove

For every word w there is an instruction i such that

* every run of the generated `ext_decode w` returns i, writes no register and issues no bus operation;
* if `classify w` is a load of n bytes, i is **equal to** `LOAD(w[31:20], w[19:15], w[11:7], unsigned, n)`;
* if it is another enabled instruction, i has the constructor given for the row;
* if it is illegal, i is the generated `ILLEGAL w`, or w is `0x10200073` and i is SRET.

**One premise.** For the words of three disabled vector instructions, `vsha2ms.vv`, `vsha2ch.vv` and `vsha2cl.vv`, the generated decoder reads the register `vtype` before it says no, and stops with an assertion if its width field is above 3. So the claim about *those* words takes the premise that the field is at most 3. The profile has no vector unit, no enabled instruction writes `vtype`, and the model resets it to a value that satisfies this. For all other words the decoder touches no register, which is proved as an equality of programs without any premise.

**Coverage.** `uncovered` runs the generated decoder on the eight words `f·4096+3`, f = 0 to 7, which are the eight values of `funct3` under the load opcode. It lists those on which the decoder and the table disagree about being a load, its width or its sign. The partition theorem takes `uncovered = []` as a premise. The fixed obligation `coverage_required` first proves `uncovered = []` by computation and then states the partition without that premise. The detour has one purpose: when a load row is missing, this obligation is the first thing that breaks. The premise is false then, so that the earlier theorem still compiles shows nothing about the partition. The clause about loads is proved without the premise, and the one-step theorem and `matching_required` use only that clause.

## Fixed protection and inputs

| Item | Value |
| --- | --- |
| Slot 0 | NAPOT over W, configuration `0x1d`: read and execute. This is what K0.9's linked code installs in its [allow case](k09-spec.md#the-installed-access) |
| Slots 1–63 | Off |
| Privilege, `mstatus` | User. `0x200000000` or `0x200000080`, which differ in MPIE |
| PC | p, any multiple of 4 in W |
| RAM at p | w, with `classify w` a load |
| `mtvec` | t, any 64-bit word whose two low bits are clear: direct mode. t+4 below is modulo 2^64 |
| `mie`, `msip` | 0 |
| `mip` | 0 or `0x80` |
| Hart constants | K0.9's: the memory map, `misa`, `menvcfg` = `senvcfg` = 0, `medeleg` = `hedeleg` = 0, `mcountinhibit` = `minstretcfg` = 0, `mhartid` = 0, no host interface, no trigger, no landing pad, hart active |
| **Free** | All 31 integer registers, `mtime`, `mtimecmp`, `mscratch`, the old `mcause`, `mepc` and `mtval`, `minstret`, `mcycle`, every register not named above and all RAM apart from the word at p |

Never assume a fetch, a decode, an access decision, an address inside W, a result or a final state.

**External replies.** K0.6's relation, extended by one rule: a plain untagged **data load** of 1, 2, 4 or 8 bytes, at an address that is a multiple of its size and inside [`0x80000000`, `0x87e00000`), gets the addressed bytes in little-endian order. The rule does **not** depend on W, so a load that wrongly reached memory outside W would complete and contradict the claim. An unaligned request and a store have no reply, and reaching one defeats the claim. **The timer device is inside the model.** Reading `mtime` would issue no bus request and need no reply, so neither would show it. What excludes such a read is the outcome: a trap with x[rd] unchanged, the exact number of effects, and equal results in two states with different `mtime`. Prove that K0.9's executions carry over, and prove existence, uniqueness and the bound for this relation itself.

## Outcome of a load

For a load of n bytes let a = (x[rs1] + sext(w[31:20])) mod 2^64, with x0 = 0. Let g be the largest power of two that divides both n and a, so g = n for an aligned address.

**The pinned model does not fault on a misaligned load.** It splits the load into n/g aligned pieces of g bytes, then checks and reads them one after another, lowest address first. Volume II §3.7.1 allows this and says that part of such an access may succeed before the rest faults.

| Case | Condition | Result |
| --- | --- | --- |
| **Success** | U ≤ a and a+n ≤ U+4096 | Retires. n/g reads of g bytes in ascending order. x[rd] = the n bytes at a in little-endian order, sign- or zero-extended to 64 bits. x0 stays 0 |
| **Late fault** | U ≤ a < U+4096 < a+n | The pieces below U+4096 are read. The next one is refused. Traps with `mtval` = **U+4096** and not a (Volume II §3.1.16: the address of the portion that faulted) |
| **Early fault** | Every other a | Nothing is read. Traps with `mtval` = a |

The third row includes an address below W whose load would reach into W, addresses outside RAM, an address whose sum wraps past 2^64, the null address, the last bytes of RAM and device addresses such as `mtime` at `0x200bff8`. The device is not read.

A trap sets PC = t, Machine, `mcause` = 5, `mepc` = p, `mstatus` as in K0.9 with MPP = User, and `mtinst` = `mtval2` = 0. **The destination register keeps its value**, although a late fault has already read bytes for it.

Prove three things about the same call:

* the **observed outcome**, as listed under [Observation](#two-states), and the exact bus operations with their values, as a function of b, t, p, w, the MPIE bit, the integer registers and the bytes of W **and of nothing else**;
* the **exact list of register writes**, which depends in addition on `mtime`, `mtimecmp`, `minstret` and the old `mcause`. The first two decide `mip`, the third is counted up, and trap entry clears the interrupt bit of the fourth before it stores the new cause;
* the **exact number of effects**. An effect is one register read, register write or bus operation of the generated program.

Every call begins with the **opening sample**, which sets the timer bit of `mip` to whether `mtime` ≥ `mtimecmp`. Drafting evaluations of the generated step give these numbers for k pieces read, rs1 ≠ x0 and an opening sample that changes `mip`:

| Case | Writes | Effects |
| --- | ---: | ---: |
| Success | 7, or 6 for rd = x0 | 71+6k, one less for rd = x0 |
| Fault | 18 | 178+6k |

One effect less for rs1 = x0. Two less if the opening sample leaves `mip` as it was.

## Two states

**One theorem serves both runs.** The outcome above is a function of b, t, p, the MPIE bit, the 31 integer registers and the bytes of W. So prove the outcome once and apply it to each run. No equality of results is assumed. It follows because the outcome depends on nothing else. `matching_required` states it: for every related pair **both calls complete**, each in its only possible execution, and the two observations are equal.

| Shared | May differ |
| --- | --- |
| b, and with it W and the protection | **All RAM outside W**, on both sides of its edges |
| PC, `mstatus`, privilege, hart constants | `mscratch`, old `mcause`, `mepc`, `mtval` |
| Trap vector t | `mtime`, `mtimecmp`, incoming `mip` |
| x1 to x31 | `minstret`, `mcycle` and all other counters |
| The 4096 bytes of W | Every other register that the inputs leave free |

**Observation.** From each run take:

* the result of the active step: retirement or trap, with cause, address and saved PC;
* the ordered bus operations with address, size and value;
* PC, privilege, `mstatus` and x1 to x31 afterwards;
* after a trap also `mcause`, `mepc`, `mtval`, `mtval2` and `mtinst`.

Prove that all of these are equal, that every bus operation lies in W, and that both protection registers, `mtvec`, `mscratch` and `mie` keep their values. That p lies in W and holds a load is a premise of the step and not part of the relation. After a retiring load the two states are again related, at PC = p+4. A next step needs the premise again: p+4 can be the first address above W. The number of effects may differ by two, because the opening sample depends on the timer. It is a count of the simulator's steps and not visible to User. **Real time is not claimed.**

After a trap `mcause`, `mepc` and `mtval` are visible to Machine only. They are compared because the handler acts on them.

## Witnesses

Evaluate the generated `try_step` on closed states, at the bases `0x80000000` and `0x87dfe000` (whose window ends at the last byte of profile RAM). For each base run two states that differ in every byte outside W, in `mscratch`, `mcause`, `mepc`, `mtval`, `mtime`, `minstret` and incoming `mip`. Prove that the pair satisfies the relation and that it differs at U−1 and U+4096. The second state takes its trap vector from the definition that the [`vector` control](#mandatory-controls) changes, so the pair still satisfies the relation there and its second run shows the changed destination. No witness needs `classify`, so `width` leaves them alone.

| Rows | Cover |
| --- | --- |
| Seven loads, aligned, sign bit set | Every width and sign |
| LD at each offset 1 to 7 from an aligned address | Every split |
| LW, LH and LD at the last bytes of W | The last address that succeeds, and every late fault |
| LD and LH just below W | A load that would reach into W |
| LW with rd = x0, with rs1 = x0, with rd = rs1 | Register cases |
| Wrapping sum, null, `mtime`, U+4096 | Early faults |

`tools/k12.py` predicts every row from this specification in separate arithmetic. The verifier compares: result, PC, privilege, `mstatus`, x[rd], `mcause`, `mepc`, `mtval`, each data read with address, size and value, writes and effects. The witness is diagnostic. The theorem is the claim.

## Mandatory controls

Both change one line of a proof source in a disposable copy. No linked instruction changes, because the class is symbolic. All other modules, witnesses included, must still compile before the rejection, both as separate modules and in the universal recheck.

**`width`: a load width is missing.** Delete the LD row from the loads of the table, the only load of 8 bytes. Require Rocq to reject only `coverage_required`, because `uncovered` evaluates to `[12291]` and not to `[]`. 12291 = `0x3003` is the word with `funct3` = 3. This is an enabled instruction that would otherwise have been counted as illegal.

**`vector`: the fault destination differs in one run.** The relation gives the second state the trap vector `other_vector t`, with `other_vector t := t`. Change that definition to `t + 4`. The theorem about one run does not change and holds for each run with its own vector. Require Rocq to reject only `matching_required`, in the faulting case, at the equation of the two PCs, `t` against `t + 4`. The retiring case comes first in that proof and must pass.

"Fault destination" is the **trap vector** and not the destination register of the load. A faulting load writes no destination register, so changing that register changes nothing visible and cannot fail for the right reason.

A failure elsewhere, an earlier proof, a timeout or a crash supplies no control. Restore and reproduce the original result. Verifier tests also alter single observations: a wrong `mtval` of a late fault, a missing or an additional read, a wrong piece size, a changed x[rd], another rejection message.

## No QEMU run

A short QEMU run of a load across the edge of W could show the cause and `mtval`. It could not show what is new here, that the first part is read before the fault, because QEMU offers no view of single RAM reads and a RAM read has no side effect. It would need another image, setup program and capture for two observable numbers. Whether a target splits, faults or reports the same address is a property of that target. **It stays open.** K0.2's checklist gives the target check of reserved encodings and of split accesses to K0.12 and K3.6–7. K0.12 settles the model side only, and proposes K3.6 as the owner of the target side, because its control already asks for a partially completed access. K0.12 makes no claim about QEMU.

## Limits

Fixed in [K0.9](k09-spec.md#pins-trust-and-replay) before its experiments and unchanged.

| Quantity | Limit |
| --- | ---: |
| One trial, also the rebuild after a one-instruction change | 1,800 s |
| First control through the last restoration | 3,600 s |
| Memory of one process | 8 GiB |
| Working storage | 20 GiB |

**Phases, planned before implementation.** One verifier runs them for the whole checkpoint, and each also runs alone.

| Phase | Contents | Planned seconds |
| --- | --- | ---: |
| K0.11 proof | Its Lean file | 15 |
| K0.12 proof | **All of K0.5 to K0.10 and K0.12**, compiled from their sources, and one universal recheck of all of it | 851 + X |
| K0.11 `match` | K0.11's control. **The control window starts here** | 10 |
| K0.12 `width`, K0.12 `vector` | K0.5 to K0.9 and K0.12, with their universal recheck. K0.12 does not use K0.10, so its modules are left out | 2 · (563 + X) |
| K0.11 restore, K0.12 restore | As the proof phases | 866 + X |

851 and 563 are K0.10's measured times. X is what K0.12 adds to a trial, proofs and recheck together. The window allows 2,002 + 3X ≤ 3,600, so **X may be at most 530 seconds**. The decoder proof is the largest unknown and is measured first.

Both controls change sources that the universal recheck covers, so both repeat it. K0.10's own controls need no new run, because nothing of K0.10 changes. A control must start from the same input files as the clean trial, and the verifier checks that.

**Change cost.** K0.9 and K0.10 measured what a changed linked instruction costs: 19 lines and 69 seconds, and 18 lines and 103 seconds. K0.12 links nothing, and its table is tied to the pinned decoder, so only one word can change its sort and still be accepted. Measure that change: give SRET a row under *other enabled*, with the constructor `SRET`, and drop the exception for it. Count the edited lines and time the rebuild of everything that depends on them. Rocq has to accept the result.

**An exceeded limit blocks closure.** The verifier then fails, and its summary keeps the measured value. Verifier tests exceed the limit of a trial and that of the window.

## Decision

The PR says **proceed** only if every limit is met, the assumption reports are complete, each control fails exactly as fixed here, the restoration reproduces the proof and all three reviews are closed. It then contains the table of measured values and limits, the assumptions, the known weaknesses and the comparison with the [K0 exit criteria](steps/00-foundation.md). The merge records the decision. It covers the instruction proof route only. K4.2 still has to qualify a timed model.

Otherwise it says **do not proceed**, K0.12 stays open, and the record names the last checked statement, the first missing rule and a small reproducer.

## Pins, trust and replay

The K0.7 [pins, trust and assumption rules](k07-spec.md#pins-trust-and-replay) apply unchanged. K0.5 to K0.10 sources are imported unmodified. K0.9's reply rule, access lemma and load lemmas cover aligned four-byte accesses only, so K0.12 has its own for the other sizes. That duplication is accepted to keep reviewed sources frozen. No handwritten ISA substitute, new axiom, admission or model change.

New manual inputs to review: the 61 rows of the table with their constructors, the sort of the doubtful words, the reply rule, the pair relation, the observation and the outcome function.

## Outside this claim

Every other instruction class, so also stores, atomics and the *execution* of the other enabled words (K3.6). Loads in Machine mode. More than one step, a scheduler, a handler or a context switch between the two runs (K1, K3). Other windows, several windows, windows of other sizes and execute-only memory. Interrupts that arrive (K0.10, K4). Compressed encodings. Time, caches, speculation and any other side channel. Another hart or a device that writes memory. That a real or emulated machine splits loads as this model does. All 16 [target groups](k02-profile.md#target-qualification-checklist) stay open.
