# K0.10 · One timer interrupt at every boundary of the round trip

[Requirement](steps/00-foundation.md#fixture-and-timer-scope) · [Contract v0.5.1](contract.md) · [K0.9 specification](k09-spec.md) · [Evidence](../evidence/K0.10.md)

## Claim

Let b be **any** [allowed base](k07-spec.md#allowed-bases), U = b+4096 the User page and V = b+4 the trap vector. The machine timer interrupt is enabled and the deadline is d, one tick away. Take every state, RAM and permitted external response satisfying the [inputs](#inputs-independent-of-success). Choose **any arrival k from 0 to 14**: the one tick that reaches the deadline falls directly before call k. Run 22 calls of `try_step` with that tick, each on the exact successor of the last. An execution exists. Every maximal execution terminates, performs exactly the listed effects and has these results:

* User makes **one** call and gets **one** answer: x10 = 291 and execution goes on at U+8.
* The timer interrupt is taken **once**, at the first moment at which User would run at or after the arrival. Machine code is never interrupted.
* That entry finds the deadline d still in place, so it is the one [logical expiry](#one-logical-expiry). The handler then moves the deadline to D = `0x2004000`, once.
* The interrupted code cannot tell. Its PC and all 31 integer registers come back unchanged.
* The deadline is moved before the next tick, under the declared [step-to-tick rule](#step-to-tick-rule).

One theorem covers all arrivals. Without the interrupt the round trip is these 14 calls.

| Call | PC | Privilege | Instruction | Result |
| ---: | --- | --- | --- | --- |
| 0 | b | Machine | MRET | Enters User at U |
| 1 | U | User | `addi x5, x0, 42` | x5 = 42 |
| 2 | U+4 | User | ECALL | Traps to V with cause 8 and `mepc=U+4` |
| 3 | V | Machine | `csrrw x5, mscratch, x5` | Saves x5 |
| 4 | b+8 | Machine | `csrrs x5, mcause, x0` | Reads the cause |
| 5 | b+12 | Machine | `blt x5, x0, b+36` | **Tells an interrupt (bit 63) from an exception.** Not taken |
| 6 | b+16 | Machine | `csrrs x5, mepc, x0` | x5 = U+4 |
| 7 | b+20 | Machine | `addi x5, x5, 4` | x5 = U+8 |
| 8 | b+24 | Machine | `csrrw x0, mepc, x5` | **Saved PC advanced** |
| 9 | b+28 | Machine | `addi x10, x0, 291` | The answer |
| 10 | b+32 | Machine | `jal x0, b+44` | Skips the acknowledgement |
| 11 | b+44 | Machine | `csrrs x5, mscratch, x0` | Restores x5 = 42 |
| 12 | b+48 | Machine | MRET | Returns to User at U+8 |
| 13 | U+8 | User | `auipc x11, 0` | x11 = U+8 |
| 14 | U+12 | User | `jal x0, U+12` | Not executed in the 22 calls of the normal case |

The interrupt adds eight calls. Call j enters the handler and the seven after it run there.

| Call | PC | Instruction | Result |
| ---: | --- | --- | --- |
| j | any User PC r | None. The interrupt is taken instead | V, Machine, `mcause` = `0x8000000000000007`, `mepc` = r, `mtval` = 0. Nothing retires |
| j+1, j+2 | V, b+8 | As calls 3 and 4 | |
| j+3 | b+12 | `blt x5, x0, b+36` | **Taken** |
| j+4 | b+36 | `lui x5, 0x2004` | x5 = `0x2004000`, both the address of `mtimecmp` and the new deadline |
| j+5 | b+40 | `sd x5, 0(x5)` | **Acknowledges.** `mtimecmp` = `0x2004000` |
| j+6, j+7 | b+44, b+48 | As calls 11 and 12 | Back to User at r |

In the normal case j follows from k alone: j = 1 for k = 0, j = 13 for k = 3 to 12, and j = k otherwise. So k = 0 to 2 and 13, 14 arrive before a User instruction or before the first return, k = 3 to 12 arrive in masked Machine code, and k = 14 arrives during the last instruction: only the sample that opens a call reads `mtime`, so a tick inside call i is seen exactly like one directly before call i+1. In every case 22 calls end at PC = U+12 in User mode.

**Three programs.** The linked words select the case. The **normal** case is above. The [controls](#mandatory-controls) change one instruction each: the **drop** case has `addi x0, x0, 0` at b+24 instead of the write to `mepc`, and the **early** case has `jal x0, b+36` at b+32, which sends the ECALL path through the acknowledgement. Lean, Rocq and the disk audit derive the case from the linked bytes and reject anything else. The machine theorem takes the case as a parameter. The claim proposed for acceptance needs the fixed obligations about both linked files and the fact that both hold the normal words.

**What the two other cases do.** Both run the same 22 calls with the same tick.

| Case | Arrival k | Timer entries | ECALL traps | At S22 |
| --- | --- | ---: | ---: | --- |
| Drop | 0 to 13 | 1 | 2 | `mtimecmp` = D |
| Drop | 14 | 0 | 2 | The hart is in Machine mode, `mip` = `0x80` and `mtimecmp` = d. The interrupt is **late**, not lost |
| Early | 0 to 2 | 1 | 1 | `mtimecmp` = D. The store runs twice |
| Early | 3 to 14 | 0 | 1 | User at U+12, `mip` = 0 and `mtimecmp` = D. The deadline is gone, so the interrupt is **lost** |

As before, an external harness makes the calls. All 22 return false with the hart active, which says nothing about retirement.

## Step-to-tick rule

**The deadline is measured in ticks and the program in steps, so the bound needs a rule that joins them.** Declare the one in the body of the pinned model's generated `loop`: after every `plat_insns_per_tick` = 100 calls of `try_step` it runs the generated `tick_clock` once. A tick adds one to `mtime` and to `mcycle` between two calls and never during one.

State this as a small handwritten program over the generated `try_step` and `tick_clock`: `paced c i n` makes n calls from step index i when c calls have been made since the last tick. Before a call with c = 100 it runs `tick_clock` and starts counting again. Arrival k is the start c = 100−k, so the theorem ranges over 15 phases of one fixed clock and not over a choice made for each run. The 22 calls hold exactly one tick. It replaces the premise of K0.6 to K0.9 that no tick intervenes.

The bound counts from the tick through the store, both included in the calls counted.

| Arrival k | Calls up to and including the acknowledgement | Calls up to and including the return to User |
| --- | ---: | ---: |
| 0 | 7 | 9 |
| 1, 2, 13, 14 | 6 | 8 |
| 3 to 12 | 19−k, so 16 down to 7 | 21−k, so 18 down to 9 |

Hence at most **16** calls to the acknowledgement and **18** to the return. Both are below 100, so **no further tick comes first**: `mtime` = d when the store runs and when User resumes. Under this rule the acknowledgement is late by less than one tick.

**The bound holds for the delays of the model.** MTIP rises in the first call after the tick and falls in the first call after the store. If it rose m calls later, the acknowledgement would still come within 16+m calls of the tick. This is an argument and not part of the theorem.

Limits of the rule. It belongs to the simulator and says nothing about real time. A target can take longer for a step than for a tick, and any number of ticks may then pass. K4.2 has to validate the rule before anything relies on it. The 16 calls do not depend on it. `loop` itself is not run. Rocq's version fails after 101 calls, one after its first tick, so no run of it reaches the acknowledgement. It also tests for the end of a simulation, passes `true` for `exit_wait`, which only a waiting hart uses, and keeps `step_no` at 0, which these steps never use.

## Pending, delivery and expiry

Keep three things apart.

| | Where | Rule in ISA 1.12 | Expected |
| --- | --- | --- | --- |
| **Pending** | `mip.MTIP` | §3.2.1. Follows `mtime ≥ mtimecmp`, unsigned. A change is seen "eventually, but not necessarily immediately" | The model samples it when each call opens, so the bit lags by up to one call. In the normal case it is 1 after calls k to j+5 and 0 after every other call. **Two lags**: directly after the tick it still has its old value though the deadline has come, and directly after the store it still reads 1 though the deadline has moved. Before the first call it is whatever came in |
| **Delivery** | The trap | §3.1.9. In Machine mode only with `mstatus.MIE`, in User mode always, if pending and enabled in `mie` and not delegated. Evaluated again directly after an xRET | **None in Machine mode**, because MIE = 0. **At the first User boundary otherwise**, including directly after both MRETs, before any User instruction |
| **Expiry** | `mtimecmp` | None. Defined here | Below |

The hart has no supervisor mode, so `mideleg` does not exist and nothing can be delegated. Priority does not arise with one source enabled.

### One logical expiry

**The deadline d expires when a timer entry is taken while `mtimecmp` is still d.** The ISA allows an interrupt to be taken again after the store while MTIP is still set (§3.2.1, "spurious timer interrupt"). Such an entry finds D and must not count twice. Moving the deadline is not an expiry either: in the early case with k = 3 to 14 the deadline moves with no entry at all.

* In the 22 calls the one timer entry, call j, finds d. So there is one expiry.
* Separately, `mtimecmp` is d up to and including boundary j+5 and D from then on. One call changes it.
* The pinned model clears MTIP at the next sample, two calls before User can run. **It cannot produce a repeated entry**, so no run shows one. Prove instead what one would do, from any **quiet User state**: User mode at U, U+4, U+8 or U+12, `mstatus` = `0x200000080`, either `mip` value, `mtimecmp` = D, `mtime` < D, the other fixed fields as below, and `mscratch`, `mepc`, `mcause`, `mtval`, `minstret` and all integer registers arbitrary. Apply exactly the register writes of the generated entry and run the seven handler calls. The result is a quiet User state with the same PC and the same 31 integer registers. So any number of repeated entries leaves the program where it was. Each one adds 7 to `minstret` and overwrites `mscratch`, `mepc`, `mcause` and `mtval`, which the program never reads outside the handler. From every quiet User state the rest of the program then runs as in the first table: 13, 12, 1 or 0 further calls without a tick lead to U+12, and make the ECALL once if it is still ahead. At the end x5 = 42 from U only, x10 = 291 from U and U+4, x11 = U+8 from all but U+12, and each keeps its old value otherwise. This says what the handler does with such an entry, not that a target makes one, how many or for how long.
* It relies on D being a constant. A handler that added an interval to the old deadline would move it twice. That problem is K4.3's.
* A late **assertion** is a later arrival as far as the program can see, because it never reads `mtime` or `mip`. No separate claim is made for it.

[K0.2's](k02-profile.md) item on delivery despite delayed MTIP changes stays **open for a target**. This step covers the two delays of the model and the effect of a repeated entry. K4.2 has to bound the delays of a target and K7 has to observe them.

D is a fixed later deadline and not a schedule. One register serves as address and value, because the handler has only one saved register. The kernel's own rearming is K4.3's.

## Image

One assembly source and two linker scripts that differ only in their base, `0x80000000` and `0x87dfe000`. The format, load profile and binding are [K0.7's](k07-spec.md#image).

| Start | File offset | File bytes | Memory bytes | Words in address order |
| --- | ---: | ---: | ---: | --- |
| b | 4096 | 52 | 52 | `30200073` `340292f3` `342022f3` `0002cc63` `341022f3` `00428293` `34129073` `12300513` `00c0006f` `020042b7` `0052b023` `340022f3` `30200073` |
| U | 8192 | 16 | 4096 | `02a00293` `00000073` `00000597` `0000006f`, then 4080 zero-filled bytes in memory |

RAM outside the bytes of the image is arbitrary.

## Inputs, independent of success

The initial register file is [K0.7's](k07-spec.md#inputs-independent-of-success) at the same base, with `mtvec` = V as there, and these differences:

| Register | Value | Why |
| --- | --- | --- |
| PMP slot 0 | Address U/4+511, configuration `0x1c` | As [K0.9's linked code](k09-spec.md#the-installed-access) leaves it: User may only execute. Slots 1–15 off |
| `mie` | `0x80` | Only the machine timer enabled |
| `mtimecmp` | d, for any 1 ≤ d < `0x2004000` | The armed deadline, below the later one |
| `mtime` | d−1 | One tick before it |

Set before the linked code runs: these values, PC, `mtvec`, `mepc` = U and `mstatus=0x200000000` (MIE = 0). **The linked code does not enable the timer or arm the deadline.** K4.7 arms at boot and K4.3 rearms. No row names the write to `mie`. K4.7 is proposed as its owner, and the maintainer confirms that by merging. Show that the generated CSR writes accept `mie`, `mtvec` and `mepc` as they are.

Free: every integer register, `mscratch`, the old `mcause` and `mtval`, both incoming `mip` values {0, `0x80`}, d in its range and every other word that K0.7 leaves free. An incoming `0x80` is a stale pending bit: the deadline has not come, and the first sample clears it.

**RAM premises.** The seventeen words above at their addresses with the case's words at b+24 and b+32. For bases other than the two linked ones the premise is the words in RAM.

**External replies.** [K0.9's relation](k09-spec.md#inputs-independent-of-success) unchanged. No call makes a data request on the bus. The store goes to the timer registers inside the model, after the generated address, protection and device checks, and those checks must be part of the proof. A store request to the bus has no reply and would defeat the claim.

Never assume a pending bit after the start, an interrupt decision, privilege, access decision, decode, saved value or final state.

## Required observations

For every arrival k and both incoming `mip`. Si is the state after i calls.

1. For each call the active step result separately from the call: a retirement with the exact word, instruction and fetch privilege, the ECALL trap, or `Step_Pending_Interrupt(I_M_Timer, Machine)`.
2. For each call the ordered register writes, the exact bus operations (one fetch, and none for the interrupt entry) and the exact number of effects.
3. At **every** boundary the full machine state named in the inputs: PC, privilege, `mstatus`, `mip`, `mie`, `mtimecmp`, `mtime`, `mscratch`, `mepc`, `mcause`, `mtval`, `mtvec`, the protection, `minstret`, `mcycle`, x5, x10 and x11. Sk is the state before the tick.
4. The sequence of trap causes and the calls at which they occur: the timer at call j and the ECALL at call 2, or at call 10 when the timer comes first.
5. The deadline that each timer entry finds, so that expiries can be counted, and the deadline at every boundary, so that exactly one call changes it.
6. **The interruption is invisible.** S(j+8) equals Sj in PC, privilege, `mstatus`, all 31 integer registers, the protection and `mie`. No RAM byte changes, because no call issues a store request.
7. At S22: PC = U+12, User, x5 = 42, x10 = 291, x11 = U+8, every other integer register as at the start, `mtimecmp` = D, `mtime` = d and `minstret` 20 above its start, because two of the 22 calls are trap entries.
8. The bound above, with `mtime` = d at the store and at the return.
9. All 22 calls and the tick composed into one execution with its whole write list, bus operations and number of effects as the bound.
10. From every [quiet User state](#one-logical-expiry), a repeated entry with its handler, and the rest of the run.

### Predicted effects

These come from drafting evaluations of the generated steps at the first base for all 15 arrivals and both incoming `mip`. They are fixed here and the proof must reproduce them at every allowed base. A call costs two more when its sample changes `mip`.

| Call | Writes | Effects |
| --- | ---: | ---: |
| 0, 12 (MRET) | 13 | 160 |
| 1 | 7 | 60 |
| 2 (ECALL) | 18 | 90 |
| 3 | 8 | 143 |
| 4, 6, 8, 11 | 7 | 140 |
| 5, not taken / taken | 6 / 7 | 137 / 139 |
| 7 | 7 | 138 |
| 9 and `lui` | 7 | 137 |
| 10 | 7 | 139 |
| 13 | 7 | 61 |
| Interrupt entry | 17 | 55 |
| `sd` to `mtimecmp` | 7 | 311 |
| Tick | 2 | 7 |
| **22 calls and the tick, normal case** | **196** | **3021** for `mip` = 0. For `0x80`, **3019** if k = 0 and **3023** otherwise |

Totals of the two other cases for `mip` = 0. For `0x80` they differ as above.

| Case | Arrival k | Writes | Effects |
| --- | --- | ---: | ---: |
| Drop | 0 to 13 | 206 | 3046 |
| Drop | 14 | 188 | 2929 |
| Early | 0 to 2 | 190 | 3248 |
| Early | 3 to 12 | 179 | 2616 |
| Early | 13, 14 | 179 | 2612 |

The entry writes `mcause` twice (the old low bits with bit 63 set, then the timer cause), `mstatus` five times, `mtval`, `mtval2` and `mtinst` as zero, `mepc`, the privilege, then `nextPC` and PC as V. The store writes only `mtimecmp` besides the bookkeeping of a retirement.

## Witness

At both bases, with [K0.7's witness words](k07-spec.md#witness) and d = 5. At the first base with `mip` = 0 and at the second with `0x80`, run the generated code for all 15 arrivals. Print for every call the active result, PC, privilege, x5, x10, x11, `mip`, `mtimecmp`, `mtime`, `mscratch`, `mepc`, `mcause`, `minstret`, the counts of writes and bus operations and the effects. Compare every field with predictions that the verifier computes from the two tables above by its own small interpreter. The evaluation confirms that the premises can hold together and that the statement talks about real runs.

## Mandatory controls

Each control changes one instruction of the assembly source in a disposable copy and relinks both files. The drop control changes the four bytes at file offsets 4120 to 4123 and the early control the one byte at 4130. Proof sources, statements, initial states and expectations stay as they are. The changed images must satisfy the premises and pass extraction, and the case theorem must first establish at every allowed base what goes wrong.

| Control | Change | What the case theorem shows | Rejected obligation |
| --- | --- | --- | --- |
| **Drop the saved PC** | `csrw mepc, x5` becomes `nop` (`00000013`) | For every k the handler returns to U+4 and **the ECALL traps again** within the 22 calls | `one_call_required`: for each of the 15 arrivals the number of ECALL traps is 1. Found 2 each time |
| **Clear too early** | `j` to b+44 becomes `j` to b+36 (`0040006f`) | For k = 3 to 12 the timer is pending, the ECALL path moves the deadline and **the interrupt is never delivered**. For k = 13, 14 the deadline has moved before it was due and nothing becomes pending. For k = 0 to 2 it was delivered before the call. The end states are [above](#claim) | `one_delivery_required`: for each arrival the number of timer entries is 1. Found 1 for k = 0 to 2 and 0 for the rest |

Both obligations are about both linked files and every admissible input, and assert that the 22 calls run to some state, with existence part of the conclusion. They stand in this order. A third fixes that both files hold the normal words. The early case passes the first and must fail at the second. Require exactly the named mismatch of the two lists. A failed premise, extraction or earlier proof, a digest change, crash or timeout supplies no control. Restore, rebuild and reproduce the original result with identical artifacts.

Separately challenge the verifier with altered observations: a wrong resumed PC, a changed x5, a wrong answer, a second call, a missed and a doubled delivery, a pending bit that is wrong at one boundary, a deadline that moves twice, a wrong `mepc`, a missing arrival, another case and an unrelated failure.

## No QEMU run

The row asks for a proof about every boundary. One run would cover one arrival, on a clock that K4.2 has not qualified, and add no evidence for the others. The delivery rule of the target, its delay of MTIP and its clock stay open for K4.2, K4.3 and the target checks in K7.

## Pins, trust and replay

The K0.7 [pins, trust and assumption rules](k07-spec.md#pins-trust-and-replay) and the K0.9 [limits](k09-spec.md#pins-trust-and-replay) apply unchanged. Import the K0.5–K0.9 proof sources unmodified and recheck them in every clean build. No handwritten ISA substitute, new axiom, admission or model change. The step-to-tick rule and the premise d < D are reported as new review inputs. One verifier covers K0.9 and K0.10. From the first of the three controls through restoration there are 3,600 seconds.

## Outside this claim

One arrival. No second deadline, arbitrary or repeated arrivals, wrap of `mtime`, or tick while the handler of the timer runs (K3, K4). No other interrupt source or priority between sources, no nested trap and no interrupt in Machine mode. The program saves one register because it uses one: this is no context switch (K3.1). It does not check who called or why (K5). No real clock, delay or rate (K4.2), no enabling or arming by linked code, no scheduling. No confinement of arbitrary User code, paired confidentiality, QEMU or hardware evidence. All 16 K0.2 target groups and the K0.12 route decision stay open.
