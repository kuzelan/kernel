# K0.8 · Compare the round trip with QEMU

[Requirement](steps/00-foundation.md) · [Contract v0.5.1](contract.md) · [K0.7 specification](k07-spec.md) · [Machine profile](k02-profile.md) · [Evidence](../evidence/K0.8.md)

## Claim

There are two parts of different kinds. Keep them apart in every record.

1. **Theorem.** A [decoder](#decoder) reads a trace of ten register observations and nothing else. For every allowed base b, every free input, both incoming `mip` values and every RAM holding the K0.7 program, the ten states **reached by running** `calls 0 k` for k = 0…9 exist, their trace is the one that the [comparison](#comparison-with-the-certified-states) computes from b and the inputs, and it decodes to **one call from b+4100 with result 291, resumed in User at b+4104**. State the runs and their existence in the conclusion, as `resumed_pc_required` does. A statement about predicted states alone is not enough.
2. **Observation.** A fresh build of both K0.7 files runs in the [pinned QEMU](k02-profile.md#simulator-pin) with a [launch](#launch) that **departs from the pinned K0.2 settings in one CPU property, `num-triggers=0`**, because the pinned launch crashes QEMU at this program's first MRET. An unproved setup program, started through the loader instead of the reset ROM, brings the hart to the start state. The recorded trace of each run decodes to the same call. Every compared field of every state equals the state that part 1 certifies for that run's own starting registers.

The second part is test evidence for two files, one starting state each and one QEMU binary, single-stepped by a debugger. It is not a proof about QEMU, and neither part says anything about hardware, boot, loading in general or an unpaused run.

K0.7's theorem is rechecked in the same trial from the bytes that QEMU ran. The trial builds the files once, gives them to QEMU and to the Lean extractor, and compiles the proof against the extracted bytes. The base b of a run is the entry of the linked file, never the recorded PC.

## Observations

Ten states per run: before the first image instruction (S0, at b) and after each of the nine calls (S1–S9). The position in the trace is the number of calls, fixed by the format. S2 is before the ECALL, S3 is trap entry before any handler instruction, S8 is after the return.

**Compared fields**, 66 per state, in this order.

| Fields | Why they are included |
| --- | --- |
| PC, privilege, x0–x31 | What the call changes and what it must leave alone |
| `mstatus`, `mcause`, `mepc`, `mtval`, `mscratch` | Trap state |
| `minstret` | Shows that the ECALL is not counted as retired |
| `mtvec`, `mie`, `mip`, `misa`, `mhartid`, `menvcfg`, `mcounteren`, `mcountinhibit` | Fixed controls in the theorem's premises |
| `pmpcfg0`, `pmpcfg2`, `pmpaddr0`–`pmpaddr15` | The protection state in the theorem's premises |

Every field is the unsigned value of the register as Machine reads it. Privilege is 0 for User and 3 for Machine. x0 is 0. The two 32-bit counter controls are zero-extended. `pmpcfg0` and `pmpcfg2` pack slots 0–7 and 8–15 with the lowest slot in the lowest byte.

**Read at S0 only**, by the observer, against fixed values: `mhpmevent3`–`31`, `mvendorid`, `mimpid`, `mconfigptr` and the memory-mapped `msip` and `mtimecmp` are 0 and `marchid` is 42.

**Excluded by name.** `mcycle` and `mtime`, because QEMU advances both with the instruction clock and the model harness never ticks them. Model bookkeeping (`nextPC`, `minstret_increment`, `written_event_index`) has no QEMU counterpart. The stub also serves `fflags`, `frm`, `fcsr` and PMP slots 16–63. They are outside this profile and are not read, which narrows the K0.7 statement that every exposed start register is read.

**Memory.** Read both pages, 8,192 bytes from b, before the first and after the last image instruction. The bytes of the first page beyond the file are QEMU's fresh RAM. Claim nothing about them except that they do not change.

**Refused registers.** Record that QEMU's debug stub refuses `medeleg`, `mideleg`, `satp`, `tselect` and `tdata1`.

## Decoder

A total Rocq function over the raw trace, with no access to the base, the program or the certified states. It returns the call or the **first named mismatch** with the expected and the observed value.

| Order | Name | Check |
| ---: | --- | --- |
| 1 | `Malformed` | Ten states of 66 fields |
| 2 | `Privileges` | The ten privileges are 3 0 0 3 3 3 3 3 0 0, so User entered Machine once and returned once. The values are those of the first state that differs |
| 3 | **`PreTrapPC`** | The PC in S2 equals the saved `mepc` in S3 |
| 4 | `TrapEntryPC` | The PC in S3 equals `mtvec` in S2 |
| 5 | `Cause` | `mcause` in S3 is 8 |
| 6 | `ResumedPC` | The PC in S8 equals the saved `mepc` in S3 plus 4 modulo 2^64 |
| 7 | `CallerRegister` | x0–x9 and x11–x31 in S8 equal those in S2 |
| 8 | `NextPC` | The PC in S9 equals the PC in S8 plus 4 modulo 2^64 |

The call carries its site (the PC in S2), its result (x10 in S8) and the resumed PC (in S8), all taken from the observations. The expected values come from other observations in the same trace, not from the program. So one definition serves the certified states at every base and the recorded traces.

## Comparison with the certified states

Take the free inputs of the theorem from S0: x1–x31, `mscratch`, `mcause`, `mtval` and `minstret`. Take incoming `mip` as `0x80`. Set the free inputs that have no compared field (`mcycle`, `mtime`, the inactive counters and the model bookkeeping) to zero or false, since no compared field depends on them. Compute the ten certified states for the file's base and those inputs. Compare the two traces, including their lengths, and return the first difference with its state, field and both values.

At S0 those 35 fields are compared with themselves and show nothing. The other 31 are compared with the theorem's fixed start values, so a start state outside the visible premises is a difference, not an accepted run. From S1 on all 66 are predictions.

## Fixed obligations

Each is one statement about both runs, checked by computation, in this order. Print both verdicts first.

1. `observed_program`: in both recordings the 36 program bytes and the zero fill equal the linked file's, and the two recordings of all 8,192 bytes are equal. This supplies the theorem's RAM premise for the recorded runs.
2. `observed_call_required`: the decoder returns the call from b+4100 with result 291, resumed at b+4104.
3. `observed_states_certified`: there is no first difference.

## Reaching the start state

[setup.s](../proof/k08/setup.s) is a small Machine program linked at `0x80100000`, outside both images. For the given base it writes `mtvec`, `mepc`, `mstatus`, `mie`, `pmpaddr0` and `pmpcfg0`, puts `0x8000000000000007` in `mcause`, 1 in `mtval`, a pattern in `mscratch` and n in each xn up to x30, then jumps to b through x31. All other compared start fields keep their reset values.

It is **unproved test scaffolding**, not part of the image, the theorem or any later kernel. It shows that guest instructions can reach the observed part of the start state on this QEMU. K1 and K2 own the real caller.

| Premise of the theorem | Support here |
| --- | --- |
| Every compared field at S0, the fields read at S0 only, and the program bytes | Observed |
| No delegation | A set `medeleg` bit 8 would send this ECALL to Supervisor in the pinned source, so trap entry in Machine at `mtvec` with cause 8 excludes it for this call. The registers are refused by the stub and unwritable without Supervisor mode. Other bits cannot affect this run. Cite the source lines |
| Bare translation | Source: no MMU is configured. `satp` is refused |
| No triggers | The launch configures none. Trigger registers are refused. Cite the source lines |
| No interrupt taken | `mie=0` and `mip=0x80` are observed at every state, and steps run with interrupts and timers enabled |
| Every other fixed field of the start state, model bookkeeping, no other writer or DMA, a faithful loader and debug stub | No support here |

Only `mip=0x80` is exercised, because QEMU's timer is pending from reset. QEMU checks fetch protection when it fills its page cache, not for each instruction.

## Launch

The [K0.2 launch](k02-profile.md#reproduce-the-reset-observations) with these changes, for each file:

* **`num-triggers=0` added to the CPU properties. This is a proposed change to a pinned setting, so the maintainer must see it before merge.** With `sdtrig=off,debug=off` the pinned QEMU allocates no trigger state but still counts two triggers, and with `-icount` it reads that missing state on every privilege change. The unchanged launch therefore crashes QEMU at the first MRET. The profile excludes trigger intervention and records the two reported triggers as an open question. No theorem, model parameter or image depends on the setting. Dropping `-icount` would also avoid the crash but would lose the retirement count.
* `-kernel` with the image and `-device loader` with the setup program and `cpu-num=0`, which starts the hart at the setup entry and skips the reset ROM. This is not the K0.2 handoff.
* The debug stub on one end of a private socket pair instead of the monitor on standard input and output.

The profile document stays unchanged and its retained evidence covers its own launch only. Once, outside the trials, read all CPU properties of the paused machine with and without the new one and require `num-triggers` to be the only difference. Keep the recorded crash of the unchanged launch as the reproducer.

## Observer

Read-only. A small standard-library client speaks QEMU's debug protocol and may send only these packets: `qSupported`, `?`, `qXfer:features:read`, `Qqemu.sstep=1` (steps with interrupts and timers enabled), `Qqemu.PhyMemMode:1` (physical memory reads), `p`, `m`, `s` and `k`. It never writes a register or memory, sets a breakpoint or uses the monitor.

It checks the executable's digest before every start, uses an empty environment and a 60-second limit, and treats a signal, a setting not answered `OK`, a refused register, a wrong value among those read at S0 only, an unexpected register number or a missing reply as failure, not as an observation. The setup program must reach b within 500 steps.

Record the launch, the digests of QEMU, the image and the setup program and the raw replies. The trace given to Rocq is generated from the raw replies and checked against them.

## Mandatory control

In a disposable copy, after that transcription check, exchange **only two observations** in each recorded trace: the PC in S2 and the PC in S3. Require exactly those two values of each run to change. The run, the program bytes, the decoder, the certified states and the obligations stay as in the clean trial.

`observed_program` must still pass. Then require Rocq's first rejection to be `observed_call_required`, with the verdict **`PreTrapPC`** for both runs, U+4 as the expected value and T as the observed one. `observed_states_certified` would fail as well and is not reached. A failed run, a malformed trace, a rejected digest, a crash or a timeout supplies no control. Restore, run QEMU again and reproduce the original verdicts and the same compared fields.

Separately challenge the decoder and the comparison with single altered observations and require these results.

| Alteration | Result |
| --- | --- |
| The cause in S3 becomes 2 | `Cause` |
| S8 is in Machine | `Privileges` |
| S4 is in User, so Machine is entered again at S5 | `Privileges` |
| S8 resumes at the call | `ResumedPC` |
| x5 differs in S8 | `CallerRegister` |
| The ECALL is counted in S3 | First difference, S3 `minstret` |
| `pmpaddr0` differs in S0 | First difference, S0 `pmpaddr0` |
| The last state, or the last field of S9, is missing | `Malformed`, and a first difference in length |

## Pins, trust and replay

K0.7's pins and assumptions, unchanged. The decoder, the certified trace and their theorem join the universal recheck. No new axiom, admission or model change. Add to the trusted links: QEMU, its build and host, its debug stub, the setup program's assembly and link, the observer script and the transcription of its replies. The setup program and the observer cannot affect the theorem.

Run in the K0.7 verifier as part of its clean and restoring trials, plus one trial for the control. The control trial repeats the build, the run and the direct proof modules. It may omit the universal recheck, whose sources it does not change. Limits: K0.7's, and 60 seconds for each QEMU process.

## Outside this claim

Any QEMU behaviour outside these two runs, instruction by instruction correspondence, other starting registers, interrupts, faults, timing and counters other than `minstret`. The boot ROM, real loading, the K0.2 handoff and the persistence of any of this in another QEMU build. Hardware. The 16 target groups stay open. This evidence bears on some of their rows but completes none.
