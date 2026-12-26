# K0.5 · Return to the first user instruction

[Requirement](steps/00-foundation.md#fixture-and-timer-scope) · [Contract v0.5.1](contract.md) · [Evidence](../evidence/K0.5.md)

## Claim

For **every** state, RAM and permitted external response satisfying the inputs below, execute the full translated `try_step 0 false`, then `try_step 1 false` on its exact successor. An execution exists. Every maximal execution terminates with precisely two successful retirements. The first returns from Machine to User at U. The second fetches and executes the linked ADDI there as User, sets x5 to 42 and ends at U+4. The configured synchronous trap target is Machine at T. The same obligations apply to the separately identified Machine return control with its specified difference in privilege.

These are two calls by an external harness starting at phase 0 of a 100-step interval, before any separate `tick_clock`. The indices are harness inputs. No equivalence to the standalone Sail loop, its step numbering or a timed machine is asserted. Both calls must return false with the hart active. Prove successful retirement independently of that Boolean. Include all reachable choices, failures, exceptions, unsupported effects, stuck and infinite paths. Require a permitted reply at every reachable request, coverage of every permitted continuation and a finite bound on the effect path through each return. Compose without resetting bookkeeping, sampling a new environment or assuming the second entry state.

## Only layout and byte binding

Let B = `0x80000000`, T = B+4 and U = B+4096. Assemble and statically link one little-endian RV64 executable with entry B, exactly two RX loads, equal virtual and physical addresses, alignment 4096 and no relocations or runtime fixups. Use the unchanged [K0.4 load profile v1](../evidence/K0.4.md#load-profile-v1).

| Start | File offset | File bytes | Memory bytes | Payload in address order |
| --- | ---: | ---: | ---: | --- |
| B | 4096 | 8 | 8 | `73 00 20 30` (MRET), `13 00 00 00` (NOP at T) |
| U | 8192 | 4 | 4096 | `93 02 a0 02` (ADDI x5, x0, 42), then 4092 zero-filled bytes in memory |

Bind the **whole linked file** to the checked Lean extractor on every rebuild. Check success, entry, both exact records, every loaded byte, RX flags, file offsets versus fill provenance, the gap and both ends. Compare the transcription with disk independently. Derive Rocq inputs from the actual extracted image and compare them independently against it. Keep the literal predictions above separate from extraction and execution. A digest, disassembly or assertion of the expected opcode as an execution premise is insufficient.

Faithful placement supplies exactly those bytes in RAM, including the pad and **all** of [U+4,U+4096). Everywhere outside the two intervals RAM is arbitrary, including [B+8,U). Check address arithmetic, alignment and containment in ordinary profile RAM without wrap. The cross-check between Lean, disk and Rocq is trusted. Actual loading and independent live observation remain with K2.5 and K2.10.

## Inputs, independent of success

Use the [K0.2 editions](k02-profile.md#specification-baseline) and the [K0.3 configuration](k03-sail.md). Define fresh fixture predicates. K0.3's `Start` requires slot 0 off and its `ProfileControls` requires a zero vector. Conjoining those records with this fixture would make the claim vacuous.

* One active little-endian RV64I hart 0 at an instruction boundary in Machine at B. IALIGN 32, fixed `misa=0x8000000000100100`, U, Zicsr, Zifencei, Ziccif, RVFI off, Bare addressing, 56 implemented physical bits, no S, H, enhanced PMP, debug, triggers or other executable extensions. Use K0.3 identity, PMA, counter masks, inactive controls and device settings except as specified here. Check the actual configuration including `config_is_valid`.
* `mepc=U`, `mtvec=T` (Direct), `mstatus=0x200000000` (MPP=U), `mie=0` for **all** individual sources. No delegation, with zero backing including `medeleg`, `mideleg`, `hedeleg` and `hideleg`. Zero `satp`, `mseccfg`, `menvcfg`, `mcounteren`, `mcountinhibit`, event selectors and retirement filters (both MINH and UINH clear in zero `minstretcfg`). No landing pad expected (`elp=0`), no pending event or trigger write (both indices None), no HTIF window. Keep the remaining inactive representation consistent with [K0.3's witness](../proof/k03/Witness.v).
* Sixteen unlocked PMP entries, grain G=0. Slot 0 has `cfg=0x1d`, `addr=0x200005ff`. Slots 1 through 15 have both fields zero. Show legal values with generated `pmpWriteCfg` and `pmpWriteAddr`, including the unlocked and TOR conditions. Derive RX NAPOT [U,U+4096) and check the actual address matches and access decisions. Check legal representations of status, vector and saved PC. These are representation checks. No PMP installation or CSR-writing guest prefix is part of the execution.
* Architectural x0 is zero. Independently vary all old x1 through x31, including x5 already 42, all 64-bit `mcycle`, `minstret`, `mtime`, inactive HPM counters, legal inactive `mscratch`, `mcause`, `mtval` as in K0.3, incoming `nextPC` and `minstret_increment`. Construct the full state and RAM jointly for every combination of free inputs and both pending samples, independently of execution.
* Stable K0.3 idle platform and CLINT, `msip=0`, `mtimecmp=0`, no other pending inputs. Initial `mip` is either delayed zero or `0x80` (MTIP), independently of time. No NMI, reset, hotplug, debug intervention, hardware failure, DMA, independent writer or intervening tick. No premise excludes internal failure.
* Register replies use actual stored values and single-register updates. Coherent executable ordinary RAM answers the two aligned width-four plain physical instruction requests with addressed bytes in little-endian order, no tags and no fault. Define replies independently of expected words and outcomes. Require every reachable request to be covered. Never assume the fetch, privilege change, access decision, decode, masked dispatch, retirement or final state.

## Required observations

Check the generated path through sampling, dispatch, translation, access, fetch, decode, execution, PC update and retirement. At each boundary prove the complete state equal to the incoming state with just the updates below. Check the ordered effects, including intermediate writes even when they repeat a value.

| Observation | First call | Second call |
| --- | --- | --- |
| PC and effective fetch privilege | B, Machine | U, User |
| Bare physical fetch and PMP | B, no match, Machine allowed | U, full match in slot 0, execute allowed |
| `F_Base` and `instr_info` | `0x30200073`, MRET, Machine | `0x02a00293`, ADDI x5, x0, 42, User |
| Fetch trigger reentrance | true | false |
| Active result | `Step_Execute(Retire_Success(), …)` | `Step_Execute(Retire_Success(), …)` |
| `nextPC` and committed PC | Transient `nextPC=T`, redirect to U, commit U | U+4 |
| Current privilege, GPR change | User, none | User, x5 = 42 |

1. Derive one atomic four-byte instruction read per call with the actual linked word. No fetch at T or U+4, data transaction, MMIO, memory write, retry, trap, interrupt delivery, halt or extra retirement. Prove MRET takes its target from `mepc`. After it `mstatus=0x200000080` (MPP=U, MIE=0, MPIE=1, MPRV=0), unchanged by ADDI.
2. Both samples set `mip=0x80` by unsigned comparison. Show `dispatchInterrupt` selects none on each actual dispatch and at both returned boundaries, including the final state. In U, MIE clear alone would be inadequate. Each retirement increments `minstret` modulo 2^64, leaves `minstret_increment=true` and ends with both write indices None. Preserve `mcycle`, time, aliases consistent with storage, remaining counters, all other registers, trap saves, enables, delegation, translation, protection, devices, every RAM byte and all other model state.
3. At both returned states check generated `exception_delegatee` for a hypothetical synchronous user environment call (cause 8) from the actual privilege. Require Machine. For every cause word `prepare_trap_vector` for Machine must give T. These read-only probes and the final dispatch check add no steps to the trace. No exception is raised and the pad at T is never executed.
4. Callbacks are passive unit operations. Statically audit guards, order and arguments in Sail and generated text, including the conditional mip callback only on the first sample from zero, memory and fetch sites, announcements, MRET status callback, redirect to U, `xret_callback(true)`, ADDI integer write and both PC and retirement sites. Record erased sites and gaps. The proof concerns actual effects and returned values. It makes no claim of a checked callback log or arbitrary observer behaviour.

## Witness and controls

For each initial pending value take x[i] = i, `minstret=0xffffffffffffffff`, `mcycle=17`, `mtime=0`, all other free words and outside memory zero, old increment false. Check the whole frame above. At U require x5=5 and `minstret=0`. At U+4 require x5=42 and `minstret=1`. Both times require x6=6, cycle 17, time zero, MTIP pending and the expected privilege and target.

In a disposable copy change **only initial MPP** to Machine (`mstatus=0x200001800`). Keep the image, `mepc`, vector, pending cases, every other input, proof policy and fixed User assertion unchanged. Require a legal alternate start and both successful retirements with the same addresses, words, status after MRET, register and counter results. Current privilege after MRET, second effective fetch and `instr_info` privilege and final privilege are Machine. Second trigger reentrance is true. Probe Machine environment call (cause 11) for the alternate. The Direct target remains T.

After establishing that alternate success, separately require Rocq to reject `user_mode_required` asserting **User at the actual second fetch**. Check the same assertion succeeds cleanly. A failure of the original input predicate, an earlier mismatch, a changed digest, crash or timeout supplies no control. Separately challenge the verifier with a wrong second PC, wrong trap target, missing required observation and interrupt delivery in place of masked dispatch. Require rejection of each discrepancy and acceptance of the restored observations.

## Pins, trust and replay

Use the unchanged [K0.4 Lean and Python pins](../evidence/K0.4.md#pins-and-replay-limits), ARM64 macOS, Zig 0.14.1 and [K0.3 strict tool and source pins](../tools/k03_pins.py). Use Sail RISC-V 0.17.1, Sail 0.20.3, Rocq 9.1.1 and the full repaired `rv64d.v` (SHA-256 `f793ebe3e5caadb839562f32c7480f2a8ad2607ccfa0d651d02e94ab1fe46729`). Keep the [translation and repairs](k03-sail.md) explicit. No handwritten ISA substitute, new axioms, admissions, unchecked answers or weakened obligations. Trust includes the specification, external premises, file binding, model translation, repairs, libraries, checkers, host and observation tools.

Report every theorem and its assumptions. Allow only K0.4's `propext` and `Quot.sound` if needed in Lean and the [K0.3 direct external inventory](../evidence/K0.3.md#complete-direct-assumption-inventory) in Rocq. Require universal replay abstracting all 83 generated declarations at their pinned types, closed reports and separate inhabitation checks. Verify the exported dependencies and require the same semantic control in direct and universal checking.

Run serial builds in fresh harness copies for witness, proof, mutation, immediate restore and clean replay. A full proof may include the witness and a full restoration may supply the replay as in [K0.3](k03-tools.md#replay-the-candidate). Require exit 0 for clean trials and 1 only for the named rejection. Compare complete inputs and modes, deterministic bytes and observations. Limit each trial including building and checking to 1,800 wall seconds, mutation through restoration to 3,600 seconds, peak RSS to 8 GiB per process, working storage to 20 GiB and concurrency to four jobs maximum. Supervise and record measurements, reused dependencies, repair effort and failures. Missing measurements or exceeded limits keep the result open.

Run `./dev check` and `./dev impact K0.5`, assess actual dependencies and replay affected claims. Require fresh independent review and clean reproduction of the entire candidate, controls and restoration against the same pins and manifest. Preserve failures. Any change to this requirement needs separate design review and renewed replay.

All observations are public synthetic values. No boot, four-page Entry, general confinement, trap handling, timer delivery, relocation family, paired confidentiality, timing, platform qualification or K0.12 route decision follows. K1 and K2 must establish protection and entry. K0.10 and K3 must replace the interrupt assumption. All 16 K0.2 target groups remain open.
