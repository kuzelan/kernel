# K1.8 · The first linked kernel routine: program one slot

[Requirement](steps/01-memory.md) · [What one entry can express](k1-entries.md) · [Register values and what they mean](k1-encoding.md) · [Machine profile](k02-profile.md#target-qualification-checklist) · [Contract v0.5.1](contract.md)

One specification for the fourth checkpoint of stage K1. A slot is one entry of the PMP, with its configuration byte and its address register. K1.6 and K1.7 say which values a slot should hold and what values mean. K1.8 is the first code of the kernel that writes them. It switches one slot off, writes its address, writes its byte, reads both back, and returns only if they are what was asked for. If not, it goes to an instruction that jumps to itself. Each of these statements has its own conditions, which follow below.

## Claim

1. **It works.** From every state that meets the [entry conditions](#entry-conditions), at every [admitted base](#placement) and for each of the 16 slots, the twelve instructions of the routine run and return. Then the slot holds exactly the byte and the address that were asked for. All other bytes and addresses, all registers outside a fixed list and all of the memory are as before. This also holds if the clock moves between any two instructions.
2. **The order.** The writes to the PMP registers are listed in order. From the first change of the slot until its new address is in place the slot is off. Both registers are read back after the last write and before the return.
3. **The check is exact.** From the first readback on, from every state that meets the [conditions of `check_exact`](#what-holds-at-the-return), the routine reaches its return exactly if the slot holds the byte and the address that were asked for. Otherwise it reaches its last instruction. The PMP registers may have any contents that allow the fetches of the comparison, locks included.
4. **It stops there.** From every state that meets the [conditions of `Stuck`](#failure) at the last instruction, the hart stays at it in Machine mode for every number of further calls. The PMP registers keep their values, and the only memory access is the fetch of this instruction. This and the step from each of the two branches, which has [conditions](#failure) too, need far less than the entry conditions.
5. **The linked bytes.** The routine for slot 1 is linked at two bases. Both files have the same 52 bytes, and these are the instructions of the claims above.

All of this is about the pinned Sail model. What a slot allows for an access is K1.9.

## The routine

| Offset | Instruction for slot 1 | Effect |
| ---: | --- | --- |
| 0 | `addi t0, zero, 255` | |
| 4 | `slli t0, t0, 8` | t0 selects the byte of this slot |
| 8 | `slli t1, a1, 8` | t1 is the new byte in its place |
| 12 | `csrrc zero, pmpcfg0, t0` | **The slot is off** |
| 16 | `csrrw zero, pmpaddr1, a0` | **The new address** |
| 20 | `csrrs zero, pmpcfg0, t1` | **The new byte** |
| 24 | `csrrs t2, pmpcfg0, zero` | Read the bytes back |
| 28 | `and t2, t2, t0` | Keep that of this slot |
| 32 | `bne t2, t1, fail` | |
| 36 | `csrrs t2, pmpaddr1, zero` | Read the address back |
| 40 | `bne t2, a0, fail` | |
| 44 | `jalr zero, 0(ra)` | Return |
| 48 | `fail: jal zero, fail` | **Stay here** |

For slot i the two shifts are by 8·(i mod 8), the address register is `pmpaddr`i, and the slots 8 to 15 have their bytes in `pmpcfg2`. In Rocq, `slot_code i` has the 13 words and instructions as a function of i, and `slot_word i k` is the word number k.

**One routine for each slot.** The number of a register is part of the instruction. A slot as an argument would need a table of jumps. So there is none, and the theorem covers each of the 16 programs. Only slot 1 is linked, because it has a neighbour on each side. A later row links others if it needs them.

**Why this order.** While the slot is off it matches nothing, so its address can change. (A TOR entry in the next slot still uses this address, [see below](#what-holds-at-the-return).) The address is read back after the byte is written, because with a coarser grain it [reads differently](k1-encoding.md#a-coarser-grain) while the slot is off.

**What a caller has to know:**

| Register | At the entry | At the return |
| --- | --- | --- |
| `a0` (x10) | The value for the address register | The same |
| `a1` (x11) | The byte, with zeros above it | The same |
| `ra` (x1) | The address to return to, a multiple of 4 | The same |
| `t0`, `t1`, `t2` (x5 to x7) | Anything | Overwritten |
| All other integer registers | Anything | The same |

It uses no stack and no data. The values come in already encoded. Which code encodes them [stays open](k1-encoding.md#k16--the-encoder).

**K1.10 decides whether it calls this routine.** It may prefer to switch several slots off with one write, and on with another. One write reaches the eight slots of one configuration register. The lemmas about the instructions are for all slots and in files of their own, so K1.10 can use them in both cases. Nothing here is built for it in advance.

## Entry conditions

```coq
Definition slot_byte (s : regstate) (i : Z) : mword 8 := vec_access_dec (register_lookup pmpcfg_n s) i.
Definition slot_value (s : regstate) (i : Z) : mword 64 := vec_access_dec (register_lookup pmpaddr_n s) i.
Definition unlocked (s : regstate) : Prop := forall i, 0 <= i < sys_pmp_count -> pmpLocked (slot_byte s i) = false.
Definition settled (c : mword 8) : Prop := pmpWriteCfg c c = Interface.Ret c.
```

`Asked mem s b i c v r` has all conditions: memory `mem`, state `s`, base `b`, slot `i` from 0 to 15, byte `c`, value `v`, return address `r`.

| Condition | Why | Who has to provide it |
| --- | --- | --- |
| The PC is `b` | | The caller |
| `a1` is `c` with zeros above it, and `c` passes `legal_config` of [K1.5](k1-entries.md#the-check-1): off, R, RW or RX | A longer value can change the next slots too. With 0x1b1b the byte of slot 2 changes as well | The caller |
| `a0` is `v`, a value that a write keeps, which means below 2^54 | The register drops the higher bits. Then the comparison fails | The caller |
| `ra` is `r`, a multiple of 4 | The profile has no compressed instructions | The caller |
| The 13 words are in memory at `b`, which is [admitted](#placement) | | The loader (K2.5), and K7.1 for the final image |
| No lock in the slots 0 to 15 | A write to a locked slot does nothing. A lock could also take away the fetch of the routine, even one in a later slot that this slot has covered so far. Some states with a lock would work too. The theorem does not cover them | K2.6 at boot. No byte that K1.5 accepts has a lock |
| The seven other bytes in the same configuration register are `settled`: writing one back to itself leaves it as it is | One instruction writes all eight. The model changes an unlocked byte with bit 5 or 6, or with write but no read. A neighbour with 0x20 becomes 0x00 | K2.6 at boot. Later it always holds: **everything that the model's own write stores is settled** (`written_settled`) |
| For slot 15: entry 16 is no locked TOR entry | It would block the write to the address of slot 15 | The platform. `Entry` does not speak of entry 16, and it cannot be read here. It is one of the [`platform_registers`](k11-rocq.md), so K2.6 takes this as a premise and K2.9 has it in its `target` |
| `Masked s b`, the state of the hart | See below | See below |

**The state of the hart.** `Masked s a` is what one call needs so that Machine mode executes the instruction at `a` and no interrupt comes first:

| Condition | Who has to provide it |
| --- | --- |
| The PC is `a`. The mode is Machine. MIE is clear in `mstatus` | K2.6 at boot, K3.2 after a trap |
| The hart is active, no landing pad is expected, no trigger event is recorded, the memory map is that of the profile, and there is no `tohost` device: `hart_state`, `elp`, `written_trigger_index`, `pma_regions`, `htif_tohost_base` | The platform. All five are `platform_registers`, with the same rows as entry 16 |

**Everything else is free:** all other bits of `mstatus`, `mie`, `mip`, `misa`, `mhartid`, `menvcfg`, the counters and their filters. So every interrupt may be enabled and pending. K0.9's lemma for one call, `turns_at`, fixes most of these, because it also serves User mode. For Machine mode with MIE clear, `masked_call` in `Masked.v` proves it without them, for any one instruction that retires, makes no access to memory, and makes the same writes to the registers of a fixed list in every state that the clock and the bookkeeping of the model allow. The routine and both failure proofs use it.

**The clock.** Before each instruction the state may change by any list of writes to `mcycle` and `mtime`. The tick of the model's clock is such a list. K0.10 has proved it for the case that `mcountinhibit` and `mcyclecfg` are zero (`ticks`), and then the tick writes both. Where cycles are not counted, the model writes only `mtime`. This is no statement about real time.

## What holds at the return

```coq
Fixpoint Follows mem clock index s calls final t : Prop :=
  match calls with
  | [] => Masked s final /\ t = s
  | (a, w, pmp) :: rest => Masked s a /\ exists ws n, let s' := updated ws (updated (clock index) s) in
      Serves mem (updated (clock index) s) (try_step index false) false ws [bus_event a (Z_to_bv 32 w)] n /\
      filter of_pmp ws = pmp /\ (only_timer s -> only_timer s') /\ Follows mem clock (index + 1) s' rest final t
  end.
```

This describes calls of the model's step function, one after the other. Each starts from the exact state that the one before has left, after the writes of the clock. For each call the list `calls` has the address and the word of its fetch, which is its only bus operation, and its writes to the two PMP registers. K0.9's relation `Serves` gives a call exactly one result (`serve_complete`).

**Between any two calls** `Masked` holds, so K1.11 can use each of these states. The part with `only_timer` is for later proofs that use the lemmas of K0. These need `msip` = 0 and at most the timer bit in `mip`. If this holds before a call, it holds after it.

`slot_programmed`: if `Asked mem s b i c v r`, then for every behaviour of the clock there is a state `t` with `Follows mem clock index s (slot_calls s b i c v) r t` and:

| Part | Statement |
| --- | --- |
| Instructions | There are twelve calls. Call k fetches word k at b + 4k |
| Writes | The writes to the PMP registers, by call, are those [below](#order-and-synchronisation) |
| Return | The PC is `r`, and `Masked` holds |
| Slot | Its byte is `c` and its address is `v` |
| Other slots | For every other entry of the model's 64, the byte and the address are the same bits as before |
| Everything else | Only these registers may differ: PC, nextPC, x5, x6, x7, the two PMP registers, `mip`, `minstret`, `mcycle`, `mtime` and two that the model uses for counting (`minstret_increment`, `written_event_index`) |

It returns whenever the entry conditions hold. A routine that always fails does not meet this claim.

`slot_setting` connects this with K1.7: if `v` is the encoded value of a region and `c` the byte of a role and a part, then `decode_entry (slot_byte t i) (slot_value t i)` is `setting_for` of these.

`check_exact` is about the calls from the first readback on, and does not ask who wrote the slot. The PC is b + 24, `t0` is 255 and `t1` is `c` in the lane of the slot, both with zeros elsewhere. `a0` is `v`, and `Masked` holds. The PMP registers have **any** contents for which Machine mode may fetch the five words from b + 24 to b + 40, which are `slot_word i 6` to `slot_word i 10` in RAM. Then the calls lead to b + 44, the return, if `slot_byte s i = c` and `slot_value s i = v`, and else to b + 48. Neither of these two words is fetched. It takes five calls, or three if the byte is wrong. Only `t2` and the registers of [the last row above](#what-holds-at-the-return) may change, without x5, x6 and the PMP registers. So a readback that compares the wrong thing cannot meet this claim, even if it returns in every state that meets the entry conditions.

**This is about registers and settings, and not about access.** If the next slot has the mode TOR, its region begins at the address of this slot. So its region can change although its registers do not, even while this slot is off. `decode_entry` refuses every TOR entry.

## Order and synchronisation

With `old` for all configuration bytes at the entry, `off` for the same with slot i at 0, `on` for the same with slot i at c, and k = i mod 8, the writes to the PMP registers are:

| Call | Writes |
| --- | --- |
| 0, 1, 2 | None |
| 3 | `old` k times, then `off` 8 − k times |
| 4 | The addresses at the entry, with `v` for slot i |
| 5 | `off` k times, then `on` 8 − k times |
| 6 to 11 | None |

In the model one instruction writes the eight bytes one after the other, and each time the whole register file. So the slot is off from its first change until the new address is in place, and gets its byte only then. Calls 6 and 9 read the two registers. They come after the last write and before the return at call 11.

**No fence instruction.** The row asks the routine to synchronise and names fences. **The order above takes their place, for the maintainer to confirm by merging.** The reasons are those of [K0.9](k09-spec.md#no-fence):

* ISA 1.12 §3.7.2 needs SFENCE.VMA after a PMP write only for page-based translation and caches that belong to it. The profile has no translation. SFENCE.VMA is no instruction there and would trap (`fence_illegal`).
* The ISA orders a write to a CSR before every later instruction whose behaviour it changes. The pinned model runs one instruction after the other, so it cannot confirm or refute that for a processor.
* FENCE.I and a FENCE such as `fence rw, rw` have an effect for which K0.9's memory relation has no answer. To add one would need a new rule and prove nothing more in this model.

A target with translation, or with a cache for PMP entries, needs this decision again.

## Failure

Under the entry conditions neither branch goes to `fail` in the model. That instruction is there for boards that store something else and for states that break the conditions. So it is proved on its own, from less:

```coq
Definition may_fetch (s : regstate) (a : Z) : Prop :=
  result_in s (pmpCheck (Physaddr (Z_to_bv 64 a)) 4 (InstructionFetch tt) Machine) = Some (inl None).
Record Stuck (mem : ram) (s : regstate) (a : Z) : Prop := {
  stuck_masked : Masked s a; stuck_place : InRam a; stuck_word : read_le32 mem a = 0x0000006f; stuck_fetch : may_fetch s a }.
```

`InRam a` says that `a` is a multiple of 4 in the usable RAM, 0x80000000 ≤ a and a + 4 ≤ 0x87e00000. The PMP registers may hold anything else, locks and TOR included.

| Theorem | Statement |
| --- | --- |
| `stays_stuck` | From `Stuck mem s a`, for every n and every behaviour of the clock there are n calls. Each fetches the word at a, as its only bus operation. After them `Stuck` holds again |
| `branch_fails` | At each of the two branches of `slot_code i`: `Masked`, its word and the word 0x6f in RAM, `may_fetch` for the branch and for b + 48, and different values in the two registers that it compares. Then one call leads to `Stuck` at b + 48. Its only bus operation is its own fetch |

In both, only PC, nextPC, `mip`, `minstret`, `mcycle`, `mtime` and the two registers that the model uses for counting may change, so the PMP registers are the same. `mip` can change because every call takes a new sample of the timer, also with MIE clear.

**Containment** is meant in this sense, from every state that meets `Stuck`. No user code runs again, and no later instruction of the routine or of its caller. A reset, a nonmaskable interrupt and a change of the memory from outside are not covered.

**The fetch at b + 48 is a real premise.** A locked TOR entry can cover the branches and deny the last word. Then the branch goes to an instruction that the hart cannot fetch. That is an exception, and nothing is claimed about it. K1.11 adds a path for unexpected exceptions. Under the conditions of `Asked` no slot from 0 to 15 has a lock, so this cannot happen there.

**The slot may be on when the routine fails.** In run 6 [below](#table-of-runs-and-controls) the next slot has a locked TOR entry. It blocks the write to the address, but not the one to the byte. At the end the slot is on with its old address. The conditions of `Stuck` hold there, so this is contained as well. There is no code that cleans this up. K1.11 has to know it, because it adds the paths for failures inside a switch.

## Placement

Every base b with b mod 4 = 0, 0x80000000 ≤ b and b + 52 ≤ 0x87e00000. This is the RAM of the profile without its last 2 MiB, which are reserved for the device tree. The branches and the jump are relative, and no address is a constant in the code or in the theorems about it.

One assembly source is linked twice, at 0x80000000 and at 0x87dfffcc. These are the lowest and the highest admitted base. The second one is no multiple of a page. The theorems about the instructions are for words in memory, at every base and for each slot. `linked_words` says that both files have the bytes of `slot_code 1`. A move of the routine repeats only this part. For other bases and slots no file is claimed.

The files have one segment each and go through [K0.4's extractor](../evidence/K0.4.md#implementation-and-checked-scope). Lean checks for every address what a loader has to put there: these 52 bytes and nothing else.

## Files

| File | Content |
| --- | --- |
| `kernel/slot.s` | The routine for slot 1. **`kernel/` is new, for code of the kernel.** The programs of K0 were fixtures and stay in `proof/` |
| `kernel/README.md` | Each kernel instruction in an image, with the theorem that covers it or "not covered" |
| `proof/k1/slot.ld`, `proof/k1/Image.lean` | The linker script and the Lean check of the two files |
| `proof/k1/Masked.v` | One call in Machine mode with MIE clear, for any instruction that meets the conditions [above](#entry-conditions) |
| `proof/k1/Unlocked.v` | Without a lock in slots 0 to 15 the PMP lets Machine mode fetch from all of the usable RAM |
| `proof/k1/Packed.v` | What the instructions for the PMP registers read and write, with one lemma for all slots |
| `proof/k1/Code.v` | `slot_code`, and that its words are its instructions |
| `proof/k1/Routine.v` | `Asked` and the claims 1 to 3 |
| `proof/k1/Stuck.v` | Claim 4 |
| `proof/k1/Placed.v` | The linked bytes, the table of runs and claim 5 |

They come after the proofs of K0 and use their lemmas for the fetch, the decoder and the jump. The proofs of K0, the files of K1.1 to K1.7 and the merged specifications stay as they are.

## Table of runs and controls

`Placed.v` has one table, `runs_answers`, before its other theorems. It runs the bytes of both linked files in the model for twelve calls, from eight states, and compares with fixed answers. For each run it has the PC at the end as an offset from the base, the bytes and the addresses of slots 0, 1 and 2, and the contents of slot 1 in order, each time it changes at the end of a call. The return address is the base + 256.

The slots that are not mentioned hold zeros. `busy` is: slot 0 has 0x1d with 0x200005ff, slot 1 has 0x19 with 0x20000000, slot 2 has 0x19 with 0x20000bff. P is 0x200001ff.

| | State | Asked for slot 1 | Ends at | Bytes 0, 1, 2 | Addresses 0, 1, 2 | Slot 1 in order |
| ---: | --- | --- | ---: | --- | --- | --- |
| 1 | `busy` | 0x1b, P | 256 | 1d 1b 19 | 0x200005ff, P, 0x20000bff | (19, 0x20000000) (00, 0x20000000) (00, P) (1b, P) |
| 2 | `busy` | 0, 0 | 256 | 1d 00 19 | 0x200005ff, 0, 0x20000bff | (19, 0x20000000) (00, 0x20000000) (00, 0) |
| 3 | Zeros. The timer is enabled and due | 0x1d, P | 256 | 00 1d 00 | 0, P, 0 | (00, 0) (00, P) (1d, P) |
| 4 | Slot 1 has 0x80, off and locked | 0x1b, **0** | **48** | 00 80 00 | 0, 0, 0 | (80, 0) |
| 5 | Zeros | 0x1b, 2^54 | **48** | 00 1b 00 | 0, 0, 0 | (00, 0) (1b, 0) |
| 6 | Slot 1 has 0 with 5, slot 2 has 0x89 with 7, a locked TOR entry | 0x1b, P | **48** | 00 1b 89 | 0, 5, 7 | (00, 5) (1b, 5) |
| 7 | `busy` | `a1` = 0x1b1b, P | **48** | 1d 1b **1b** | 0x200005ff, P, 0x20000bff | as 1 |
| 8 | Slot 0 has 0x20, slot 2 has 0x5b | 0x1b, P | 256 | **00** 1b **1b** | 0, P, 0 | (00, 0) (00, P) (1b, P) |

Runs 1 to 3 meet the entry conditions. `change_asked` proves this for run 1 at both bases. The others each break one, and show why it is there. Runs 4 to 7 reach the failure. In run 4 only the byte is wrong and in runs 5 and 6 only the address, so each branch has a run of its own. In run 8 the routine returns although both neighbours have changed.

A control changes the assembly source in a disposable copy and links again. The Lean check and all earlier proofs still pass. Then Rocq has to reject `runs_answers`, at its `reflexivity`, with exactly the answers below in place of the fixed ones. The answers are the same at both bases. The tool compares the whole message. What comes after the table, such as `linked_words`, is not reached.

| Control | Change | Answers that change |
| --- | --- | --- |
| `lane` | Both shifts are by 16 | **1: returns with slot 1 at 0x19 and slot 2 at 0x1b.** 2: slot 1 keeps 0x19, slot 2 is off. 3: slot 1 stays off, slot 2 has 0x1d. **4: returns**, slot 2 has 0x1b. 5: fails as before, with slot 1 off and 0x1b in slot 2. 6: fails as before, with slot 1 off. 7: slot 1 keeps 0x19. 8: slot 1 stays off. In all of them the byte of slot 1 never changes |
| `early` | The byte is written before the address | Only the order, in 1, 3, 7 and 8: the new byte comes with the **old address**, and P after it |
| `blind` | The second branch is `bne t2, t2, fail` | 5 and 6 **return**. Slot 1 is on with an address that nobody asked for |
| `always` | The second branch is `beq t2, t2, fail` | 1, 2, 3 and 8 **fail**. This routine is too strict |

`lane` is the row's control. In run 1 its own comparison passes, because it reads the wrong lane too. The code cannot notice this, and only the theorem does. With `early` the final bytes and addresses are right, so only the order shows it.

The words of the routine and of each control ran in the pinned model at both bases before this specification was frozen. The answers come from these runs, which are no evidence.

## Checks

* `tools/proofs.py` links the two files, checks them and compiles the new proofs **after** those of K0. The four new controls and the clean trial have them. The controls of K0.11, K0.12 and K1.1 to K1.7 leave them out.
* **Assumptions.** The theorems about whole calls list 73 of the 83 functions that the model leaves undefined, as those of K0 do, and nothing else. Those about one instruction list a part of these, and pure lemmas none. The tool has the exact list for each. No other axiom, no admitted lemma.
* `tools/k1_verify.py` runs all trials of the stage. This step changes the proof tools. So the full run also needs `tools/proofs.py` with `--fresh`, which compiles every machine proof again, and `tools/k12_verify.py --phase proof`, which rechecks those of K0.5 to K0.12 in one file.
* **The proofs of K1 join that recheck at K1.12,** as [planned](harness.md#checkpoints) and as in the earlier checkpoints of this stage. K1.8 has the first theorems of K1 that use functions which the model leaves undefined. Until then two things stay open for them: which of these functions each finished theorem takes, and the check of the restated obligations. The recheck then needs the seven new files and the linked bytes, after the files of K0.10 and K1.7. All names are new, and the verifier compares them.
* **The count of kernel code** in the README comes from `kernel/README.md`. A test compares that list with the words of the linked file, and looks up each theorem.

## What stays open

* **The board.** What it stores, its grain, the number of entries, and whether a write acts on the next instruction. All [target checks](k02-profile.md#target-qualification-checklist) stay open.
* **What the slots allow together** is K1.9: priority, no match, and accesses across a boundary.
* **Whole switches,** a phase marker, scratch memory and unexpected exceptions inside the routine are K1.10 to K1.12.
* **Who calls it.** No boot code, no trap entry and no caller exists. Each entry condition above names the row that has to prove it.
* **Success with a lock** in some slot. The routine may work there, but claim 1 does not cover it. Claims 3 and 4 allow locks.
