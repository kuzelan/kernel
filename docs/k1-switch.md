# K1.10 · Install a whole PMP window

[Requirement](steps/01-memory.md) · [One slot](k1-slot.md) · [Whole windows](k1-window.md) · [Contract v0.5.1](contract.md)

## Claim

1. **Return and order.** Under the [entry conditions](#entry-conditions) at any admitted base, `switch_window` returns in 32 calls of the pinned model. It clears all 16 slots before writing any address. It installs and checks exactly the requested values. The resulting PMP state is supported again.
2. **The next role.** Under the same conditions, with `Fits f L` and the arguments for r, User PMP at return allows exactly [r's window](k1-window.md#the-window-of-a-role) in K1.9's scope. A check fails if it touches a byte r may not use that way, whoever could use it before.
3. **The check alone.** For any admitted base, start with `Masked` at offset 44. Any PMP contents are allowed if the read and branch pairs through the first difference, or all ten on a match, are present and fetchable. The check reaches offset 124 exactly when the configuration words equal `t0` and zero respectively and the eight addresses match `a0` to `a7`. Otherwise it reaches offset 128. Neither destination word is required.
4. **Failure.** Start with `Masked` at any of the ten branches and unequal operands. If the branch and the last instruction are aligned and fetchable in RAM, one call establishes `Stuck`. From there the hart stays in Machine mode at the last instruction for every number of further calls.
5. **Linked bytes.** At the lowest and highest bases the two files have the same 132 bytes. Placing them in memory supplies the words of the claims above.

## The routine

Use slots 0 to 7 in [`window_parts` order](k1-window.md#a-placement-for-k110). Slots 8 to 15 must be off at return. Expand i from 0 to 7, taking each read and branch together.

| Offset in bytes | Instruction | Effect |
| ---: | --- | --- |
| 0 | `csrrw zero, pmpcfg0, zero` | Clear slots 0 to 7 |
| 4 | `csrrw zero, pmpcfg2, zero` | Clear slots 8 to 15 |
| 8 + 4i | `csrrw zero, pmpaddr{i}, a{i}` | Set address i, even for an inactive slot |
| 40 | `csrrw zero, pmpcfg0, t0` | Install the eight bytes |
| 44 | `csrrs t2, pmpcfg0, zero` | Read slots 0 to 7 |
| 48 | `bne t2, t0, fail` | |
| 52 | `csrrs t2, pmpcfg2, zero` | Read slots 8 to 15 |
| 56 | `bne t2, zero, fail` | |
| 60 + 8i | `csrrs t2, pmpaddr{i}, zero` | Read address i |
| 64 + 8i | `bne t2, a{i}, fail` | |
| 124 | `jalr zero, 0(ra)` | Return |
| 128 | `fail: jal zero, fail` | Stay here |

Eight calls of [K1.8](k1-slot.md) can mix old and new entries. Eight address writes here remove any need to trust old addresses or install them separately at boot. Runs 5 and 6 show why the upper word needs clearing and checking.

| Register | At entry | At return |
| --- | --- | --- |
| `a0` to `a7` (x10 to x17) | Encoded address values in slot order | The same |
| `t0` (x5) | All eight bytes, slot 0 in the low byte | The same |
| `ra` (x1) | A 64-bit return address, a multiple of four | The same |
| `t2` (x7) | Anything | May change |
| All other integer registers, including `t1` | Anything | The same |

## Entry conditions

Use [K1.8's state and clock](k1-slot.md#entry-conditions) and `held` from K0.12's `Registers.v`. Register 0 reads as zero. All calls allow arbitrary `clocked` writes before each instruction, even with interrupts pending. K0.10 gives the case of a tick under its counter premises.

| Condition | Who provides it |
| --- | --- |
| The 33 words in RAM at an admitted base | K2.5 and K7.1 for the final image |
| `Masked s b`, including the PC at the routine, Machine mode and MIE clear | K1.11 and K1.12 at the call, K2.6 at boot and K3.2 after a trap. The five platform conditions of K1.8 pass through K2.6 and K2.9 |
| `unlocked s`, no lock in slots 0 to 15 | K2.6 initially and K1.12 by induction |
| The registers above, `legal_config` for each byte and `value_kept` (below 2^54) for each address | K1.12, with the first window at K2.8 and the selected context at K3.5 |
| For the role claim, `Fits f L` and the exact arguments of `switch_role` | K2.3 checks fit and capacity for eight parts, K2.7 checks at boot. K1.12 supplies the values |

Any unlocked PMP state is supported, including TOR, unsettled neighbours, stale addresses and active upper slots. `unlocked_fetch` covers the fetches. Each `pmpWriteCfgReg` here replaces all eight lanes with legal bytes, so `stored_when_free` and `byte_settled` suffice. The last address write is to slot 7. Its locked TOR test looks at slot 8. There is no condition on entry 16.

```coq
Definition switch_words : list Z :=
  [0x3a001073; 0x3a201073; 0x3b051073; 0x3b159073; 0x3b261073; 0x3b369073; 0x3b471073; 0x3b579073;
   0x3b681073; 0x3b789073; 0x3a029073; 0x3a0023f3; 0x04539863; 0x3a2023f3; 0x04039463; 0x3b0023f3;
   0x04a39063; 0x3b1023f3; 0x02b39c63; 0x3b2023f3; 0x02c39863; 0x3b3023f3; 0x02d39463; 0x3b4023f3;
   0x02e39063; 0x3b5023f3; 0x00f39c63; 0x3b6023f3; 0x01039863; 0x3b7023f3; 0x01139463; 0x00008067; 0x0000006f].
Definition switch_word k := nth k switch_words 0.
Definition switch_base b := b mod 4 = 0 /\ 0x80000000 <= b /\ b + 132 <= 0x87e00000.
Definition switch_at mem b := switch_base b /\ forall k, (k < 33)%nat ->
  read_le32 mem (b + 4 * Z.of_nat k) = switch_word k.
Definition switch_ready mem s b ra := switch_at mem b /\ Masked s b /\ unlocked s /\
  held s 1 = Z_to_bv 64 ra /\ Word ra /\ ra mod 4 = 0.
Definition switch_args s c v := Packs (held s 5) c /\ forall i, 0 <= i < 8 -> held s (10 + i) = v i.
Theorem accepted_unlocked s asked : reads_as s asked -> unlocked s.
```

## Return and order

Number calls from zero. On success, call k fetches word k at b + 4k as its only bus operation. The [`Follows` relation](k1-slot.md#what-holds-at-the-return) records each write of a whole PMP vector, even if its value is unchanged.

| Call | PMP writes, in order |
| --- | --- |
| 0 | Eight configuration vectors, clearing one more slot each time from 0 to 7 |
| 1 | Eight more, clearing slots 8 to 15 in turn |
| 2 + i | One address vector with slots 0 to i replaced |
| 10 | Eight configuration vectors, filling slots 0 to 7 in turn |
| 11 to 31 | None. Ten read and branch pairs, then the return |

All 16 bytes are zero after call 1 and stay zero until call 10. All ten readbacks for comparison follow the last write and precede the return. [K1.8's reasons for no fence](k1-slot.md#order-and-synchronisation) apply. The specification leaves User permissions between calls open.

```coq
Fixpoint replace_slots {T} `{Inhabited T} (u : vec T 64) (f : Z -> T) (n : nat) : vec T 64 :=
  match n with O => u | S k => vec_update_dec (replace_slots u f k) (Z.of_nat k) (f (Z.of_nat k)) end.
Definition switch_writes s (c : Z -> mword 8) (v : Z -> mword 64) : list (list update) :=
  let clear n := replace_slots (register_lookup pmpcfg_n s) (fun _ => Z_to_bv 8 0) n in
  let zeroed n := put_reg pmpcfg_n (clear n) in
  [map zeroed (seq 1 8); map zeroed (seq 9 8)] ++
  map (fun n => [put_reg pmpaddr_n (replace_slots (register_lookup pmpaddr_n s) v n)]) (seq 1 8) ++
  [map (fun n => put_reg pmpcfg_n (replace_slots (clear 16%nat) c n)) (seq 1 8)] ++ List.repeat [] 21.
Definition switch_calls s b c v :=
  map (fun '(k, ws) => (b + 4 * Z.of_nat k, switch_word k, ws))
    (List.combine (seq 0 32) (switch_writes s c v)).
Definition switch_matches t c v :=
  (forall i, 0 <= i < 8 -> slot_byte t i = c i /\ slot_value t i = v i) /\
  (forall i, 8 <= i < 16 -> slot_byte t i = Z_to_bv 8 0).
Definition switch_changes := bookkept ++
  [R_bitvector_64 x7; R_vector_64_bitvector_8 pmpcfg_n; R_vector_64_bitvector_64 pmpaddr_n].
Definition switch_done mem clock index s b c v ra t :=
  Follows mem clock index s (switch_calls s b c v) ra t /\ Masked t ra /\ unlocked t /\
  switch_matches t c v /\ (forall i, 8 <= i < 64 -> slot_value t i = slot_value s i) /\
  (forall i, 16 <= i < 64 -> slot_byte t i = slot_byte s i) /\
  frame s t switch_changes.
Theorem switch_installs mem s b c v ra clock index :
  switch_ready mem s b ra -> switch_args s c v ->
  (forall i, 0 <= i < 8 -> legal_config (c i) = true /\ value_kept (v i)) ->
  (forall j, clocked (clock j)) ->
  (exists t, switch_done mem clock index s b c v ra t) /\
  forall n, (n < 32)%nat -> exists u,
    Follows mem clock index s (firstn n (switch_calls s b c v)) (b + 4 * Z.of_nat n) u /\
    frame s u switch_changes.
```

`bookkept` allows PC, nextPC, `mip`, `minstret`, `minstret_increment`, `written_event_index`, `mcycle` and `mtime` to change. The routine needs no stack or data. Memory stays unchanged. Returning means reaching `ra`, with no fetch required there.

## The role

With `Fits f L`, `fixed_slots` gives every role the same addresses, so take A's vector. Each of the eight bytes is `config_for r p`, independent of L. `encode_exact` supplies `value_kept`. All nine pairs are covered, including a switch to the same role. Neither the outgoing role nor its layout is a premise.

```coq
Definition switch_bytes L r i := vec_access_dec (fst (slot_vectors (role_entries L r))) i.
Definition switch_values L i := vec_access_dec (snd (slot_vectors (role_entries L RoleA))) i.
Theorem switch_role f L r mem s b ra clock index :
  Fits f L -> switch_ready mem s b ra -> switch_args s (switch_bytes L r) (switch_values L) ->
  (forall j, clocked (clock j)) -> exists t,
    switch_done mem clock index s b (switch_bytes L r) (switch_values L) ra t /\
    window_of r L (window_settings L r) /\ reads_as t (window_settings L r) /\
    forall p width op j, 1 <= width <= 4096 -> (j < Z.to_N width)%N ->
      ~ may_use L r op (address_value p + j) ->
      result_in t (pmpCheck p width (access_of op) User) = Some (inl (Some (fault_for op))).
```

Apply `window_exact` directly with `Fits` and the two window facts. Together with `window_bytes` it gives the last clause for a data load, data store or fetch of 1 to 4096 bytes. **The caller must supply the role's word.** Asking for the store as well as A's parts is legal for `switch_installs`. In run 10 the routine returns and the User PMP read probe at the store passes.

## The check and failure

Start at the first readback. Only the pairs that run need to be present and fetchable. If the first comparison fails, these are just the words at offsets 44 and 48. On a match they are words 11 to 30. Neither destination word is required or fetched. `pmpReadCfgReg` packs all eight lanes. At the profile's four-byte grain `address_read` gives the stored address even when off. [K1.7](k1-encoding.md#all-16-entries) ignores such addresses. On a coarser grain they can read differently and this stricter check can fail.

```coq
Definition switch_tests s :=
  eq_vec (packed_bytes s 0) (held s 5) :: eq_vec (packed_bytes s 1) (held s 0) ::
  map (fun i => eq_vec (slot_value s i) (held s (10 + i))) [0; 1; 2; 3; 4; 5; 6; 7].
Fixpoint pairs_read (xs : list bool) : nat :=
  match xs with [] => O | true :: ys => S (pairs_read ys) | false :: _ => 1%nat end.
Theorem switch_test_exact s c v : switch_args s c v ->
  (forallb id (switch_tests s) = true <-> switch_matches s c v).
Theorem switch_locked s c i : Packs (held s 5) c -> (forall j, 0 <= j < 8 -> legal_config (c j) = true) ->
  0 <= i < 16 -> pmpLocked (slot_byte s i) = true -> forallb id (switch_tests s) = false.
Theorem switch_check mem s b clock index :
  switch_base b -> Masked s (b + 44) ->
  (forall k, (11 <= k < 11 + 2 * pairs_read (switch_tests s))%nat ->
    read_le32 mem (b + 4 * Z.of_nat k) = switch_word k /\ may_fetch s (b + 4 * Z.of_nat k)) ->
  (forall j, clocked (clock j)) ->
  let xs := switch_tests s in
  let calls := map (fun k => (b + 4 * Z.of_nat k, switch_word k, ([] : list update))) (seq 11 (2 * pairs_read xs)) in
  exists t, Follows mem clock index s calls (if forallb id xs then b + 124 else b + 128) t /\
    frame s t (bookkept ++ [R_bitvector_64 x7]).
```

Any lock in slots 0 to 15 rules out a match for legal bytes. For a branch, o is its byte offset and rs the number of its second register. No earlier call or other code is required.

```coq
Theorem switch_branch mem s b o rs clock index :
  In (o, rs) [(48,5); (56,0); (64,10); (72,11); (80,12); (88,13); (96,14); (104,15); (112,16); (120,17)] ->
  held s 7 <> held s rs -> Masked s (b + o) -> InRam (b + o) -> InRam (b + 128) ->
  let w := switch_word (Z.to_nat (o / 4)) in
  read_le32 mem (b + o) = w -> read_le32 mem (b + 128) = 0x6f ->
  may_fetch s (b + o) -> may_fetch s (b + 128) -> (forall j, clocked (clock j)) ->
  exists t, Follows mem clock index s [(b + o, w, [])] (b + 128) t /\ Stuck mem t (b + 128) /\ frame s t bookkept.
```

**K1.11 can wrap the routine.** Set a marker in private memory before the call and clear it after the only return, which follows the last comparison. At every prefix before return, K1.11 needs the frame in `switch_installs`. It preserves `mtvec`, the scratch register `mscratch` and every other register outside `switch_changes`. `follows_last` gives `Masked` there. The same frame and `Masked` hold at return. Memory stays unchanged. Under `switch_branch` and [`stays_stuck`](k1-slot.md#failure), a marker set at the branch stays set and PMP stays as it was. The target may be partly or wholly on. There is no cleanup. Scratch access and unexpected exceptions, including a lock denying the last fetch, stay with K1.11.

## Placement

Admit every multiple of four from 0x80000000 to 0x87dfff7c inclusive. Only these two ends have linked files. Use [K1.8's extractor and placement check](k1-slot.md#placement) and import `file_placed` and `file_alone`.

```coq
Definition linked_switches := [(switch_linked_entry, switch_linked_bytes); (switch_high_entry, switch_high_bytes)].
Theorem switch_linked : switch_linked_entry = 0x80000000 /\ switch_high_entry = 0x87dfff7c /\
  switch_linked_bytes = switch_high_bytes /\ length switch_linked_bytes = 132%nat /\
  forall b bytes mem, In (b, bytes) linked_switches -> file_placed mem b bytes -> switch_at mem b.
```

## Runs and controls

Use `adjacent_layout` and [K1.9's eight starts](k1-window.md#a-placement-for-k110). Start from `witness_regs false false` with PC = b and `ra` = b + 256. The timer is due. Set `mie` to zero except in run 1. Use `holding` with unspecified entries zero. A, B and S denote `role_entries` in slots 0 to 7. Pass the target's bytes and all eight addresses unless noted. Run `try_step index false` with `serve_run` for indices 0 to 31, without clock writes, on `file_alone` at both bases.

Record `Some (PC − b, match, views)`. Match is the final `readback_matches` for the target's `window_settings`. Take one view at entry and after each call, dropping consecutive duplicates. Each digit gives User `pmp_answer` at one start in slot order. Add 1 for a permitted eight-byte read, 2 for an eight-byte write and 4 for a four-byte fetch. A refusal must give the right fault. Use 9 for any unexpected answer. Store each view as one decimal integer, shown here with leading zeros.

| Run | From and request | PC − b | Match | Views |
| ---: | --- | ---: | --- | --- |
| 1 | S → A, `mie` = 0x80 | 256 | true | `00005311 00000000 53000000` |
| 2 | A → A | 256 | true | `53000000 00000000 53000000` |
| 3 | All zeros → S | 256 | true | `00000000 00005311` |
| 4 | A → B, old slot 3 off with A's data address 0x200045ff | 256 | true | `53000000 00000000 00530000` |
| 5 | S in slots 8 to 15 only → A | 256 | true | `00005311 00000000 53000000` |
| 6 | S plus slot 12 (0x80, 0) → A | 128 | false | `00005311 00000000 53000000` |
| 7 | S's slots 0 to 2 plus slot 3 (0x9b, 0x200045ff) → B | 128 | false | `03000000 03500000` |
| 8 | S → A, add 2^54 to `a5` | 128 | true | `00005311 00000000 53000000` |
| 9 | S → A, `t0` = 0x1a1d (write without read in slot 1) | 128 | false | `00005311 00000000 50000000` |
| 10 | S → A, add 0x19 in byte 6 of `t0` | 256 | false | `00005311 00000000 53000010` |

Prove that run 1 meets the premises of `switch_role` at both bases with `adjacent_fit`. In 6 a lock on an inactive slot suffices for failure. In 7 the User PMP write probe at A's data still passes at failure. In 8 the address write drops bit 54 in an inactive slot and only the address comparison catches it.

Change only the indicated assembly in a disposable copy. Offsets refer to the original. Link again. At both bases require exactly these changes to the table. A field left out stays the same.

| Control | Change | Changed answers |
| --- | --- | --- |
| `retained` | At 0 and 40 change `csrrw` to `csrrs`. At 48 use `bne t2, t2, fail` | 1, 6, 8, 10 give `00005311 53005311`. Match becomes false in 1 and 8. 2 gives `53000000`. 4 gives false and `53000000 53530000`. 9 gives 256 and `00005311 50005311` |
| `stale` | At 20 use `csrrs zero, pmpaddr3, zero` and at 88 `bne t2, t2, fail` | 4 gives false and `53000000 00000000 03500000` |
| `upper` | At 4 use `csrrs zero, pmpcfg2, zero` and at 56 `bne t2, t2, fail` | 5 gives false and `00005311 53005311`. 6 gives 256 |
| `bytesfirst` | Move the write at 40 just before the write at 8 | 3 gives `00000000 00005000 00005300 00005310 00005311`. 4 gives `53000000 00000000 03500000 00530000`. 5 gives `00005311 00000000 50000000 53000000` |
| `rejectfirst` | At 48 use `beq t2, t2, fail` | 1 to 5 and 10 give 128 |

**`retained` is the row's control.** In 1 the probes at the store and S's three other parts give the same answers at return as at entry. In the original routine both writes to `pmpcfg0` cover all eight bytes. Skipping the clear and setting bits keeps all four parts. Isolating the store by this method needs a mask. With the original comparison it would stop at 128, by `switch_check`. In 2 only the missing interval with all slots off shows the change.

In run 4 with `stale`, the User PMP write probe at return passes at A's data and fails at B's. With `bytesfirst` the User PMP write probe at A's data passes for a while. No instruction of B runs there. The final PC, match and last view are the same as in the original run.

## Files and checks

* `kernel/switch.s` exports `switch_window`. Give all 33 instructions a row and theorem in `kernel/README.md`. Check the words and names and use `./dev coverage`. Nothing calls `slot.s`.
* After K1.8 in `proof/k1`, import the earlier results. Generalise `in_place`, `follow_word`, `does_put_address`, `does_compare`, `lane_writes`, `bytes_written` and `follow_lanes` once in `PmpCalls.v`.
* Put the words, their instructions and encodings, `switch_base` and `switch_at` in `SwitchCode.v`. Put `switch_args`, `switch_matches`, the tests, the check and the branches in `SwitchCheck.v`.
* Put the installation from `switch_ready` to `switch_installs` in `Switch.v`. Put `accepted_unlocked`, the role theorem and its consequences in `SwitchRole.v`.
* Generate `SwitchFiles.v` with the four `switch_` names above. Put `switch_answers` alone with its runs in `SwitchRuns.v` before `SwitchPlaced.v` for the linked words and witness. Each control changes the linked input and must reach `switch_answers`. Require exit 1 at `reflexivity` in `Proof. vm_compute. reflexivity. Qed.` and the entire predicted message via `only_table`. Restore and compare all proofs.
* In `tools/k1_image.py` use one record per routine. Reuse pinned `slot.ld` with `-e switch_window`. In the K1 part of the generated Lean input change 52 to 132 bytes, the probe length from 54 to 134, high offset 4044 to 3964, high base and probe start to 0x87dfff7c and 0x87dfff7b. Check each count before inserting the files. Keep the existing transcript and assumption checks.
* Extend `tools/k1_slot.py` and `tools/k1_verify.py` for the K12 import, names, pins, controls and restoration. Pin the specification and new sources. Check the names early. Expect K1.8's 73 model functions for whole calls and the runs, 72 without `valid_reservation` for `execute` lemmas and none for pure results, encodings, placement and the entry witness. Audit each list. Allow nothing else.
* This changes shared proof tools. At the checkpoint include `tools/proofs.py` with `--fresh` and `tools/k12_verify.py --phase proof` for K0. At K1.12 add the new files and linked inputs after K0.12, K1.8 and K1.9 in the [one-file recheck](harness.md#checkpoints). The restated obligations and the functions each finished theorem takes remain open until then.

## What stays open

No theorem covers the first eleven calls from a state with a lock in slots 0 to 15, or with arguments that are not legal or that a write does not keep. K1.12 must settle which code encodes the arguments and whether to keep `slot.s`. The packed word depends only on the role. Switch histories, boot and release (K2.6 to K2.9), matching the restored frame and entering User (K3.4 and K3.5) and whole User instructions (K3.6) stay open. K4.5 must cost the 33 instructions by path, with 32 calls on success and a loop on failure. No hardware result or [target check](k02-profile.md#target-qualification-checklist) is claimed.
