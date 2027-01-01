# K1.11 and K1.12 · Commit a PMP window or stay in Machine mode

[Requirements](steps/01-memory.md) · [Install a window](k1-switch.md) · [Contract v0.5.1](contract.md)

## Claim

* **K1.11.** Under the [entry conditions](#one-switch), the wrapper returns for 1 (A), 2 (B) or 3 (S) with the checked window and its number in `mscratch`. For any other 64-bit number it reaches `stop` with both PMP registers unchanged after every call. Every prefix stays in Machine mode with MIE clear. From the fifth boundary on, an injected exception leads to a loop, even at the return address.
* **K1.12.** In any [finite history](#histories), each valid number served without an exception commits. A wrong number or injection ends the history in containment. No further call leaves the two loops or enters User. Reset is outside this model.

## The routine

`commit_window` takes the number in `t0`, the eight [encoded addresses](k1-switch.md#the-role) in `a0` to `a7` and an aligned return address in `ra`. It needs no stack or data. Offsets are bytes from b. The last 33 words are [K1.10](k1-switch.md#the-routine) unchanged.

| Offset | Instructions in order |
| ---: | --- |
| 0 | `csrrw zero, mscratch, zero` |
| 4 | `auipc t1, 0`, `addi t1, t1, 80`, `csrrw zero, mtvec, t1` |
| 16 | `addi t1, ra, 0` |
| 20 | `lui t2, 2`, `addi t2, t2, -1251`, `addi t3, zero, 1`, `beq t0, t3, go` |
| 36 | `slli t2, t2, 16`, `addi t3, zero, 2`, `beq t0, t3, go` |
| 48 | `lui t2, 0x19192`, `addi t2, t2, -1251`, `slli t2, t2, 32`, `addi t3, zero, 3`, `bne t0, t3, stop` |
| 68 | `go: addi t0, t2, 0`, `jal ra, .Lswitch` |
| 76 | `csrrw zero, mscratch, t3`, `jalr zero, 0(t1)` |
| 84 | `stop: jal zero, stop` |
| 88 | `.Lswitch:` at `switch_window`. Its failure jump is at 216 |

The words passed to `switch_window` are 0x1b1d, 0x1b1d0000 and 0x19191b1d00000000 respectively. Check them against `switch_bytes`. The write at 76 commits, after all ten comparisons. The [ordering and reasons for no fence](k1-slot.md#order-and-synchronisation) still apply.

Admit every multiple of four from 0x80000000 to 0x87dfff24 inclusive. Link at both ends. Require the same 220 bytes there.

```coq
Definition commit_words : list Z :=
  [0x34001073; 0x00000317; 0x05030313; 0x30531073; 0x00008313; 0x000023b7; 0xb1d38393; 0x00100e13;
   0x03c28263; 0x01039393; 0x00200e13; 0x01c28c63; 0x191923b7; 0xb1d38393; 0x02039393; 0x00300e13;
   0x01c29a63; 0x00038293; 0x010000ef; 0x340e1073; 0x00030067; 0x0000006f] ++ switch_words.
Definition commit_at mem b := b mod 4 = 0 /\ 0x80000000 <= b /\ b + 220 <= 0x87e00000 /\
  forall k, (k < 55)%nat -> read_le32 mem (b + 4 * Z.of_nat k) = nth k commit_words 0.
Definition linked_commits := [(commit_linked_entry, commit_linked_bytes); (commit_high_entry, commit_high_bytes)].
Theorem commit_linked : commit_linked_entry = 0x80000000 /\ commit_high_entry = 0x87dfff24 /\
  commit_linked_bytes = commit_high_bytes /\ length commit_linked_bytes = 220%nat /\
  forall b bytes mem, In (b, bytes) linked_commits -> file_placed mem b bytes -> commit_at mem b.
```

## Calls and exceptions

Count **n completed calls**. At entry n = 0, the first boundary. Use [K1.8's clock and state](k1-slot.md#entry-conditions). Each call must finish with `false`. A missing result fails the claim.

```coq
Fixpoint commit_after mem (clock : Z -> list update) i s n : option regstate :=
  match n with
  | O => Some s
  | S k => match serve_run mem (updated (clock i) s) (try_step i false) with
    | Some (false, t, _) => commit_after mem clock (i + 1) t k
    | _ => None end
  end.
Lemma follows_after : forall mem clock i s calls a t,
  Follows mem clock i s calls a t -> commit_after mem clock i s (length calls) = Some t.
Definition commit_inject mem s e :=
  match serve_run mem s (after_active (Step_Fetch_Failure e)) with
  | Some (false, t, _) => Some t | _ => None end.
Definition commit_pmp s t := register_lookup pmpcfg_n t = register_lookup pmpcfg_n s /\
  register_lookup pmpaddr_n t = register_lookup pmpaddr_n s.
Definition commit_kept s t := commit_pmp s t /\ register_lookup mscratch t = register_lookup mscratch s.
Lemma commit_private : forall p access, p <> Machine ->
  check_CSR (Z_to_bv 12 0x340) p access = returnM false.
Theorem machine_exception : forall mem s a v e, Masked s a -> InRam v -> register_lookup mtvec s = Z_to_bv 64 v ->
  exists t, commit_inject mem s e = Some t /\ Masked t v /\ register_lookup mtvec t = Z_to_bv 64 v /\ commit_kept s t.
```

`after_active` is the continuation of `try_step` in [Trap.v](../proof/k06/Trap.v). This arm runs `handle_exception e` for any `ExceptionContext`, then `tick_pc` and the rest of the active hart's postlude without retirement. Injection adds no clock write, fetch or interrupt decision. The interrupted PC need not be in RAM.

No such exception occurs on the ordinary path. Inject only at boundaries. At n = 0 to 3 the old vector and PMP registers are unchanged. Containment of these four injections belongs to the caller. The marker starts with the caller's value and is zero from n = 1 until commit.

The model's CSR check refuses access to `mscratch` outside Machine mode. The marker records completion. Containment relies on the new vector, masked interrupts and the loop conditions below.

## Containment

```coq
Definition commit_loop mem s a := InRam a /\ (may_fetch s a -> read_le32 mem a = 0x6f).
Definition commit_guard mem s b :=
  commit_loop mem s (b + 84) /\ register_lookup mtvec s = Z_to_bv 64 (b + 84).
Definition Contained mem s b :=
  commit_guard mem s b /\ (Masked s (b + 84) \/ (Masked s (b + 216) /\ commit_loop mem s (b + 216))).
Definition fetch_denied s a :=
  result_in s (pmpCheck (Physaddr (Z_to_bv 64 a)) 4 (InstructionFetch tt) Machine) =
    Some (inl (Some (E_Fetch_Access_Fault tt))).
Lemma fetch_cases : forall s a, InRam a -> may_fetch s a \/ fetch_denied s a.
Definition commit_stays mem s b := forall clock i n, (forall j, clocked (clock j)) ->
  exists t, commit_after mem clock i s n = Some t /\ Contained mem t b /\ commit_kept s t /\
  let j := i + Z.of_nat n in exists a u es, (a = b + 84 \/ a = b + 216) /\ Masked t a /\
    serve_run mem (updated (clock j) t) (try_step j false) = Some (false, u, es) /\
    ((may_fetch t a /\ buses es = [bus_event a (Z_to_bv 32 0x6f)] /\ Masked u a) \/
     (fetch_denied t a /\ buses es = [] /\ Masked u (b + 84))).
Definition commit_branch mem s b o :=
  InRam (b + o) /\
  (may_fetch s (b + o) -> read_le32 mem (b + o) = nth (Z.to_nat (o / 4)) commit_words 0 /\
    (o <> 64 -> commit_loop mem s (b + 216))) /\
  ((o = 64 /\ held s 5 <> held s 28) \/
   exists r, In (o,r) [(136,5); (144,0); (152,10); (160,11); (168,12); (176,13);
                       (184,14); (192,15); (200,16); (208,17)] /\ held s 7 <> held s r).
Theorem containment_required : forall mem s b, commit_guard mem s b ->
  (Contained mem s b -> commit_stays mem s b) /\
  (forall a e, Masked s a -> exists t, commit_inject mem s e = Some t /\
    Contained mem t b /\ Masked t (b + 84) /\ commit_kept s t) /\
  forall clock i, (forall j, clocked (clock j)) ->
    (forall a, Masked s a -> InRam a -> fetch_denied s a ->
      exists t es, serve_run mem (updated (clock i) s) (try_step i false) = Some (false,t,es) /\
        buses es = [] /\ Contained mem t b /\ Masked t (b + 84) /\ commit_kept s t) /\
    forall o, Masked s (b + o) -> commit_branch mem s b o ->
      exists t, commit_after mem clock i s 1 = Some t /\ Contained mem t b /\ commit_kept s t.
```

Only fetchable sites need their words. Require `commit_loop` at 216 only when starting there or fetching a branch to it. A denied fetch takes the hart to 84 without a bus access. If 84 is denied too, each call traps there again.

## One switch

| Entry condition | Who supplies it |
| --- | --- |
| `Fits f L` and capacity for eight parts | K2.3 on the host and K2.7 at boot |
| All 55 words in RAM at an admitted base | K2.5 and K7.1 with faithful loading. K3.5 must preserve the code |
| `Masked s b` | K2.6 initially, K3.2 after a trap and K3.5 at the call. The [five platform conditions](k1-slot.md#entry-conditions) pass through K2.6 and K2.9 |
| `unlocked s` | K2.6 initially, then K1.12 by induction |
| Number, eight addresses and aligned return address | K2.7 and K2.8 for the first active role, K3.5 thereafter. The number can be wrong |
| Only `clocked` writes between calls | K2.9 and K3.9 when composing with the clock. The index and pending interrupts are free |

```coq
Definition commit_entry L mem s b ra x :=
  commit_at mem b /\ Masked s b /\ held s 1 = Z_to_bv 64 ra /\ Word ra /\ ra mod 4 = 0 /\
  held s 5 = x /\ forall i, 0 <= i < 8 -> held s (10 + i) = switch_values L i.
Definition commit_role (x : bv 64) :=
  match bv_unsigned x with 1 => Some RoleA | 2 => Some RoleB | 3 => Some RoleS | _ => None end.
Definition commit_count x :=
  match commit_role x with Some RoleA => 45 | Some RoleB => 48 | Some RoleS => 53 | None => 17 end%nat.
Definition commit_changes := switch_changes ++
  [R_bitvector_64 x1; R_bitvector_64 x5; R_bitvector_64 x6; R_bitvector_64 x28;
   R_bitvector_64 mscratch; R_bitvector_64 mtvec].
Definition commit_window_ok L r x t :=
  register_lookup mscratch t = x /\ window_of r L (window_settings L r) /\
  reads_as t (window_settings L r) /\ switch_matches t (switch_bytes L r) (switch_values L).
Definition commit_prefix L s b x n t :=
  frame s t commit_changes /\
  (exists a, Masked t a /\ ((n < commit_count x)%nat -> InRam a /\ b <= a < b + 220)) /\
  (if (n <? 4)%nat then register_lookup mtvec t = register_lookup mtvec s
   else register_lookup mtvec t = Z_to_bv 64 (b + 84)) /\
  ((n <= 4)%nat \/ commit_role x = None -> commit_pmp s t) /\
  match n with
  | O => register_lookup mscratch t = register_lookup mscratch s
  | S _ => match commit_role x with
    | Some r => if (S n <? commit_count x)%nat then register_lookup mscratch t = Z_to_bv 64 0
                else commit_window_ok L r x t
    | None => register_lookup mscratch t = Z_to_bv 64 0 end
  end.
Definition commit_until L mem clock i s b x k :=
  forall n, (n <= k)%nat -> exists t, commit_after mem clock i s n = Some t /\ commit_prefix L s b x n t.
Theorem switch_required : forall f L mem clock i s b ra x,
  Fits f L -> commit_entry L mem s b ra x -> unlocked s -> (forall j, clocked (clock j)) ->
  commit_until L mem clock i s b x (commit_count x) /\
  exists t, commit_after mem clock i s (commit_count x) = Some t /\
    match commit_role x with
    | Some r => Masked t ra /\ commit_window_ok L r x t
    | None => Contained mem t b /\ Masked t (b + 84) /\ commit_pmp s t /\ register_lookup mscratch t = Z_to_bv 64 0
    end.
```

On success the 32 calls of `switch_installs` start at n = 11, 14 or 19. The last two calls commit and return. At both resulting boundaries, `window_exact` and `window_bytes` give [K1.9's User PMP decisions](k1-window.md#the-window-of-a-role). The last call sets PC to the original `ra`, which may be inside the routine. The return claim ends before the next fetch.

## Histories

The number and the optional injection are inputs. A boundary must exist on the ordinary path. For a wrong number the last one is n = 17 at `stop`. An injection at the return address counts as failure before handoff, even though the marker already records a complete window.

```coq
Definition commit_request := (bv 64 * option (nat * ExceptionContext))%type.
Definition commit_boundary (q : commit_request) :=
  match q with (x, Some (n,_)) => (4 <= n <= commit_count x)%nat | _ => True end.
Fixpoint commit_history L prev (qs : list commit_request) : Prop :=
  match qs with
  | [] => True
  | (x,inj) :: rest => forall mem clock i s b ra,
    commit_pmp prev s -> commit_entry L mem s b ra x -> (forall j, clocked (clock j)) ->
    let k := match inj with Some (n,_) => n | None => commit_count x end in
    commit_until L mem clock i s b x k /\
    exists u, commit_after mem clock i s k = Some u /\
      match inj, commit_role x with
      | None, Some r => Masked u ra /\ commit_window_ok L r x u /\ commit_history L u rest
      | None, None => Contained mem u b /\ commit_pmp s u /\ register_lookup mscratch u = Z_to_bv 64 0 /\
                      commit_stays mem u b
      | Some (_,e), _ => exists t, commit_inject mem u e = Some t /\ Masked t (b + 84) /\
                          commit_kept u t /\ Contained mem t b /\ commit_stays mem t b
      end
  end.
Theorem histories_required : forall f L prev qs, Fits f L -> unlocked prev ->
  Forall commit_boundary qs -> commit_history L prev qs.
```

Take the first start for `prev`. Between switches [K3.5 and K3.9](steps/03-execution.md) must preserve both full PMP vectors and supply the entry conditions again. The induction uses only the lock bits of slots 0 to 15 to carry `unlocked` from `accepted_unlocked`. Keep L and f fixed. Each switch admits any clock, index and memory meeting the premises. After failure `commit_stays` covers all further calls and the suffix is unserved.

## Runs

Use both linked bases. Add just `mret` (0x30200073) at the old vector 0x80200000 to `file_alone`. Start with [K1.10's](k1-switch.md#runs-and-controls) `switch_start b l x 0 0x80` with entries l and number x. Set `mtvec` to the old vector. The timer is due. Use no clock writes. Count indices from 0 in each switch. Record `Some (PC − b, mscratch, safe, views)`. Require `Some (false, t, es)` throughout. Check Machine mode and MIE clear at entry, after each call and after injection. Their conjunction `safe` is true in every answer below, including the controls.

Take `switch_view` at the same points, dropping consecutive duplicates. Each digit probes one part in slot order (read 1, write 2, fetch 4, wrong answer 9). Write `PC/marker/views` with O = 00000000, A = 53000000, B = 00530000, S = 00005311, U = 53005311 and T = 53535311.

**K1.11.** Start with S in slots 0 to 7, marker 3 and request A. Run 45 calls. Separately inject after each n from 0 to 45. Use `E_Hardware_Error tt`, value 0x1234, GVA false, offset 0, all optional fields absent. Require one bus event on the next call, index n. At the old vector require `mret` to restore the interrupted PC, record resume and run the remaining 45 − n calls. At 84 record no resume and stop after the jump. Any other vector fails the run.

| Run | Resume | Answer |
| --- | --- | --- |
| Ordinary | | `256/1/SOA` |
| n = 0 to 3 | yes | `256/1/SOA` |
| n = 4 to 11 | no | `84/0/S` |
| n = 12 to 21 | no | `84/0/SO` |
| n = 22 to 43 | no | `84/0/SOA` |
| n = 44 to 45 | no | `84/1/SOA` |
| Lock 88, no injection, 15 calls | | `84/0/S` |

The last readback at 204 lies between n = 40 and 41. A lock at d sets slot 15 to (0x91, (b + d) / 4), denying the fetch. The locked run tests local failure outside the entry conditions.

Start separately at each branch, without running its predecessors. Use S, marker 0, `mtvec` = b + 84, `t0` = 7, `t3` = 3 and `t2` all ones. Run three calls. Append their three bus counts from `length (buses es)`.

| Start | Lock | Answer | Counts |
| --- | --- | --- | --- |
| 64 | | `84/0/S` | 111 |
| 136 to 208 by 8 | | `216/0/S` | 111 |
| 136 | 136 | `84/0/S` | 011 |
| 136 | 216 | `84/0/S` | 101 |
| 84 | 84 | `84/0/S` | 000 |

**K1.12.** Start each history with all entries and the marker zero. Before each request set only PC to b, `ra` to b + 256, `t0` to the number and `mtvec` to the old vector. Keep everything else. Allow 45, 48 and 53 calls for A, B and S. Run wrong numbers for 53 calls too, including 36 at the loop. Inject as above using the request's count. Continue the list only at PC = b + 256.

| History | Requests | Answers in order |
| --- | --- | --- |
| H1 | A S B A A | `256/1/OA 256/3/AOS 256/2/SOB 256/1/BOA 256/1/AOA` |
| H2 | A 7 B | `256/1/OA 84/0/A` |
| H3 | A S (inject at n = 20) B | `256/1/OA 84/0/AO` |
| H4 | A (2^32 + 1) | `256/1/OA 84/0/A` |

## Controls

Change only the indicated words in a disposable build of this image. Link again. Require exactly these changes at both bases. Every omitted field stays the same. Changes to the S → A views below apply to the ordinary run and all injections.

| Name | Change | Changed answers |
| --- | --- | --- |
| `unmarked` | At 0 use `csrrs zero, mscratch, zero` | Marker 3 at n = 4 to 43 and with lock 88. Last marker 1 in H2, H3 and H4 |
| `oldvec` | At 12 use `csrrs zero, mtvec, zero` | n = 4 to 45 resume with `256/1/SOA`. Lock 88 ends at 88. H3 gives the first three answers of H1 |
| `markfirst` | Exchange 72 and 76, adjusting the jump to 0x00c000ef | Marker 1 at n = 11 to 43 and with lock 88. Views S at 12 and SO at 22. H3 ends in `84/3/A` |
| `anyrole` | At 64 use `bne t3, t3, stop` | Start 64 ends at 88. H2 and H4 give the first three and first two answers of H1 respectively |
| `noclear` | At 88 use `csrrs zero, pmpcfg0, zero` | SO becomes S, SOA becomes SA. H1 views become OA, AS, SB, BA, A. H3 ends in `84/0/A` |
| `accrue` | As `noclear`, plus `csrrs zero, pmpcfg0, t0` at 128 and `bne t2, t2, fail` at 136 | SO becomes S, SOA becomes SU. Start 136 ends at 148 without a lock. With lock 216 it ends at 216 with counts 111. H1 views become OA, AU, UT, T, T. H3 ends in `84/0/A` |

**`accrue` is K1.12's control.** A ends with all three roles' rights at the probes. With lock 216, the second comparison sees the upper lock and branches on the third call. In `noclear` only the interval with all slots off disappears. The final write still replaces all eight bytes.

## Files and checks

In `proof/k1` after [K1.10](k1-switch.md#files-and-checks), use `commit_call` for writes to `ra`, `t3`, `mscratch` and `mtvec` that preserve `Masked` before the PC advances, with `nextPC` available for the link address.

* `CommitCode.v` uses `pmp_in_place` and `switch_encodes` to derive placement and `switch_at` at b + 88.
* `CommitSteps.v` relates `commit_after` to `Follows`. Share `samples_timer`, `counts_or_not` and `result_serves` up to `run_hart_active` with denied fetches. For retirement use `masked_acts`, `after_retiring`, `updated_alike` and `masked_kept`.
* `MachineException.v` uses `direct_vector` and `after_active`. `DeniedFetch.v` uses `no_partial`, `later_unused`, `nothing_taken` and `fetchable`. In `Containment.v` split on `fetch_cases`. Use `fetch_same` to preserve loop premises, `stays_stuck` for a permitted jump, `switch_bne` for ten branches and `pmp_compare` at 64.
* `CommitInstructions.v` checks scratch access and instruction effects with `pmp_write_csr`, `aligned_bits` and `pmp_source`. `CommitStart.v` reaches the call or stop using `unlocked_fetch` and `pmp_follow_word`. Check the constants by `fixed_slots` and `eight_packed`.
* `Commit.v` joins the paths with `switch_role` at return and `switch_installs` with `follows_last` at earlier prefixes. `Histories.v` uses `accepted_unlocked` and induction.
* Fix `CommitObligations.v` as in [Matched.v](../proof/k12/Matched.v). State `containment_required`, `switch_required` and `histories_required` in full as above. Prove each by `exact` or a few lines. Pin their definitions. Restate all three in the one-file recheck with K1 proofs and linked inputs after K0. Compare each finished theorem's functions with its direct report.
* Generate `CommitFiles.v`. In `CommitSamples.v` reuse `switch_start` and `switch_view`. Keep `commit_answers` in `CommitRuns.v` and `history_answers` in `HistoryRuns.v` independent. In `CommitPlaced.v` prove `commit_linked` and the ordinary S → A premises at both bases using `alone_placed`, disjointness of the old handler and `adjacent_fit`.

Export `commit_window` in `kernel/commit.s`. Put `.Lswitch:` immediately before `.include "switch.s"`. Assemble one object in the new image directory. Use `slot.ld` with `-e commit_window`. Add the 22 instructions and their theorems to `kernel/README.md` and check `./dev coverage`.

In `tools/k1_image.py` reuse `Routine` and the existing 33 words. Code offset and file size are 64/784 for `commit.o`, 4096/4528 for `linked.elf` and 3876/4312 for `high.elf`. Use K1.10's counted Lean edits with length 220, probe length 222, high offset 3876, base 0x87dfff24 and probe start 0x87dfff23. Keep the extractor, transcript and assumption checks. Derive `accrue` from K1.10's three `retained` edits by adding 22 to each word index. Change only this build's private copy of `switch.s`.

Extend `tools/k1_slot.py` and `tools/k1_verify.py` with names, pins and controls. Each change must reach both tables and fail only there. Build through the second rejection. Require exit 1 at `reflexivity` in `Proof. vm_compute. reflexivity. Qed.` and the full predicted messages with `only_table`. Restore and compare all proofs. Include the [checkpoint rechecks](harness.md#checkpoints) for shared tools.

Expect [K1.10's 73 functions](../evidence/K1.10.md) for whole calls, prefixes, containment, histories, tables and the three obligations. Expect 72 without `valid_reservation` for `execute`, only `plat_term_write` for `fetch` alone, and none for pure results, encodings, placement, entry, the PMP decision, CSR privacy and `machine_exception`. Audit each list.

## What stays open

K2.6 and K3.2 to K3.3 must contain Machine exceptions at the old vector. At n = 1 to 3 its handler receives zero in `mscratch`, so K3.2 cannot rely on the scratch pointer there. K3.4 must check the marker and matching frame, install the private scratch pointer and set the vector before returning to User.

K2.8 and K2.9 own release and first handoff, including idle. Prefer encoding once into sealed data in K2.7 and loading the eight values in K3.5. Decide separately after K2 whether to retire `slot.s`.

K3.6 and K3.7 own whole User instructions and controls. K4.5 must cost each path. Failure loops are unbounded. The full switch requires an unlocked start. Faults outside the model's exceptions and hardware targets remain open.
