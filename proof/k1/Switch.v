(* K1.10. Clear both groups, set all eight addresses, install the low group, check and return. *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps.
From K09 Require Import Loads Access Program.
From K10 Require Import Handler.
From K12 Require Import Registers.
From K1 Require Import Representable Rights Slots Masked Unlocked Packed Code Routine Stuck.
From K1 Require Import PmpCalls SwitchCode SwitchCheck.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition switch_ready mem s b ra := switch_at mem b /\ Masked s b /\ unlocked s /\
  held s 1 = Z_to_bv 64 ra /\ Word ra /\ ra mod 4 = 0.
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
Definition switch_changes := bookkept ++
  [R_bitvector_64 x7; R_vector_64_bitvector_8 pmpcfg_n; R_vector_64_bitvector_64 pmpaddr_n].
Definition switch_done mem clock index s b c v ra t :=
  Follows mem clock index s (switch_calls s b c v) ra t /\ Masked t ra /\ unlocked t /\
  switch_matches t c v /\ (forall i, 8 <= i < 64 -> slot_value t i = slot_value s i) /\
  (forall i, 16 <= i < 64 -> slot_byte t i = slot_byte s i) /\
  frame s t switch_changes.

(* Later slots keep their old values, including the next lane to be written. *)
Lemma switch_replaced {T} `{Inhabited T} (u : vec T 64) f n i : (n <= 64)%nat -> 0 <= i < 64 ->
  vec_access_dec (replace_slots u f n) i = if i <? Z.of_nat n then f i else vec_access_dec u i.
Proof.
  induction n as [| n IH]; intros N I.
  - change (Z.of_nat 0) with 0. rewrite (proj2 (Z.ltb_ge _ _) (proj1 I)). reflexivity.
  - cbn [replace_slots]. rewrite entry_after, IH by lia.
    destruct (Z.eqb_spec i (Z.of_nat n)) as [-> | D].
    + destruct (Z.ltb_spec (Z.of_nat n) (Z.of_nat (S n))); [reflexivity | lia].
    + destruct (Z.ltb_spec i (Z.of_nat n)), (Z.ltb_spec i (Z.of_nat (S n))); reflexivity || lia.
Qed.

(* The arguments, including ra, survive every prefix. *)
Lemma switch_input s t r : frame s t switch_changes -> 0 <= r < 32 -> r <> 7 -> held t r = held s r.
Proof.
  intros F R D. apply (pmp_held s t r [R_bitvector_64 x7; R_vector_64_bitvector_8 pmpcfg_n;
    R_vector_64_bitvector_64 pmpaddr_n] R F).
  apply numbers in R. cbn [map seq In] in R. repeat destruct R as [<- | R]; [.. | contradiction].
  all: cbn; intuition discriminate.
Qed.

(* A group starts at slot 8g. Use the same sequence of vectors for both clearing writes. *)
Lemma switch_group mem clock index s b k g r old f :
  switch_at mem b -> (forall j, clocked (clock j)) -> (k < 33)%nat -> 0 <= g < 2 -> 0 <= r < 32 ->
  switch_instruction k = CSRReg (bytes_csr (8 * g), xreg r, xreg 0, CSRRW) ->
  Masked s (b + 4 * Z.of_nat k) -> unlocked s ->
  register_lookup pmpcfg_n s = replace_slots old f (Z.to_nat (8 * g)) ->
  Packs (held s r) (fun i => f (8 * g + i)) -> (forall i, 0 <= i < 8 * g + 8 -> legal_config (f i) = true) ->
  let after := fun j => replace_slots old f (Z.to_nat (8 * g) + j) in
  exists t, pmp_run mem clock index s [(b + 4 * Z.of_nat k, switch_word k, pmp_lanes after)]
    (b + 4 * Z.of_nat (S k)) t switch_changes /\ register_lookup pmpcfg_n t = after 8%nat /\
    register_lookup pmpaddr_n t = register_lookup pmpaddr_n s /\ unlocked t.
Proof.
  intros [B W] C K G R Code M U Start P L after.
  destruct (switch_place b k B K) as [A E]. rewrite Code in E.
  assert (pmp_fill g (fun i => f (8 * g + i)) after) as Fill.
  { intros j J i. unfold after. rewrite switch_replaced by (unfold i; lia).
    rewrite (proj2 (Z.ltb_ge i (Z.of_nat (Z.to_nat (8 * g) + j))) ltac:(unfold i; lia)).
    split.
    - pose proof (U i ltac:(change sys_pmp_count with 16; unfold i; lia)) as D.
      unfold slot_byte in D. rewrite Start, switch_replaced in D by (unfold i; lia).
      rewrite (proj2 (Z.ltb_ge i (Z.of_nat (Z.to_nat (8 * g)))) ltac:(unfold i; lia)) in D. exact D.
    - split; [apply L; lia |]. rewrite Nat.add_succ_r. cbn [replace_slots].
      replace (Z.of_nat (Z.to_nat (8 * g) + j)) with i by (unfold i; lia). reflexivity. }
  destruct (pmp_follow_lanes mem clock index s _ _ _ after A E M (W k K) (unlocked_fetch _ _ A U) C)
    as (t & T & D & F).
  - intros u H. apply (pmp_put_bytes _ _ g r (held s r) (fun i => f (8 * g + i)) after G R).
    + rewrite H by (cbn; intuition discriminate). apply M.
    + exact (pmp_held _ _ r [] R H ltac:(intros [])).
    + exact P.
    + rewrite H by (cbn; intuition discriminate). unfold after. rewrite Nat.add_0_r. exact Start.
    + exact Fill.
  - exists t. replace (b + 4 * Z.of_nat (S k)) with (b + 4 * Z.of_nat k + 4) by lia.
    split; [apply pmp_one; [exact T | intros q N; apply F; intro I; apply N; revert I; cbn; tauto] |].
    split; [exact D |]. split; [apply F; cbn; intuition discriminate |].
    intros i I. change sys_pmp_count with 16 in I. unfold slot_byte. rewrite D. unfold after.
    rewrite switch_replaced by lia. destruct (Z.ltb_spec i (Z.of_nat (Z.to_nat (8 * g) + 8))).
    + exact (proj2 (byte_settled _ (L i ltac:(lia)))).
    + pose proof (U i I) as Prev. unfold slot_byte in Prev. rewrite Start, switch_replaced in Prev by lia.
      rewrite (proj2 (Z.ltb_ge i (Z.of_nat (Z.to_nat (8 * g)))) ltac:(lia)) in Prev. exact Prev.
Qed.

Definition switch_address_calls b (old : vec (mword 64) 64) v n :=
  map (fun j => (b + 4 * Z.of_nat (2 + j), switch_word (2 + j),
    [put_reg pmpaddr_n (replace_slots old v (S j))])) (seq 0 n).

(* The last write tests the lock in slot 8. No write needs slot 16. *)
Lemma switch_addresses mem clock index s b old v : switch_at mem b -> (forall j, clocked (clock j)) ->
  Masked s (b + 8) -> unlocked s -> register_lookup pmpaddr_n s = old ->
  (forall i, 0 <= i < 8 -> held s (10 + i) = v i /\ value_kept (v i)) ->
  forall n, (n <= 8)%nat -> exists t,
    pmp_run mem clock index s (switch_address_calls b old v n) (b + 4 * Z.of_nat (2 + n)) t switch_changes /\
    register_lookup pmpcfg_n t = register_lookup pmpcfg_n s /\
    register_lookup pmpaddr_n t = replace_slots old v n /\ unlocked t.
Proof.
  intros [B W] C M U Start Args n. induction n as [| n IH]; intros N.
  - exists s. split; [| exact (conj eq_refl (conj Start U))]. split; [exact (conj M eq_refl) |].
    split; [intros q _; reflexivity | intros [|j] a w ws E; discriminate].
  - destruct (IH ltac:(lia)) as (u & Run & Cfg & Addr & Free).
    pose proof (follows_last _ _ _ _ _ _ _ (proj1 Run)) as Mu.
    set (i := Z.of_nat n). set (k := (2 + n)%nat).
    assert (0 <= i < 8) as I by (unfold i; lia).
    destruct (Args i I) as [V L].
    assert (switch_instruction k = CSRReg (address_csr i, xreg (10 + i), xreg 0, CSRRW)) as Code.
    { unfold i, k. do 8 (destruct n as [|n]; [reflexivity |]). lia. }
    assert (k < 33)%nat as K by (unfold k; lia).
    destruct (switch_place b k B K) as [A E]. rewrite Code in E.
    set (next := replace_slots old v (S n)).
    destruct (pmp_follow_word mem clock (index + Z.of_nat (length (switch_address_calls b old v n))) u
      _ _ _ [put_reg pmpaddr_n next] (b + 4 * Z.of_nat (2 + S n)) A E Mu (W k K) (unlocked_fetch _ _ A Free) C)
      as (t & T & F).
    + cbn. tauto.
    + intros z H _. assert (forall j, 0 <= j < 16 -> pmpLocked (slot_byte z j) = false) as Zfree.
      { intros j J. unfold slot_byte. rewrite H by (cbn; intuition discriminate). exact (Free j J). }
      unfold next. cbn [replace_slots]. rewrite <- Addr.
      rewrite <- (H (R_vector_64_bitvector_64 pmpaddr_n)) by (cbn; intuition discriminate).
      apply pmp_put_address; try lia.
      * rewrite H by (cbn; intuition discriminate). apply Mu.
      * rewrite (pmp_held u z (10 + i) [] ltac:(lia) H ltac:(intros [])),
          (switch_input s u (10 + i) (proj1 (proj2 Run)) ltac:(lia) ltac:(lia)). exact V.
      * apply Zfree. lia.
      * fold i. pose proof (Zfree (i + 1) ltac:(lia)) as D.
        unfold pmpTORLocked. unfold pmpLocked in D. rewrite D. reflexivity.
      * exact L.
    + cbn [updated List.fold_left projT1 projT2 put_reg]. rewrite irrelevant_register_set by reflexivity.
      rewrite register_lookup_set. f_equal. unfold k. lia.
    + assert (register_lookup pmpcfg_n t = register_lookup pmpcfg_n s) as Ct.
      { rewrite F by (cbn; intuition discriminate). rewrite updated_elsewhere by (cbn; intuition discriminate).
        exact Cfg. }
      exists t. split.
      * unfold switch_address_calls. replace (S n) with (n + 1)%nat at 1 by lia. rewrite seq_app, map_app.
        eapply (pmp_join _ _ _ _ _ _ _ _ _ _ _ Run). apply pmp_one; [exact T |].
        intros q J. rewrite F by (intro X; apply J, in_or_app; left; exact X).
        apply updated_elsewhere. intros [<- | []]. apply J. cbn. tauto.
      * split; [exact Ct |]. split.
        -- rewrite F by (cbn; intuition discriminate). apply register_lookup_set.
        -- intros j J. unfold slot_byte. rewrite Ct. exact (U j J).
Qed.

(* All writes precede the first check. *)
Lemma switch_set mem clock index s b c v : switch_at mem b -> Masked s b -> unlocked s ->
  switch_args s c v -> (forall i, 0 <= i < 8 -> legal_config (c i) = true /\ value_kept (v i)) ->
  (forall j, clocked (clock j)) ->
  let clear := replace_slots (register_lookup pmpcfg_n s) (fun _ => Z_to_bv 8 0) 16%nat in
  exists t, pmp_run mem clock index s (firstn 11 (switch_calls s b c v)) (b + 44) t switch_changes /\
    register_lookup pmpcfg_n t = replace_slots clear c 8%nat /\
    register_lookup pmpaddr_n t = replace_slots (register_lookup pmpaddr_n s) v 8%nat /\ unlocked t.
Proof.
  intros A M U [P V] L C clear. set (old := register_lookup pmpcfg_n s).
  set (zero := fun _ : Z => Z_to_bv 8 0).
  assert (Masked s (b + 4 * Z.of_nat 0)) as M0 by (replace (b + 4 * Z.of_nat 0) with b by lia; exact M).
  destruct (switch_group mem clock index s b 0 0 0 old zero A C ltac:(lia) ltac:(lia) ltac:(lia)
    eq_refl M0 U eq_refl switch_zero_packs ltac:(intros; reflexivity)) as (s1 & R1 & B1 & V1 & U1).
  destruct (switch_group mem clock (index + 1) s1 b 1 1 0 old zero A C ltac:(lia) ltac:(lia) ltac:(lia)
    eq_refl (follows_last _ _ _ _ _ _ _ (proj1 R1)) U1 B1 switch_zero_packs ltac:(intros; reflexivity))
    as (s2 & R2 & B2 & V2 & U2).
  pose proof (pmp_join _ _ _ _ _ _ _ _ _ _ _ R1 R2) as Clear.
  assert (forall i, 0 <= i < 8 -> held s2 (10 + i) = v i /\ value_kept (v i)) as Args.
  { intros i I. rewrite (switch_input s s2 (10 + i) (proj1 (proj2 Clear)) ltac:(lia) ltac:(lia)).
    exact (conj (V i I) (proj2 (L i I))). }
  destruct (switch_addresses mem clock (index + 2) s2 b (register_lookup pmpaddr_n s) v A C
    (follows_last _ _ _ _ _ _ _ (proj1 R2)) U2 (eq_trans V2 V1) Args 8%nat ltac:(lia))
    as (s10 & R10 & B10 & V10 & U10).
  pose proof (pmp_join _ _ _ _ _ _ _ _ _ _ _ Clear R10) as Addresses.
  destruct (switch_group mem clock (index + 10) s10 b 10 0 5 clear c A C ltac:(lia) ltac:(lia) ltac:(lia)
    eq_refl (follows_last _ _ _ _ _ _ _ (proj1 R10)) U10 (eq_trans B10 B2)) as (t & R11 & B11 & V11 & U11).
  - rewrite (switch_input s s10 5 (proj1 (proj2 Addresses)) ltac:(lia) ltac:(lia)). exact P.
  - intros i I. exact (proj1 (L i I)).
  - exists t. split; [exact (pmp_join _ _ _ _ _ _ _ _ _ _ _ Addresses R11) |].
    exact (conj B11 (conj (eq_trans V11 V10) U11)).
Qed.

Lemma switch_count xs : forallb id xs = true -> pairs_read xs = length xs.
Proof.
  induction xs as [|[|] xs IH]; cbn [forallb pairs_read id andb length]; [reflexivity | | discriminate].
  intros E. rewrite IH by exact E. reflexivity.
Qed.

(* Once the slots match, the check reaches the return and does not change either PMP vector. *)
Lemma switch_finish mem clock index s b ra : switch_at mem b -> Masked s (b + 44) -> unlocked s ->
  held s 1 = Z_to_bv 64 ra -> Word ra -> ra mod 4 = 0 -> forallb id (switch_tests s) = true ->
  (forall j, clocked (clock j)) ->
  exists t, pmp_run mem clock index s (switch_fetches b 11 21) ra t switch_changes /\ frame s t switch_keep.
Proof.
  intros [B W] M U R V D E C. pose proof (switch_count _ E) as N.
  change (length (switch_tests s)) with 10%nat in N.
  pose proof (switch_pairs mem clock s b B C 10%nat 0%nat 11%nat index s eq_refl eq_refl M
    ltac:(intros q _; reflexivity)) as Check.
  change (map (switch_equal s) (seq 0 10)) with (switch_tests s) in Check. cbv zeta in Check.
  rewrite N, E in Check. destruct Check as (u & F & G & P).
  - intros i I. assert (i < 33)%nat as K by lia. split; [exact (W i K) |].
    exact (unlocked_fetch _ _ (proj1 (switch_place b i B K)) U).
  - destruct (switch_place b 31 B ltac:(lia)) as [A Code].
    destruct (goes_to mem u _ _ _ ra clock (index + 20) (follows_last _ _ _ _ _ _ _ F) A Code
      (W 31%nat ltac:(lia))) as (t & H & Mt & T).
    + apply (fetch_same s); [apply G; cbn; intuition discriminate .. | exact (unlocked_fetch _ _ A U)].
    + exact C.
    + intros z Zf _. apply does_return; [exact V | exact D |].
      rewrite Zf, G by (cbn; intuition discriminate). exact R.
    + exists t. split.
      * change (switch_fetches b 11 21) with (switch_fetches b 11 20 ++ switch_fetches b 31 1).
        eapply (pmp_join _ _ _ _ _ (b + 124) u).
        -- split; [exact F |]. split.
           ++ intros q J. apply G. intro I. apply J. revert I. cbn. tauto.
           ++ intros n a w ws X. destruct (P n a w ws X) as (v & Y & Zf).
              exists v. split; [exact Y |]. intros q J. apply Zf. intro I. apply J. revert I. cbn. tauto.
        -- apply pmp_one; [apply T; exact (conj Mt eq_refl) |].
           intros q J. apply H. intro I. apply J, in_or_app. left. exact I.
      * intros q J. rewrite H by (intros I; apply J, in_or_app; left; exact I). exact (G q J).
Qed.

Theorem switch_installs mem s b c v ra clock index :
  switch_ready mem s b ra -> switch_args s c v ->
  (forall i, 0 <= i < 8 -> legal_config (c i) = true /\ value_kept (v i)) ->
  (forall j, clocked (clock j)) ->
  (exists t, switch_done mem clock index s b c v ra t) /\
  forall n, (n < 32)%nat -> exists u,
    Follows mem clock index s (firstn n (switch_calls s b c v)) (b + 4 * Z.of_nat n) u /\
    frame s u switch_changes.
Proof.
  intros (A & M & U & R & V & D) Args L C.
  destruct (switch_set mem clock index s b c v A M U Args L C) as (u & Writes & B & X & Free).
  pose proof (proj1 (proj2 Writes)) as G.
  assert (switch_args u c v) as Inputs.
  { destruct Args as [P H]. split.
    - rewrite (switch_input s u 5 G ltac:(lia) ltac:(lia)). exact P.
    - intros i I. rewrite (switch_input s u (10 + i) G ltac:(lia) ltac:(lia)). exact (H i I). }
  assert (switch_matches u c v) as Match.
  { unfold switch_matches, slot_byte, slot_value. rewrite B, X. split.
    - intros i I. rewrite !switch_replaced by lia. change (Z.of_nat 8) with 8.
      rewrite (proj2 (Z.ltb_lt _ _) (proj2 I)). split; reflexivity.
    - intros i I. rewrite !switch_replaced by lia. change (Z.of_nat 8) with 8. change (Z.of_nat 16) with 16.
      rewrite (proj2 (Z.ltb_ge _ _) (proj1 I)), (proj2 (Z.ltb_lt _ _) (proj2 I)). reflexivity. }
  destruct (switch_finish mem clock (index + 11) u b ra A (follows_last _ _ _ _ _ _ _ (proj1 Writes))
    Free (eq_trans (switch_input s u 1 G ltac:(lia) ltac:(lia)) R) V D
    (proj2 (switch_test_exact _ _ _ Inputs) Match) C) as (t & Checks & F).
  assert (pmp_run mem clock index s (switch_calls s b c v) ra t switch_changes) as (Run & Frame & Prefix)
    by exact (pmp_join _ _ _ _ _ _ _ _ _ _ _ Writes Checks).
  split.
  - exists t. split; [exact Run |]. split; [exact (follows_last _ _ _ _ _ _ _ Run) |].
    unfold unlocked, switch_matches, slot_byte, slot_value. rewrite !F by (cbn; intuition discriminate).
    split; [exact Free |]. split; [exact Match |]. split.
    + intros i I. rewrite X, switch_replaced by lia. change (Z.of_nat 8) with 8.
      rewrite (proj2 (Z.ltb_ge _ _) (proj1 I)). reflexivity.
    + split; [| exact Frame]. intros i I. rewrite B, !switch_replaced by lia.
      change (Z.of_nat 8) with 8. change (Z.of_nat 16) with 16.
      rewrite (proj2 (Z.ltb_ge i 8) ltac:(lia)), (proj2 (Z.ltb_ge _ _) (proj1 I)). reflexivity.
  - intros n N. apply (Prefix n _ (switch_word n) (nth n (switch_writes s c v) [])).
    unfold switch_calls. rewrite nth_error_map, (nth_error_nth' _ (0%nat, []))
      by (change (length _) with 32%nat; exact N).
    rewrite combine_nth by reflexivity. rewrite seq_nth by exact N. reflexivity.
Qed.

Print Assumptions switch_replaced.
Print Assumptions switch_input.
Print Assumptions switch_group.
Print Assumptions switch_addresses.
Print Assumptions switch_set.
Print Assumptions switch_count.
Print Assumptions switch_finish.
Print Assumptions switch_installs.
