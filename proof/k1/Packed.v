(* K1.8. The instructions for the PMP registers: reads of any contents, and writes under conditions on the locks and the
   neighbours. Eight configuration bytes share a register. *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps.
From K09 Require Import Loads Access Program.
From K1 Require Import Representable Rights Slots Masked Unlocked.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* Registers with one entry changed, read back entry by entry. *)
Lemma entry_after {T n} `{Inhabited T} (v : vec T n) m x j : 0 <= m < n -> 0 <= j < n ->
  vec_access_dec (vec_update_dec v m x) j = if j =? m then x else vec_access_dec v j.
Proof.
  intros M J. unfold vec_update_dec. destruct (Sumbool.sumbool_of_bool _) as [B |]; [| lia].
  unfold vec_access_dec, access_list_dec, access_list_inc, update_list_dec, update_list_inc, list_update, length_list.
  cbn [projT1]. destruct v as [l L]. cbn [projT1] in *.
  assert (length l = Z.to_nat n) as L' by exact L.
  rewrite length_app, length_firstn. cbn [length]. rewrite length_skipn.
  set (p := Z.to_nat (Z.of_nat (length l) - 1 - m)). assert (p < length l)%nat as P by lia.
  replace (Z.of_nat (Nat.min p (length l) + S (length l - S p))) with (Z.of_nat (length l)) by lia.
  destruct (Z.ltb_spec (Z.of_nat (length l) - 1 - j) 0); [lia |].
  destruct (Z.eqb_spec j m) as [-> | N].
  - fold p. rewrite app_nth2; rewrite length_firstn; [| lia]. replace (p - Nat.min p (length l))%nat with 0%nat by lia.
    reflexivity.
  - set (q := Z.to_nat (Z.of_nat (length l) - 1 - j)). assert (q <> p) by lia.
    destruct (Nat.lt_ge_cases q p).
    + rewrite app_nth1 by (rewrite length_firstn; lia). rewrite nth_firstn. destruct (Nat.ltb_spec q p);
        [reflexivity | lia].
    + rewrite app_nth2; rewrite length_firstn; [| lia].
      replace (q - Nat.min p (length l))%nat with (S (q - S p)) by lia.
      cbn [nth]. rewrite nth_skipn. f_equal. lia.
Qed.
Lemma same_entries {T n} `{Inhabited T} (v w : vec T n) :
  (forall j, 0 <= j < n -> vec_access_dec v j = vec_access_dec w j) -> v = w.
Proof.
  intros E. apply same_slots. destruct v as [l L], w as [k K]. cbn [projT1].
  assert (length l = Z.to_nat n) as L' by exact L. assert (length k = Z.to_nat n) as K' by exact K.
  apply (nth_ext _ _ dummy_value dummy_value); [lia |]. intros p P.
  specialize (E (n - 1 - Z.of_nat p) ltac:(lia)).
  unfold vec_access_dec, access_list_dec, access_list_inc, length_list in E. cbn [projT1] in E. rewrite L', K' in E.
  replace (Z.of_nat (Z.to_nat n) - 1 - (n - 1 - Z.of_nat p)) with (Z.of_nat p) in E by lia.
  destruct (Z.ltb_spec (Z.of_nat p) 0); [lia |]. rewrite Nat2Z.id in E. exact E.
Qed.
Lemma entry_unchanged {T n} `{Inhabited T} (v : vec T n) m : 0 <= m < n -> vec_update_dec v m (vec_access_dec v m) = v.
Proof.
  intros M. apply same_entries. intros j J. rewrite entry_after by assumption.
  destruct (Z.eqb_spec j m) as [-> | _]; reflexivity.
Qed.

(* The word w has the byte f j in its lane j. *)
Definition Packs (w : mword 64) (f : Z -> mword 8) : Prop := forall j t, 0 <= j < 8 -> 0 <= t < 8 ->
  Z.testbit (bv_unsigned w) (8 * j + t) = Z.testbit (bv_unsigned (f j)) t.
Definition lane_word (k c : Z) : mword 64 := Z_to_bv 64 (c * 2 ^ (8 * k)).

Lemma byte_bits (c : mword 8) t : 8 <= t -> Z.testbit (bv_unsigned c) t = false.
Proof.
  intros T. pose proof (bv_unsigned_in_range _ c) as R. change (bv_modulus _) with (2 ^ 8) in R.
  destruct (Z.eq_dec (bv_unsigned c) 0) as [-> | N]; [apply Z.bits_0 |].
  apply Z.bits_above_log2; [lia |]. apply Z.lt_le_trans with 8; [apply Z.log2_lt_pow2; lia | exact T].
Qed.
Lemma lane_word_value k (c : mword 8) : 0 <= k < 8 ->
  bv_unsigned (lane_word k (bv_unsigned c)) = bv_unsigned c * 2 ^ (8 * k).
Proof.
  intros K. pose proof (bv_unsigned_in_range _ c) as R. change (bv_modulus _) with (2 ^ 8) in R.
  apply Z_to_bv_small. change (bv_modulus 64) with (2 ^ 64).
  assert (2 ^ 8 * 2 ^ (8 * k) <= 2 ^ 64) by (rewrite <- Z.pow_add_r by lia; apply Z.pow_le_mono_r; lia).
  pose proof (Z.pow_pos_nonneg 2 (8 * k) ltac:(lia) ltac:(lia)). nia.
Qed.
Lemma lane_word_packs k (c : mword 8) : 0 <= k < 8 ->
  Packs (lane_word k (bv_unsigned c)) (fun j => if j =? k then c else Z_to_bv 8 0).
Proof.
  intros K j t J T. rewrite lane_word_value, <- Z.shiftl_mul_pow2, Z.shiftl_spec by lia.
  destruct (Z.eqb_spec j k) as [-> | N]; [f_equal; lia |].
  change (bv_unsigned (Z_to_bv 8 0)) with 0. rewrite Z.bits_0.
  destruct (Z.lt_ge_cases (8 * j + t - 8 * k) 0); [apply Z.testbit_neg_r; lia | apply byte_bits; lia].
Qed.
Lemma lane_of w f j : Packs w f -> 0 <= j < 8 -> bv_extract (Z.to_N (8 * j)) 8 w = f j.
Proof.
  intros P J. apply bv_eq. rewrite bv_extract_unsigned. apply Z.bits_inj'. intros t T.
  rewrite bv_wrap_spec, Z.shiftr_spec, Z2N.id by lia. change (Z.of_N 8) with 8. case_bool_decide as B.
  - rewrite Z.add_comm. apply P; lia.
  - symmetry. apply (byte_bits (f j)). lia.
Qed.
Lemma packs_same v w f : Packs v f -> Packs w f -> v = w.
Proof.
  intros V W. apply bv_eq, Z.bits_inj'. intros t T. destruct (Z.lt_ge_cases t 64).
  - pose proof (Z.div_mod t 8 ltac:(lia)) as D. rewrite D. pose proof (Z.mod_pos_bound t 8 ltac:(lia)).
    assert (0 <= t / 8 < 8) by (Z.to_euclidean_division_equations; lia).
    rewrite V, W by lia. reflexivity.
  - rewrite <- (bv_wrap_bv_unsigned _ v), <- (bv_wrap_bv_unsigned _ w),
      !bv_wrap_spec_high by (change (Z.of_N _) with 64; lia).
    reflexivity.
Qed.
Lemma packs_ext w f g : (forall j, 0 <= j < 8 -> f j = g j) -> Packs w f -> Packs w g.
Proof. intros E P j t J T. rewrite <- E by exact J. exact (P j t J T). Qed.

(* Clearing the lane k, filling a lane that is clear, and keeping only one. *)
Definition full_byte : mword 8 := Z_to_bv 8 255.
Lemma ones_bits t : 0 <= t < 8 -> Z.testbit (bv_unsigned full_byte) t = true.
Proof. intros T. change (bv_unsigned full_byte) with (Z.ones 8). apply Z.ones_spec_low. exact T. Qed.
Lemma lane_cleared w f k : 0 <= k < 8 -> Packs w f ->
  Packs (and_vec w (not_vec (lane_word k 255))) (fun j => if j =? k then Z_to_bv 8 0 else f j).
Proof.
  intros K P j t J T. change (bv_unsigned (and_vec w (not_vec (lane_word k 255)))) with
    (Z.land (bv_unsigned w) (bv_wrap 64 (Z.lnot (bv_unsigned (lane_word k (bv_unsigned full_byte)))))).
  rewrite Z.land_spec, bv_wrap_spec_low, Z.lnot_spec, (lane_word_packs k full_byte K j t J T), P by lia.
  destruct (j =? k); [rewrite ones_bits by exact T | change (bv_unsigned (Z_to_bv 8 0)) with 0; rewrite Z.bits_0].
  - cbn [negb]. rewrite Bool.andb_false_r. change (bv_unsigned (Z_to_bv 8 0)) with 0. rewrite Z.bits_0. reflexivity.
  - apply Bool.andb_true_r.
Qed.
Lemma lane_filled w f k (c : mword 8) : 0 <= k < 8 -> Packs w f -> f k = Z_to_bv 8 0 ->
  Packs (or_vec w (lane_word k (bv_unsigned c))) (fun j => if j =? k then c else f j).
Proof.
  intros K P E j t J T. change (bv_unsigned (or_vec w (lane_word k (bv_unsigned c)))) with
    (Z.lor (bv_unsigned w) (bv_unsigned (lane_word k (bv_unsigned c)))).
  rewrite Z.lor_spec, (lane_word_packs k c K j t J T), P by lia.
  destruct (Z.eqb_spec j k) as [-> | N].
  - rewrite E. change (bv_unsigned (Z_to_bv 8 0)) with 0. rewrite Z.bits_0. reflexivity.
  - change (bv_unsigned (Z_to_bv 8 0)) with 0. rewrite Z.bits_0. apply Bool.orb_false_r.
Qed.
Lemma lane_kept w f k : 0 <= k < 8 -> Packs w f -> and_vec w (lane_word k 255) = lane_word k (bv_unsigned (f k)).
Proof.
  intros K P. apply (packs_same _ _ (fun j => if j =? k then f k else Z_to_bv 8 0)); [| apply lane_word_packs; exact K].
  intros j t J T. change (bv_unsigned (and_vec w (lane_word k 255))) with
    (Z.land (bv_unsigned w) (bv_unsigned (lane_word k (bv_unsigned full_byte)))).
  rewrite Z.land_spec, (lane_word_packs k full_byte K j t J T), P by lia.
  destruct (Z.eqb_spec j k) as [-> | N]; [rewrite ones_bits by exact T; apply Bool.andb_true_r |].
  change (bv_unsigned (Z_to_bv 8 0)) with 0. rewrite Z.bits_0. apply Bool.andb_false_r.
Qed.

(* Writing a settled byte back to itself leaves it as it is. The model changes the others: unlocked bytes with bit 5
   or 6, or with write but no read. *)
Definition settled (c : mword 8) : Prop := pmpWriteCfg c c = Ret c.
Lemma ret_same {A} (x y : A) : (Ret x : M A) = Ret y -> x = y.
Proof. intros E. exact (f_equal (fun m : M A => match m with Ret z => z | _ => x end) E). Qed.
(* What an unlocked entry stores does not depend on what it holds. *)
Definition stored_byte (v : mword 8) : mword 8 := match pmpWriteCfg (Z_to_bv 8 0) v with Ret w => w | _ => v end.
Lemma stored_when_free old v : pmpLocked old = false -> pmpWriteCfg old v = Ret (stored_byte v).
Proof.
  intros U. transitivity (pmpWriteCfg (Z_to_bv 8 0) v).
  - unfold pmpWriteCfg. rewrite U. reflexivity.
  - revert v. enough (forall v, match pmpWriteCfg (Z_to_bv 8 0) v with Ret _ => true | _ => false end = true) as E.
    { intros v. specialize (E v). unfold stored_byte. destruct (pmpWriteCfg _ v); [reflexivity | discriminate]. }
    apply every_config. vm_compute. reflexivity.
Qed.
(* Whatever the model's write stores is settled. *)
Theorem written_settled old v w : pmpWriteCfg old v = Ret w -> settled w.
Proof.
  unfold settled. destruct (pmpLocked old) eqn:L.
  - unfold pmpWriteCfg at 1. rewrite L. intros <-%ret_same. unfold pmpWriteCfg. rewrite L. reflexivity.
  - rewrite (stored_when_free old v L). intros <-%ret_same.
    assert (forall v, (if pmpLocked (stored_byte v) then true else
      eq_vec (stored_byte (stored_byte v)) (stored_byte v)) = true) as E
      by (apply every_config; vm_compute; reflexivity).
    specialize (E v). destruct (pmpLocked (stored_byte v)) eqn:K; [unfold pmpWriteCfg; rewrite K; reflexivity |].
    apply eq_vec_true_iff in E. rewrite (stored_when_free _ _ K), E. reflexivity.
Qed.

(* The generated read of one configuration register, for the group g of eight slots. *)
Lemma eight_packed (b7 b6 b5 b4 b3 b2 b1 b0 : mword 8) f :
  map f [7; 6; 5; 4; 3; 2; 1; 0] = [b7; b6; b5; b4; b3; b2; b1; b0] ->
  Packs (concat_vec b7 (concat_vec b6 (concat_vec b5 (concat_vec b4
    (concat_vec b3 (concat_vec b2 (concat_vec b1 b0))))))) f.
Proof.
  intros E j t J T. injection E as <- <- <- <- <- <- <- <-.
  change (Z.testbit (bv_unsigned (bv_concat 64 (f 7) (bv_concat 56 (f 6) (bv_concat 48 (f 5) (bv_concat 40 (f 4)
    (bv_concat 32 (f 3) (bv_concat 24 (f 2) (bv_concat 16 (f 1) (f 0))))))))) (8 * j + t) =
    Z.testbit (bv_unsigned (f j)) t).
  rewrite !bv_concat_unsigned by reflexivity. change (Z.of_N (MachineWord.MachineWord.Z_idx 8)) with (Z.of_N 8).
  rewrite !Z.lor_spec, !Z.shiftl_spec by lia.
  assert (E : j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7) by lia.
  repeat destruct E as [-> | E]; [.. | subst j].
  all: repeat match goal with |- context [8 * ?j + ?t - Z.of_N ?n] =>
    let o := eval vm_compute in (8 * j - Z.of_N n) in replace (8 * j + t - Z.of_N n) with (o + t) by lia end.
  all: repeat match goal with |- context [Z.testbit (bv_unsigned ?c) (?o + ?t)] =>
    first [rewrite (Z.testbit_neg_r _ (o + t)) by lia | rewrite (byte_bits c (o + t)) by lia] end.
  all: cbn [orb]; rewrite ?Bool.orb_false_r; f_equal; lia.
Qed.
Definition packed_bytes (s : regstate) (g : Z) : mword 64 :=
  match result_in s (pmpReadCfgReg (2 * g)) with Some (inl w) => w | _ => zeros' 64 end.
Lemma bytes_read mem s g : 0 <= g < 2 -> Packs (packed_bytes s g) (fun j => slot_byte s (8 * g + j)) /\
  exists n, Serves mem s (pmpReadCfgReg (2 * g)) (packed_bytes s g) [] [] n.
Proof.
  intros G. unfold packed_bytes. destruct (result_in s (pmpReadCfgReg (2 * g))) as [[w | e] |] eqn:E.
  2, 3: assert (g = 0 \/ g = 1) as [-> | ->] by lia; discriminate E.
  split; [| apply result_serves, E].
  assert (g = 0 \/ g = 1) as [-> | ->] by lia; injection E as <-; apply eight_packed; reflexivity.
Qed.

(* The generated write of one configuration register, if it changes only the lane k. The model writes the whole file
   eight times. *)
Definition lane_writes (k : Z) (old new : vec (mword 8) 64) : list update :=
  List.repeat (put_reg pmpcfg_n old) (Z.to_nat k) ++ List.repeat (put_reg pmpcfg_n new) (Z.to_nat (8 - k)).
Lemma bytes_written mem s g k w f c : 0 <= g < 2 -> 0 <= k < 8 -> Packs w f ->
  (forall j, 0 <= j < 8 -> j <> k -> f j = slot_byte s (8 * g + j) /\ settled (f j)) ->
  pmpWriteCfg (slot_byte s (8 * g + k)) (f k) = Ret c ->
  let old := register_lookup pmpcfg_n s in
  exists n, Serves mem s (pmpWriteCfgReg (2 * g) w) tt (lane_writes k old (vec_update_dec old (8 * g + k) c)) [] n.
Proof.
  intros G K P O C old. set (new := vec_update_dec old (8 * g + k) c).
  set (at_ i := if i <=? k then old else new).
  assert (forall i, 0 <= i < 8 ->
    pmpWriteCfg (vec_access_dec (at_ i) (8 * g + i)) (f i) = Ret (if i =? k then c else f i)) as S.
  { intros i I. destruct (Z.eqb_spec i k) as [-> | N]; [unfold at_; rewrite Z.leb_refl; exact C |].
    destruct (O i I N) as [E T]. replace (vec_access_dec (at_ i) (8 * g + i)) with (f i); [exact T |].
    unfold at_, new. destruct (Z.leb_spec i k); [exact E |]. rewrite entry_after by lia.
    replace (8 * g + i =? 8 * g + k) with false by lia. exact E. }
  assert (forall i, 0 <= i < 8 -> vec_update_dec (at_ i) (8 * g + i) (if i =? k then c else f i) = at_ (i + 1)) as W.
  { intros i I. unfold at_. destruct (Z.leb_spec i k), (Z.leb_spec (i + 1) k); try lia.
    - replace (i =? k) with false by lia. destruct (O i I ltac:(lia)) as [-> _]. apply entry_unchanged. lia.
    - replace i with k by lia. rewrite Z.eqb_refl. reflexivity.
    - replace (i =? k) with false by lia. destruct (O i I ltac:(lia)) as [-> _]. apply same_entries. intros j J.
      rewrite entry_after by lia. destruct (Z.eqb_spec j (8 * g + i)) as [-> |]; [| reflexivity].
      unfold new. rewrite entry_after by lia. replace (8 * g + i =? 8 * g + k) with false by lia. reflexivity. }
  assert (forall i st, 0 <= i < 8 -> register_lookup pmpcfg_n st = at_ i ->
    exists n, Serves mem st (Defs.bind (Defs.read_reg pmpcfg_n) (fun v => Defs.bind (Defs.read_reg pmpcfg_n) (fun v' =>
      Defs.bind (pmpWriteCfg (vec_access_dec v' (2 * g * 4 + i)) (autocast (subrange_vec_dec w (8 * i + 7) (8 * i))))
        (fun b => Defs.write_reg pmpcfg_n (vec_update_dec v (2 * g * 4 + i) b))))) tt [put_reg pmpcfg_n (at_ (i + 1))]
          [] n) as B.
  { intros i st I E. exists 3%nat. do 2 (eapply serves_read; [exact E |]).
    replace (autocast (subrange_vec_dec w (8 * i + 7) (8 * i))) with (f i).
    2: { rewrite <- (lane_of w f i P I).
    assert (E8 : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7) by lia.
    repeat destruct E8 as [-> | E8]; [.. | subst i]; reflexivity. }
    replace (2 * g * 4 + i) with (8 * g + i) by lia. rewrite S by exact I.
    eapply serves_write; [apply W, I |]. apply performs_serves, performs_done. reflexivity. }
  unfold pmpWriteCfgReg.
  replace (Z.rem (2 * g) 2 =? 0) with true by (assert (g = 0 \/ g = 1) as [-> | ->] by lia; reflexivity).
  change (assert_exp' true _) with (Ret (eq_refl true) : M (true = true)). cbn [Defs.bind iMon_bind].
  unfold Defs.foreach_ZM_up. change (Datatypes.S (Z.abs_nat (0 - 7))) with 8%nat.
  set (body := fun (i : Z) (_ : unit) => _).
  assert (forall i st, 0 <= i < 8 -> register_lookup pmpcfg_n st = at_ i ->
    exists n, Serves mem st (body i tt) tt [put_reg pmpcfg_n (at_ (i + 1))] [] n) as B'.
  { intros i st I E. unfold body. replace (2 * g * 4 + i <? sys_pmp_usable_count) with true
      by (symmetry; apply Z.ltb_lt; change sys_pmp_usable_count with 16; lia). exact (B i st I E). }
  assert (forall n i st, 0 <= i -> i + Z.of_nat n = 8 -> register_lookup pmpcfg_n st = at_ i -> exists m,
    Serves mem st (Defs.foreach_ZM_up' i 7 1 n tt body) tt
      (map (fun j => put_reg pmpcfg_n (at_ (i + Z.of_nat j + 1))) (seq 0 n)) [] m) as Loop.
  { induction n as [| n IH]; intros i st I J E.
    - exists 0%nat. cbn [Defs.foreach_ZM_up']. replace (i <=? 7) with false by lia. apply performs_serves,
        performs_done. reflexivity.
    - destruct (B' i st ltac:(lia) E) as [m1 X]. destruct (IH (i + 1) (updated [put_reg pmpcfg_n (at_ (i + 1))] st))
        as [m2 Y];
        [lia | lia | apply register_lookup_set |].
      exists (m1 + m2)%nat. cbn [Defs.foreach_ZM_up']. replace (i <=? 7) with true by lia.
      eapply serves_as; [exact (serves_bind _ _ _ _ _ _ _ _ _ _ _ _ X Y) | reflexivity | | reflexivity | reflexivity].
      cbn [seq map List.app]. f_equal; [do 2 f_equal; lia |]. rewrite <- seq_shift, map_map. apply map_ext. intros j.
      do 2 f_equal. lia. }
  destruct (Loop 8%nat 0 s ltac:(lia) ltac:(lia)) as [n X];
    [unfold at_; replace (0 <=? k) with true by lia; reflexivity |].
  exists n. eapply serves_as; [exact X | reflexivity | | reflexivity | reflexivity].
  assert (E8 : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7) by lia.
  repeat destruct E8 as [E8 | E8]; unfold at_; rewrite E8; reflexivity.
Qed.

(* The generated write and read of one address register. *)
Lemma address_written mem s i v : 0 <= i < 16 -> pmpLocked (slot_byte s i) = false ->
  pmpTORLocked (slot_byte s (i + 1)) = false -> value_kept v ->
  exists n, Serves mem s (pmpWriteAddrReg i v) tt
    [put_reg pmpaddr_n (vec_update_dec (register_lookup pmpaddr_n s) i v)] [] n.
Proof.
  intros I L T K. exists 5%nat. unfold pmpWriteAddrReg. replace (i <? sys_pmp_usable_count) with true
    by (symmetry; apply Z.ltb_lt; change sys_pmp_usable_count with 16; lia).
  do 2 (eapply serves_read; [reflexivity |]). replace (i + 1 <? 64) with true by lia.
  do 2 (eapply serves_read; [reflexivity |]).
  fold (slot_byte s i). eapply serves_write; [| apply performs_serves, performs_done; reflexivity].
  change (vec_update_dec (register_lookup pmpaddr_n s) i
    (pmpWriteAddr (pmpLocked (slot_byte s i)) (pmpTORLocked (slot_byte s (i + 1)))
    (slot_value s i) v) = vec_update_dec (register_lookup pmpaddr_n s) i v).
  rewrite L, T. f_equal. apply K.
Qed.
Lemma address_read s i : result_in s (pmpReadAddrReg i) = Some (inl (slot_value s i)).
Proof. reflexivity. Qed.

(* One goal for each of the 16 slots. *)
Ltac each_slot i I :=
  let E := fresh in assert (E : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/
    i = 8 \/ i = 9 \/ i = 10 \/ i = 11 \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15) by lia; clear I;
  repeat destruct E as [E | E]; subst i.
(* The five instructions that use the PMP registers, for the slot i. *)
Definition bytes_csr (i : Z) : mword 12 := Z_to_bv 12 (if i <? 8 then 0x3a0 else 0x3a2).
Definition address_csr (i : Z) : mword 12 := Z_to_bv 12 (0x3b0 + i).
Definition switch_off i := CSRReg (bytes_csr i, xreg 5, xreg 0, CSRRC).
Definition put_address i := CSRReg (address_csr i, xreg 10, xreg 0, CSRRW).
Definition switch_on i := CSRReg (bytes_csr i, xreg 6, xreg 0, CSRRS).
Definition get_bytes i := CSRReg (bytes_csr i, xreg 0, xreg 7, CSRRS).
Definition get_address i := CSRReg (address_csr i, xreg 0, xreg 7, CSRRS).
Lemma does_get_address mem s i : 0 <= i < 16 -> register_lookup cur_privilege s = Machine ->
  exists n, Serves mem s (execute (get_address i)) (Retire_Success tt) [put_reg x7 (slot_value s i)] [] n.
Proof. intros I M. each_slot i I; eexists; (do 4 reads_any; eapply serves_write; [reflexivity | all_done]). Qed.
Lemma does_get_bytes mem s i : 0 <= i < 16 -> register_lookup cur_privilege s = Machine ->
  exists n, Serves mem s (execute (get_bytes i)) (Retire_Success tt) [put_reg x7 (packed_bytes s (i / 8))] [] n.
Proof. intros I M. each_slot i I; eexists; (do 10 reads_any; eapply serves_write; [reflexivity | all_done]). Qed.
(* The same program in another form. *)
Ltac restated u := lazymatch goal with |- @Serves ?A ?m ?s _ ?x ?w ?b ?n => change (@Serves A m s u x w b n) end.
Lemma does_put_address mem s i v : 0 <= i < 16 -> register_lookup cur_privilege s = Machine ->
  register_lookup x10 s = v ->
  pmpLocked (slot_byte s i) = false -> pmpTORLocked (slot_byte s (i + 1)) = false -> value_kept v ->
  exists n, Serves mem s (execute (put_address i)) (Retire_Success tt)
    [put_reg pmpaddr_n (vec_update_dec (register_lookup pmpaddr_n s) i v)] [] n.
Proof.
  intros I P V L T K. destruct (address_written mem s i v I L T K) as [n W].
  set (new := vec_update_dec (register_lookup pmpaddr_n s) i v) in *.
  destruct (result_serves mem (updated [put_reg pmpaddr_n new] s) _ _ (address_read _ i)) as [m R]. each_slot i I.
  all: eexists; eapply serves_as; [do 3 reads_any;
    lazymatch type of W with Serves _ _ ?w _ _ _ _ => lazymatch type of R with Serves _ _ ?r _ _ _ _ =>
      restated (Defs.bind w (fun _ => Defs.bind r (fun _ => Ret (Retire_Success tt) : M ExecutionResult))) end end;
    within W; within R; all_done | reflexivity ..].
Qed.

(* One lane of a configuration register, changed by reading all eight bytes, clearing or filling it and writing them. *)
Definition neighbours_settled s i : Prop :=
  forall j, 0 <= j < 8 -> j <> i mod 8 -> settled (slot_byte s (8 * (i / 8) + j)).
Lemma placed_in i : 0 <= i < 16 -> 0 <= i / 8 < 2 /\ 0 <= i mod 8 < 8 /\ 8 * (i / 8) + i mod 8 = i.
Proof. intros I. Z.to_euclidean_division_equations; lia. Qed.
(* What the model does after it has read the register: it writes it and reads it again. *)
Definition then_reads (w : M unit) (r : M (mword 64)) : M ExecutionResult :=
  Defs.bind (Defs.bind (Defs.bind w (fun _ => r)) (fun v => Ret (Ok (b := unit) v)))
    (fun x => match x with Ok _ => Ret (Retire_Success tt) | Err tt => Ret (Illegal_Instruction tt) end).
Lemma then_reads_serves mem s w r ws n v m : Serves mem s w tt ws [] n -> Serves mem (updated ws s) r v [] [] m ->
  Serves mem s (then_reads w r) (Retire_Success tt) ws [] (n + m).
Proof.
  intros W R. unfold then_reads. eapply serves_as; [within W; within R; all_done | reflexivity | apply app_nil_r |
    reflexivity | lia].
Qed.
Lemma does_switch_off mem s i : 0 <= i < 16 -> register_lookup cur_privilege s = Machine ->
  register_lookup x5 s = lane_word (i mod 8) 255 -> pmpLocked (slot_byte s i) = false -> neighbours_settled s i ->
  let old := register_lookup pmpcfg_n s in
  exists n, Serves mem s (execute (switch_off i)) (Retire_Success tt)
    (lane_writes (i mod 8) old (vec_update_dec old i (Z_to_bv 8 0))) [] n.
Proof.
  intros I P X L T old. destruct (placed_in i I) as (G & K & D).
  destruct (bytes_read mem s (i / 8) G) as [Q [m R]].
  pose proof (lane_cleared _ _ (i mod 8) K Q) as C. set (w := packed_bytes s (i / 8)) in *.
  destruct (bytes_written mem s (i / 8) (i mod 8) _ _ (Z_to_bv 8 0) G K C) as [n W].
  { intros j J N. replace (j =? i mod 8) with false by lia. split; [reflexivity | exact (T j J N)]. }
  { rewrite Z.eqb_refl, D, stored_when_free by exact L. f_equal. apply bv_eq. vm_compute. reflexivity. }
  cbv zeta in W. rewrite D in W. fold old in W. set (new := vec_update_dec old i (Z_to_bv 8 0)) in *.
  destruct (bytes_read mem (updated (lane_writes (i mod 8) old new) s) (i / 8) G) as [_ [m' R']].
  set (w' := packed_bytes _ _) in R'. clearbody w w' new. clear C Q D G K. each_slot i I.
  all: eexists; eapply serves_as; [do 3 reads_any;
    lazymatch type of R with Serves _ _ ?r ?v _ _ _ => lazymatch type of W
      with Serves _ _ (?f (and_vec _ ?mask)) _ _ _ _ =>
      restated (Defs.bind r (fun v => then_reads (f (and_vec v mask)) r)) end end;
    exact (serves_bind _ _ _ _ _ _ _ _ _ _ _ _ R (then_reads_serves _ _ _ _ _ _ _ _ W R')) | reflexivity ..].
Qed.
Lemma does_switch_on mem s i c : 0 <= i < 16 -> register_lookup cur_privilege s = Machine ->
  register_lookup x6 s = lane_word (i mod 8) (bv_unsigned c) -> slot_byte s i = Z_to_bv 8 0 -> neighbours_settled s i ->
  pmpWriteCfg (Z_to_bv 8 0) c = Ret c ->
  let old := register_lookup pmpcfg_n s in
  exists n, Serves mem s (execute (switch_on i)) (Retire_Success tt)
    (lane_writes (i mod 8) old (vec_update_dec old i c)) [] n.
Proof.
  intros I P X L T S old. destruct (placed_in i I) as (G & K & D).
  destruct (bytes_read mem s (i / 8) G) as [Q [m R]].
  pose proof (lane_filled _ _ (i mod 8) c K Q ltac:(cbv beta; rewrite D; exact L)) as C.
  set (w := packed_bytes s (i / 8)) in *.
  destruct (bytes_written mem s (i / 8) (i mod 8) _ _ c G K C) as [n W].
  { intros j J N. replace (j =? i mod 8) with false by lia. split; [reflexivity | exact (T j J N)]. }
  { rewrite Z.eqb_refl, D, L. exact S. }
  cbv zeta in W. rewrite D in W. fold old in W. set (new := vec_update_dec old i c) in *.
  destruct (bytes_read mem (updated (lane_writes (i mod 8) old new) s) (i / 8) G) as [_ [m' R']].
  set (w' := packed_bytes _ _) in R'. clearbody w w' new. clear C Q D G K. each_slot i I.
  all: eexists; eapply serves_as; [do 3 reads_any;
    lazymatch type of R with Serves _ _ ?r ?v _ _ _ => lazymatch type of W
      with Serves _ _ (?f (or_vec _ ?mask)) _ _ _ _ =>
      restated (Defs.bind r (fun v => then_reads (f (or_vec v mask)) r)) end end;
    exact (serves_bind _ _ _ _ _ _ _ _ _ _ _ _ R (then_reads_serves _ _ _ _ _ _ _ _ W R')) | reflexivity ..].
Qed.

Print Assumptions entry_after.
Print Assumptions same_entries.
Print Assumptions entry_unchanged.
Print Assumptions byte_bits.
Print Assumptions lane_word_value.
Print Assumptions lane_word_packs.
Print Assumptions lane_of.
Print Assumptions packs_same.
Print Assumptions packs_ext.
Print Assumptions ones_bits.
Print Assumptions lane_cleared.
Print Assumptions lane_filled.
Print Assumptions lane_kept.
Print Assumptions ret_same.
Print Assumptions stored_when_free.
Print Assumptions written_settled.
Print Assumptions eight_packed.
Print Assumptions bytes_read.
Print Assumptions bytes_written.
Print Assumptions address_written.
Print Assumptions address_read.
Print Assumptions does_get_address.
Print Assumptions does_get_bytes.
Print Assumptions does_put_address.
Print Assumptions placed_in.
Print Assumptions then_reads_serves.
Print Assumptions does_switch_off.
Print Assumptions does_switch_on.
