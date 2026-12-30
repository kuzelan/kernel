(* K1.8. The byte and the address of one slot, and what Machine mode may fetch while no slot is locked. *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps.
From K09 Require Import Loads Access.
From K1 Require Import Rights Slots Masked.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition slot_byte (s : regstate) (i : Z) : mword 8 := vec_access_dec (register_lookup pmpcfg_n s) i.
Definition slot_value (s : regstate) (i : Z) : mword 64 := vec_access_dec (register_lookup pmpaddr_n s) i.
Definition unlocked (s : regstate) : Prop := forall i, 0 <= i < sys_pmp_count -> pmpLocked (slot_byte s i) = false.

(* Both ends of every range are multiples of 4, so an aligned fetch lies in it or outside. *)
Lemma no_partial a c v previous : InRam a -> exists answer,
  pmpMatchAddr (Physaddr (Z_to_bv 64 a)) (to_bits 64 4) c v previous = Ret answer /\ answer <> PMP_PartialMatch.
Proof.
  intros [R D].
  assert (N : forall b e, pmpRangeMatch (b * 4) (e * 4) a 4 <> PMP_PartialMatch).
  { intros b e. unfold pmpRangeMatch.
    destruct (Z.leb_spec (a + 4) (b * 4)), (Z.leb_spec (e * 4) a), (Z.leb_spec (b * 4) a),
      (Z.leb_spec (a + 4) (e * 4)); cbn [orb andb]; try discriminate;
      Z.to_euclidean_division_equations; lia. }
  assert (U : uint (a := 64) (Z_to_bv 64 a) = a) by (apply uint_word; unfold Word; lia).
  unfold pmpMatchAddr. rewrite U. change (uint (to_bits 64 4)) with 4.
  destruct (pmpAddrMatchType_encdec_backwards _); cbn [assert_exp' sys_pmp_grain]; cbv zeta.
  - eexists. split; [reflexivity | discriminate].
  - eexists. split; [reflexivity |]. destruct (zopz0zKzJ_u _ _); [discriminate | apply N].
  - eexists. split; [reflexivity |]. replace (uint v * 4 + 4) with ((uint v + 1) * 4) by lia. apply N.
  - eexists. split; [reflexivity | apply N].
Qed.

(* Machine mode may fetch at every aligned address of RAM while the slots 0 to 15 are unlocked. *)
Theorem unlocked_fetch s a : InRam a -> unlocked s -> may_fetch s a.
Proof.
  intros A H. unfold may_fetch, pmpCheck. change (sys_pmp_count =? 0) with false. cbv iota zeta.
  rewrite result_catch. unfold Defs.bind0. rewrite result_bind. change (sys_pmp_count - 1) with 15.
  unfold Defs.foreach_ZM_up. change (S (Z.abs_nat (0 - 15))) with 16%nat.
  set (body := fun (i : Z) (_ : unit) => _).
  assert (B : forall i, 0 <= i < 16 ->
    result_in s (body i tt) = Some (inl tt) \/ result_in s (body i tt) = Some (inr (inl None))).
  { intros i I. unfold body. cbv beta. rewrite result_bind.
    lazymatch goal with |- context [match result_in s ?m with _ => _ end] =>
      assert (exists v, result_in s m = Some (inl v)) as [v ->] by (destruct (i >? 0); eexists; reflexivity) end.
    rewrite result_bind.
    lazymatch goal with |- context [match result_in s ?m with _ => _ end] =>
      replace (result_in s m) with (Some (inl (B := option ExceptionType + exception) (register_lookup pmpcfg_n s)))
        by reflexivity end.
    cbv iota beta zeta. rewrite result_bind.
    lazymatch goal with |- context [match result_in s ?m with _ => _ end] => replace (result_in s m) with
      (Some (inl (B := option ExceptionType + exception) (vec_access_dec (register_lookup pmpaddr_n s) i)))
        by reflexivity end.
    cbv iota beta. rewrite result_bind.
    destruct (no_partial a (vec_access_dec (register_lookup pmpcfg_n s) i)
      (vec_access_dec (register_lookup pmpaddr_n s) i) v A) as (m & -> & P).
    destruct m; [left; reflexivity | contradiction |].
    right. cbn. rewrite (H i I : pmpLocked (vec_access_dec _ i) = false). destruct (eq_vec _ _); reflexivity. }
  assert (L : forall n i, 0 <= i -> result_in s (Defs.foreach_ZM_up' i 15 1 n tt body) = Some (inl tt) \/
    result_in s (Defs.foreach_ZM_up' i 15 1 n tt body) = Some (inr (inl None))).
  { induction n as [| n IH]; intros i I; cbn [Defs.foreach_ZM_up'];
      (destruct (Z.leb_spec i 15); [| left; reflexivity]); [left; reflexivity |].
    rewrite result_bind. destruct (B i ltac:(lia)) as [-> | ->]; [apply IH; lia | right; reflexivity]. }
  destruct (L 16%nat 0 ltac:(lia)) as [-> | ->]; reflexivity.
Qed.

Print Assumptions no_partial.
Print Assumptions unlocked_fetch.
