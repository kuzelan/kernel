(* K1.10. The window of the next role, whatever was installed before. *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d.
From K11 Require Import Shared.
From K1 Require Import Address Representable Rights Encoder Decoder Slots Readback Priority Windows.
From K1 Require Import Masked Unlocked SwitchCheck Switch.
Local Open Scope Z_scope.

(* Even an inactive entry must be unlocked for the decoder to accept it. *)
Theorem accepted_unlocked s asked : reads_as s asked -> unlocked s.
Proof.
  unfold reads_as. intros [_ M]%readback_exact i I. specialize (M i I).
  destruct (asked_at asked i); [exact (proj1 M) | exact (proj1 (legal_mode _ (proj1 M)))].
Qed.

(* All roles use the same addresses, including those in slots that are off. *)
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
Proof.
  intros F R. destruct (fixed_slots f L F) as [v H].
  destruct (H RoleA) as (a & A & _). destruct (H r) as (c & C & P & _ & M & W).
  unfold switch_bytes, switch_values. rewrite C, A. cbn [fst snd]. intros G T.
  assert (K : forall i, 0 <= i < 8 -> legal_config (vec_access_dec c i) = true /\ value_kept (vec_access_dec v i)).
  { intros i I. destruct (nth_error window_parts (Z.to_nat i)) as [p |] eqn:E.
    - specialize (P _ _ E). rewrite Z2Nat.id in P by lia. destruct P as [-> B].
      split; [apply legal_needed; eauto | apply encode_exact in B as (_ & B & _); exact B].
    - apply nth_error_None in E. change (length window_parts) with 8%nat in E. lia. }
  destruct (switch_installs mem s b _ _ ra clock index R G K T) as [[t D] _].
  exists t. split; [exact D |]. split; [exact W |].
  assert (B : reads_as t (window_settings L r)).
  { destruct D as (_ & _ & _ & [Lw Hi] & _). apply readback_exact in M as [N M].
    apply readback_exact. split; [exact N |]. intros i I. change sys_pmp_count with 16 in I.
    fold (slot_byte t i) (slot_value t i). destruct (Z.lt_ge_cases i 8).
    - destruct (Lw i ltac:(lia)) as [-> ->]. apply M, I.
    (* The upper slots are off. Their old addresses do not matter. *)
    - rewrite Hi by lia. unfold asked_at. rewrite nth_overflow by (change (length _) with 8%nat; lia).
      repeat split; reflexivity. }
  split; [exact B |]. intros p width op j N J X.
  pose proof (window_exact f L r _ t p width op F W B N) as E.
  destruct (within_part L r op (address_value p) (Z.to_N width)); [| exact E]. exfalso. apply X.
  exact (window_bytes f L r _ t p width op F W B N E j J).
Qed.

Print Assumptions accepted_unlocked.
Print Assumptions switch_role.
