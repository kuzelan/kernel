(* K1.5. Which rights may one entry give? *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d.
From K11 Require Import Shared.
From K1 Require Import Napot Representable.
Import ListNotations.
Local Open Scope Z_scope.

(* The check of a configuration byte. No lock, nothing in the two bits without a meaning, and OFF, R, RW or RX. *)
Definition legal_config (c : mword 8) : bool :=
  let has := Z.testbit (bv_unsigned c) in
  let read := has 0 in
  let write := has 1 in
  let execute := has 2 in
  negb (has 7) && negb (has 6) && negb (has 5) &&
  match pmpAddrMatchType_encdec_backwards (_get_Pmpcfg_ent_A c) with
  | OFF => negb (read || write || execute)
  | NAPOT => read && negb (write && execute)
  | TOR | NA4 => false
  end.
(* The byte for the entry of part p while role r runs. The rights are those of the shared table. *)
Definition config_for (r : Role) (p : Part) : mword 8 :=
  let may op := authorised r op (object_of p) in
  let read := may ReadOp in
  let write := may WriteOp in
  let execute := may ExecuteOp in
  Z_to_bv 8 (if read || write || execute then 0x18 + Z.b2z read + 2 * Z.b2z write + 4 * Z.b2z execute else 0).

(* The cases of the specification. The check: OFF, R, RW and RX. Then RW with execute, write without read, execute
   only, no right, a lock, bit 5, bit 6, TOR, NA4, and OFF with a right. The bytes: S and its scratch memory, S and the
   store, A and its code, A and the data of B, S and the kernel's scratch page. The five controls of K1.5 have to fail
   here. *)
Theorem config_answers :
  (map (fun c => legal_config (Z_to_bv 8 c))
     [0x00; 0x19; 0x1b; 0x1d; 0x1f; 0x1a; 0x1c; 0x18; 0x9b; 0x3b; 0x5b; 0x0b; 0x13; 0x01],
   map (fun '(r, p) => bv_unsigned (config_for r p))
     [(RoleS, DataPart RoleS); (RoleS, StorePart); (RoleA, CodePart RoleA); (RoleA, DataPart RoleB);
      (RoleS, Scratch)]) =
  ([true; true; true; true; false; false; false; false; false; false; false; false; false; false],
   [0x1b; 0x19; 0x1d; 0; 0]).
Proof. vm_compute. reflexivity. Qed.

Lemma every_config (P : mword 8 -> bool) :
  forallb (fun n => P (Z_to_bv 8 (Z.of_nat n))) (seq 0 256) = true -> forall c, P c = true.
Proof.
  rewrite forallb_forall. intros H c. pose proof (bv_unsigned_in_range _ c) as R.
  change (bv_modulus _) with 256 in R. specialize (H (Z.to_nat (bv_unsigned c))). rewrite Z2Nat.id in H by lia.
  replace c with (Z_to_bv 8 (bv_unsigned c) : mword 8); [apply H, in_seq; lia |].
  apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. exact R.
Qed.
Theorem legal_exact c : legal_config c = true <-> In c (map (Z_to_bv 8) [0x00; 0x19; 0x1b; 0x1d]).
Proof.
  split; [| intros H; repeat (destruct H as [<- | H]; [reflexivity |]); destruct H].
  set (four := map _ _). intros L.
  pose proof (every_config (fun c => negb (legal_config c) || existsb (eq_vec c) four) eq_refl c) as G.
  cbv beta in G. rewrite L in G. apply existsb_exists in G as (x & I & E). apply eq_vec_true_iff in E. subst x. exact I.
Qed.
Local Ltac each_legal H :=
  apply legal_exact in H; cbn [map In] in H; repeat (destruct H as [<- | H]); [.. | destruct H].

(* The three kinds of access that the profile has, as the model names them. *)
Definition access_of (op : AccessKind) : MemoryAccessType mem_payload :=
  match op with ReadOp => Load Data | WriteOp => Store Data | ExecuteOp => InstructionFetch tt end.
Theorem config_rights r op p :
  pmpCheckRWX (config_for r p) (access_of op) = Interface.Ret (authorised r op (object_of p)).
Proof. destruct r, op, p as [| | | | | | | | | [] | []]; reflexivity. Qed.
(* No byte is accepted that no role needs, and none is refused that a role needs. *)
Theorem legal_needed c : legal_config c = true <-> exists r p, config_for r p = c.
Proof.
  split.
  - intros H. each_legal H; [exists RoleS, Scratch | exists RoleS, StorePart | exists RoleS, (DataPart RoleS) |
      exists RoleS, (CodePart RoleS)]; reflexivity.
  - intros (r & p & <-). destruct r, p as [| | | | | | | | | [] | []]; reflexivity.
Qed.
Theorem legal_relation c : legal_config c = true ->
  let can op := pmpCheckRWX c (access_of op) = Interface.Ret true in
  (can WriteOp -> can ReadOp) /\ (can ExecuteOp -> can ReadOp) /\ ~ (can WriteOp /\ can ExecuteOp).
Proof.
  intros (r & p & <-)%legal_needed. cbv beta zeta. rewrite !config_rights.
  assert (T : forall b, Interface.Ret b = (Interface.Ret true : M bool) <-> b = true) by (intros []; split; congruence).
  rewrite !T. destruct r, p as [| | | | | | | | | [] | []]; cbn; intuition discriminate.
Qed.
Theorem legal_mode c : legal_config c = true -> pmpLocked c = false /\ (c = Z_to_bv 8 0 \/ napot_mode c).
Proof. intros H. each_legal H; (split; [reflexivity |]); [left | right ..]; reflexivity. Qed.
(* A role needs an entry only for a window, and K1.4 has a value for that one. *)
Theorem needed_entry f L r p : Fits f L ->
  config_for r p = Z_to_bv 8 0 \/ napot_mode (config_for r p) /\ representable_region (place_of L p) = true.
Proof.
  intros F. destruct (is_window p) eqn:W.
  - destruct (legal_mode (config_for r p)) as [_ [E | M]]; [apply legal_needed; eauto | left; exact E |].
    right. split; [exact M | exact (window_representable f L p F W)].
  - left. destruct r, p as [| | | | | | | | | [] | []]; discriminate W || reflexivity.
Qed.

(* What the model's write to an unlocked entry stores. *)
Local Ltac same_byte := vm_compute; lazymatch goal with |- Interface.Ret ?x = Interface.Ret ?y =>
  replace x with y by (apply bv_eq; reflexivity); reflexivity end.
Theorem legal_stored old c : pmpLocked old = false -> legal_config c = true -> pmpWriteCfg old c = Interface.Ret c.
Proof. intros U H. unfold pmpWriteCfg. rewrite U. each_legal H; same_byte. Qed.
(* The first two are changed without a sign. The others would be stored as they are, so only our check stops them. *)
Theorem stored_examples old : pmpLocked old = false ->
  map (fun c => pmpWriteCfg old (Z_to_bv 8 c)) [0x1a; 0x7d; 0x1f; 0x1c; 0x0b; 0x13; 0x9b] =
  map (fun c => Interface.Ret (Z_to_bv 8 c)) [0x18; 0x1d; 0x1f; 0x1c; 0x0b; 0x13; 0x9b].
Proof. intros U. unfold pmpWriteCfg. rewrite U. cbn [map]. repeat f_equal; same_byte. Qed.
(* OFF gives no right because the entry matches nothing. What User may do where no entry matches is for K1.9. *)
Theorem off_unmatched c p width v previous : pmpAddrMatchType_encdec_backwards (_get_Pmpcfg_ent_A c) = OFF ->
  pmpMatchAddr p width c v previous = Interface.Ret PMP_NoMatch.
Proof. intros O. destruct p. unfold pmpMatchAddr. rewrite O. reflexivity. Qed.

Print Assumptions config_answers.
Print Assumptions every_config.
Print Assumptions legal_exact.
Print Assumptions config_rights.
Print Assumptions legal_needed.
Print Assumptions legal_relation.
Print Assumptions legal_mode.
Print Assumptions needed_entry.
Print Assumptions legal_stored.
Print Assumptions stored_examples.
Print Assumptions off_unmatched.
