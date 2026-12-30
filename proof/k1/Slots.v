(* K1.7. The model's check of a data load, a data store or an instruction fetch uses only the first 16 entries. *)
From Stdlib Require Import NArith ZArith Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d.
From K1 Require Import Rights.
Local Open Scope Z_scope.

(* What a program of the model returns if it only reads registers and these hold s: a value, or the exception with which
   it ends. None if it does anything else. *)
Fixpoint result_in {E A} (s : regstate) (m : Defs.monad E A) : option (A + E) :=
  match m with
  | Interface.Ret x => Some (inl x)
  | Interface.Next o k =>
      match o in Interface.outcome _ T return (T -> option (A + E)) -> option (A + E) with
      | Interface.RegRead r _ => fun go => go (register_lookup r s)
      | Interface.ExtraOutcome e => fun _ => Some (inr e)
      | _ => fun _ => None
      end (fun x => result_in s (k x))
  end.
(* With the model's grain, the match test answers for every mode. *)
Lemma match_total p width c v previous : exists answer, pmpMatchAddr p width c v previous = Interface.Ret answer.
Proof.
  destruct p. unfold pmpMatchAddr. destruct (pmpAddrMatchType_encdec_backwards _); cbn; eauto.
Qed.
Lemma result_bind {E A B} s (m : Defs.monad E A) (f : A -> Defs.monad E B) :
  result_in s (Defs.bind m f) =
  match result_in s m with Some (inl x) => result_in s (f x) | Some (inr e) => Some (inr e) | None => None end.
Proof. unfold Defs.bind. induction m as [x | T o k IH]; [reflexivity |]. destruct o; cbn; auto. Qed.
Lemma result_catch {A E} s (m : Defs.monadR A E A) :
  result_in s (Defs.catch_early_return m) =
  match result_in s m with
  | Some (inl x) | Some (inr (inl x)) => Some (inl x) | Some (inr (inr e)) => Some (inr e) | None => None end.
Proof.
  unfold Defs.catch_early_return. induction m as [x | T o k IH]; [reflexivity |].
  destruct o; cbn; auto. lazymatch goal with r : _ + _ |- _ => destruct r; reflexivity end.
Qed.
(* Two states with the same first 16 entries. The check has an answer in both, and it is the same. Nothing here says
   which one, because priority, no match and partial matches are for K1.9. *)
Theorem later_unused s s' p width op priv :
  (forall i, 0 <= i < sys_pmp_count ->
    vec_access_dec (register_lookup pmpcfg_n s) i = vec_access_dec (register_lookup pmpcfg_n s') i /\
    vec_access_dec (register_lookup pmpaddr_n s) i = vec_access_dec (register_lookup pmpaddr_n s') i) ->
  exists answer, result_in s (pmpCheck p width (access_of op) priv) = Some (inl answer) /\
    result_in s' (pmpCheck p width (access_of op) priv) = Some (inl answer).
Proof.
  intros H. unfold pmpCheck. change (sys_pmp_count =? 0) with false. cbv iota zeta.
  rewrite !result_catch. unfold Defs.bind0. rewrite !result_bind. change (sys_pmp_count - 1) with 15.
  unfold Defs.foreach_ZM_up. change (S (Z.abs_nat (0 - 15))) with 16%nat.
  set (body := fun (i : Z) (_ : unit) => _).
  assert (R : forall t i, result_in t (Defs.liftR (R := option ExceptionType) (pmpReadAddrReg i)) =
    Some (inl (vec_access_dec (register_lookup pmpaddr_n t) i))) by reflexivity.
  assert (G : forall t,
    result_in t (Defs.liftR (R := option ExceptionType) (E := exception) (Defs.read_reg pmpcfg_n)) =
    Some (inl (register_lookup pmpcfg_n t))) by reflexivity.
  change sys_pmp_count with 16 in H.
  assert (B : forall i, 0 <= i < 16 -> exists o, result_in s (body i tt) = Some o /\
    result_in s' (body i tt) = Some o /\ match o with inr (inr _) => False | _ => True end).
  { intros i I. unfold body. cbv beta. rewrite !result_bind.
    assert (P : exists v, forall t, t = s \/ t = s' -> result_in t (if i >? 0 then Defs.liftR (pmpReadAddrReg (i - 1))
      else Defs.returnR (option ExceptionType) (zeros' 64)) = Some (inl v)).
    { destruct (Z.gtb_spec i 0); [| eexists; intros t _; reflexivity].
      eexists. intros t [-> | ->]; rewrite R; [reflexivity |]. do 2 f_equal. symmetry. apply H. lia. }
    destruct P as [v P]. rewrite !P by auto. destruct (H i I) as [C A].
    rewrite !result_bind, !G, !result_bind, !R, C, A.
    destruct (match_total p (to_bits 64 width) (vec_access_dec (register_lookup pmpcfg_n s') i)
      (vec_access_dec (register_lookup pmpaddr_n s') i) v) as [m ->].
    destruct m, op; cbn; eauto; (destruct (eq_vec _ _); [| destruct (_ && _)]; cbn; eauto). }
  assert (L : forall n i, 0 <= i -> exists o, result_in s (Defs.foreach_ZM_up' i 15 1 n tt body) = Some o /\
    result_in s' (Defs.foreach_ZM_up' i 15 1 n tt body) = Some o /\ match o with inr (inr _) => False | _ => True end).
  { induction n as [| n IH]; intros i I; cbn [Defs.foreach_ZM_up'];
      (destruct (Z.leb_spec i 15); [| cbn; eauto]); [cbn; eauto |].
    rewrite !result_bind. destruct (B i ltac:(lia)) as (o & -> & -> & O).
    destruct o as [[] | [a | e]]; [| eauto | destruct O].
    apply IH. lia. }
  destruct (L 16%nat 0 ltac:(lia)) as (o & -> & -> & O). destruct o as [[] | [a | e]]; [| eauto | destruct O].
  destruct (generic_eq priv Machine), op; cbn; eauto.
Qed.

Print Assumptions match_total.
Print Assumptions result_bind.
Print Assumptions result_catch.
Print Assumptions later_unused.
