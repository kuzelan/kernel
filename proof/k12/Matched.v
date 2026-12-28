From Stdlib Require Import ZArith List.
From stdpp Require Import bitvector.definitions.
Require Import SailStdpp.Base.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects.
From K07 Require Import Steps.
From K12 Require Import Table Parts OneLoad Pair.
Import ListNotations.
Local Open Scope Z_scope.

(* Fixed before the control. Both calls complete, each in its only execution,
   and show the same. A load that retires never uses the trap vector. *)
Theorem matching_required : forall mem other b t p mpie s q n u index other_index,
  Allowed b -> b + 4096 <= p < b + 8192 -> p mod 4 = 0 -> t mod 4 = 0 ->
  Related b t p mpie mem other s q -> classify (read_le32 mem p) = Loads n u -> exists r v es r' v' es',
  Finishes mem index s r v es /\ Finishes other other_index q r' v' es' /\
  observed r' v' es' = observed r v es.
Proof.
  intros mem other b t p mpie s q n u index other_index A P D T R C.
  destruct (load_pair mem other b t p mpie n u s q index other_index A P D T R C)
    as (r & v & es & r' & v' & es' & F & F' & O & O' & _).
  exists r, v, es, r', v', es'. split; [exact F |]. split; [exact F' |]. rewrite O, O'. unfold outcome. cbv zeta.
  destruct (whole _ _ _).
  - reflexivity.
  - enough (Z_to_bv 64 (other_vector t) = Z_to_bv 64 t) as Vectors by (rewrite Vectors; reflexivity).
    clear. unfold other_vector. reflexivity.
Qed.

Print Assumptions matching_required.
Check matching_required.
