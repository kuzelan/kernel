(* K0.12. The generated decoder as an ordered list of alternatives. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* Try each alternative in order. The last one answers even if nothing matched. *)
Fixpoint first_of (l : list (M (option instruction))) (last : instruction) : M instruction :=
  match l with
  | [] => returnM last
  | [a] => Defs.bind a (fun o => returnM (match o with Some r => r | None => last end))
  | a :: rest => Defs.bind a (fun o => match o with Some r => returnM r | None => first_of rest last end)
  end.

Ltac links t :=
  lazymatch t with
  | Defs.bind ?a (fun o => match o with Some r => _ | None => ?rest end) => let l := links rest in constr:(a :: l)
  | Defs.bind ?a (fun o => returnM _) => constr:([a])
  | Defs.bind ?a ?f =>
      let a' := eval hnf in a in
      lazymatch a' with Ret ?v => let t' := eval cbv beta in (f v) in links t' end
  end.
Definition alternatives (w : mword 32) : list (M (option instruction)).
Proof.
  let t := eval cbv beta delta [encdec_backwards] zeta in (encdec_backwards w) in
  let l := links t in exact l.
Defined.
(* Rocq compares the list with the generated text, so no alternative can be lost. *)
Lemma encdec_chain w : encdec_backwards w = first_of (alternatives w) (ILLEGAL w).
Proof. reflexivity. Qed.

Print Assumptions encdec_chain.
