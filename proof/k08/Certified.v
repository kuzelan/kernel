From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps Round.
From K08 Require Import Decode.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* K0.8. What a trace of the certified states looks like, and what it decodes
   to. A register file as the 66 words an observer reads in Machine. *)
Definition slot_controls_word s k := fold_right (fun i high =>
  bv_unsigned (vec_access_dec (register_lookup pmpcfg_n s) (k + i)) + 256 * high) 0 [0; 1; 2; 3; 4; 5; 6; 7].
Definition observe s : list Z :=
  let word := fun q => bv_unsigned (register_lookup (R_bitvector_64 q) s) in
  [word PC; level (register_lookup cur_privilege s); 0;
   word x1; word x2; word x3; word x4; word x5; word x6; word x7; word x8; word x9; word x10; word x11;
   word x12; word x13; word x14; word x15; word x16; word x17; word x18; word x19; word x20; word x21;
   word x22; word x23; word x24; word x25; word x26; word x27; word x28; word x29; word x30; word x31;
   word mstatus; word mcause; word mepc; word mtval; word mscratch; word minstret;
   word mtvec; word mie; word mip; word misa; word mhartid; word menvcfg;
   bv_unsigned (register_lookup mcounteren s); bv_unsigned (register_lookup mcountinhibit s);
   slot_controls_word s 0; slot_controls_word s 8] ++
  map (fun i => bv_unsigned (vec_access_dec (register_lookup pmpaddr_n s) i))
    [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15].

Definition certified b v p : list (list Z) :=
  map (fun k => observe (after (firstn k (rows b AdvanceCase v p)) (start b v p))) (seq 0 10).

Lemma calls_firstn mem k : forall index p s rows,
  Calls mem index p s rows -> Calls mem index p s (firstn k rows).
Proof.
  induction k as [|k IH]; intros index p s [|row rest] C; try exact Logic.I.
  destruct C as [C R]. split; [exact C | exact (IH _ _ _ _ R)].
Qed.
Lemma no_mismatch checks : Forall (fun '(_, expected, observed) => expected = observed) checks ->
  find (fun '(_, expected, observed) => negb (expected =? observed)) checks = (None : option (Check * Z * Z)).
Proof.
  induction 1 as [|[[c e] o] rest E _ IH]; [reflexivity |]. cbn [find]. subst o. rewrite Z.eqb_refl. exact IH.
Qed.

(* Every state in the trace is reached by running that many calls. *)
Theorem certified_call b v p mem : Allowed b -> Loaded b AdvanceCase mem ->
  (forall k, (k <= 9)%nat -> exists t es,
    exec mem (start b v p) (calls 0 k) = Some (List.repeat false k, t, es) /\
    nth_error (certified b v p) k = Some (observe t)) /\
  List.length (certified b v p) = 10%nat /\
  decode (certified b v p) = OneCall (b + 4100) 291 (b + 4104).
Proof.
  intros A L. split; [|split; [reflexivity |]].
  - intros k K. pose proof (calls_firstn mem k _ _ _ _ (round_calls b AdvanceCase v p mem A L)) as C.
    destruct (calls_finish mem _ 0 p _ C) as (es & E & _).
    exists (after (firstn k (rows b AdvanceCase v p)) (start b v p)), es.
    split; [|do 10 (destruct k as [|k]; [reflexivity |]); lia].
    assert (List.length (firstn k (rows b AdvanceCase v p)) = k) as N by (rewrite length_firstn; cbn; lia).
    rewrite <- N at 1. rewrite E. do 3 f_equal. clear - K. do 10 (destruct k as [|k]; [reflexivity |]). lia.
  - assert (forall o, 0 <= o <= 8192 -> bv_unsigned (Z_to_bv 64 (b + o)) = b + o) as W
      by (intros o O; apply word_value; destruct A as (_ & Lo & Hi); unfold Word; lia).
    assert (forall o, 0 <= o <= 8188 -> next_word (b + o) = b + (o + 4)) as N
      by (intros o O; unfold next_word; rewrite Z.mod_small; destruct A as (_ & Lo & Hi); lia).
    assert (recorded (certified b v p) 8 f_pc = b + 4104) as R.
    { transitivity (bv_unsigned (Z_to_bv 64 (b + 4100 + 4))); [reflexivity |]. rewrite <- Z.add_assoc. apply W. lia. }
    unfold decode. change (well_formed (certified b v p)) with true. cbv iota. rewrite no_mismatch.
    + f_equal; [exact (W 4100 ltac:(lia)) | exact R].
    + repeat constructor; rewrite R.
      * transitivity (next_word (bv_unsigned (Z_to_bv 64 (b + 4100)))); [reflexivity |].
        rewrite W, N by lia. reflexivity.
      * rewrite N by lia. symmetry. exact (W 4108 ltac:(lia)).
Qed.

(* The free inputs of the theorem, taken from a recorded first state. The
   others are not recorded and no observed field depends on them. *)
Definition inputs_from (row : list Z) : InitialWords :=
  let word := fun i => Z_to_bv 64 (nth i row 0) in
  {| old_x := fun i => word (f_x (Z.to_nat i));
     old_hpm := fun _ => Z_to_bv 64 0;
     old_scratch := word 38%nat;
     old_cause := word f_mcause;
     old_tval := word 37%nat;
     old_cycle := Z_to_bv 64 0;
     old_instret := word 39%nat;
     old_time := Z_to_bv 64 0;
     old_next := Z_to_bv 64 0;
     old_increment := false |}.

Print Assumptions calls_firstn.
Print Assumptions no_mismatch.
Print Assumptions certified_call.
Check certified_call.
