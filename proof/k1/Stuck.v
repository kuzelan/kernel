(* K1.8. The failure of the routine: a branch that goes to the last instruction, and the jump to itself there. *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps.
From K09 Require Import Loads Access Program.
From K10 Require Import Handler.
From K1 Require Import Masked Code Routine.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* The minimum: Machine mode at a with MIE clear, the word of the jump to itself at a, and a check that lets Machine
   mode fetch it. The PMP registers may hold anything that allows this fetch, locks included. *)
Record Stuck (mem : ram) (s : regstate) (a : Z) : Prop := {
  stuck_masked : Masked s a;
  stuck_place : InRam a;
  stuck_word : read_le32 mem a = 0x0000006f;
  stuck_fetch : may_fetch s a
}.
(* One call whose instruction does no more than to choose the next address. *)
Lemma goes_to mem s a w inst target clock index :
  Masked s a -> InRam a -> Encodes w inst -> read_le32 mem a = w -> may_fetch s a -> (forall j, clocked (clock j)) ->
  (forall u, frame s u bookkept -> register_lookup PC u = Z_to_bv 64 a ->
    exists n, Serves mem u (execute inst) (Retire_Success tt) [put_reg nextPC (Z_to_bv 64 target)] [] n) ->
  exists t, frame s t bookkept /\ Masked t target /\
    forall rest final u, Follows mem clock (index + 1) t rest final u ->
      Follows mem clock index s ((a, w, []) :: rest) final u.
Proof.
  intros M R E W G Ck Ex.
  destruct (masked_call mem s a w inst index [put_reg nextPC (Z_to_bv 64 target)] target (clock index)
    M R E W G (Ck index)) as (ws & n & X & Fi & F & Mt & Ti).
  { cbn. tauto. }
  { intros u Fu Pc _. exact (Ex u Fu Pc). }
  { cbn [updated List.fold_left projT1 projT2 put_reg]. apply register_lookup_set. }
  exists (updated ws (updated (clock index) s)). split; [| split; [exact Mt |]].
  - intros r J. rewrite F by exact J. apply updated_elsewhere. intros [<- | []]. apply J. cbn. tauto.
  - intros rest final u Fo. split; [exact M |]. exists ws, n. exact (conj X (conj Fi (conj Ti Fo))).
Qed.

(* After every number of further calls the hart is still there, and the PMP registers are the same. *)
Theorem stays_stuck mem a clock n : (forall j, clocked (clock j)) -> forall s index, Stuck mem s a -> exists t,
  Follows mem clock index s (List.repeat (a, 0x0000006f, []) n) a t /\ Stuck mem t a /\ frame s t bookkept.
Proof.
  intros Ck. induction n as [| n IH]; intros s index S.
  - exists s. split; [split; [apply S | reflexivity] |]. split; [exact S | intros r _; reflexivity].
  - destruct S as [M R W G].
    destruct (goes_to mem s a 0x0000006f (jump_by 0) a clock index M R stay_encodes W G Ck) as (t & F & Mt & Fo).
    { intros u _ Pc. exists 3%nat. apply performs_serves. pose proof (does_jump mem u a 0 (or_introl eq_refl)) as J.
      rewrite Z.add_0_r in J. exact (J R Pc). }
    destruct (IH t (index + 1)) as (u & Fu & Su & Gu).
    { constructor; [exact Mt | exact R | exact W |]. apply (fetch_same s);
        [apply F; cbn; intuition discriminate .. | exact G]. }
    exists u. split; [exact (Fo _ _ _ Fu) |]. split; [exact Su |]. intros r J. rewrite Gu by exact J. exact (F r J).
Qed.

(* From a branch whose two values differ, one call leads there. The word number 8 compares the byte in its lane with t1,
   and the word number 10 the address with a0. *)
Theorem branch_fails mem s b i k clock index :
  (k = 8%nat /\ register_lookup x7 s <> register_lookup x6 s \/
   k = 10%nat /\ register_lookup x7 s <> register_lookup x10 s) ->
  0 <= i < sys_pmp_count -> InRam (b + 4 * Z.of_nat k) -> InRam (b + 48) ->
  read_le32 mem (b + 4 * Z.of_nat k) = slot_word i k -> read_le32 mem (b + 48) = 0x0000006f ->
  Masked s (b + 4 * Z.of_nat k) -> may_fetch s (b + 4 * Z.of_nat k) -> may_fetch s (b + 48) ->
  (forall j, clocked (clock j)) ->
  exists t, Follows mem clock index s [(b + 4 * Z.of_nat k, slot_word i k, [])] (b + 48) t /\ Stuck mem t (b + 48) /\
    frame s t bookkept.
Proof.
  intros D I R R' W W' M G G' Ck. change sys_pmp_count with 16 in I.
  assert (exists inst, nth_error (slot_code i) k = Some (slot_word i k, inst) /\
    forall u, frame s u bookkept -> register_lookup PC u = Z_to_bv 64 (b + 4 * Z.of_nat k) ->
      exists n, Serves mem u (execute inst) (Retire_Success tt) [put_reg nextPC (Z_to_bv 64 (b + 48))] [] n)
    as (inst & N & Ex).
  { destruct D as [[-> D] | [-> D]]; eexists; (split; [reflexivity |]); intros u F Pc.
    - replace (b + 48) with (b + 4 * Z.of_nat 8 + 16) in * by lia.
      destruct (does_compare mem u (b + 4 * Z.of_nat 8) 16 (register_lookup x7 s) (register_lookup x6 s) 6 R') as [n X];
        [left; repeat split; apply (F (R_bitvector_64 x6)); cbn; intuition discriminate | exact Pc |
         apply (F (R_bitvector_64 x7)); cbn; intuition discriminate |].
      rewrite decide_False in X by exact D. exists n. exact X.
    - replace (b + 48) with (b + 4 * Z.of_nat 10 + 8) in * by lia.
      destruct (does_compare mem u (b + 4 * Z.of_nat 10) 8 (register_lookup x7 s) (register_lookup x10 s) 10 R')
        as [n X];
        [right; repeat split; apply (F (R_bitvector_64 x10)); cbn; intuition discriminate | exact Pc |
         apply (F (R_bitvector_64 x7)); cbn; intuition discriminate |].
      rewrite decide_False in X by exact D. exists n. exact X. }
  destruct (goes_to mem s _ _ inst (b + 48) clock index M R
    (proj1 (Forall_forall _ _) (slot_encodes i I) _ (nth_error_In _ _ N)) W G Ck Ex)
    as (t & F & Mt & Fo).
  exists t. split; [apply Fo; split; [exact Mt | reflexivity] |]. split; [| exact F].
  constructor; [exact Mt | exact R' | exact W' |]. apply (fetch_same s);
    [apply F; cbn; intuition discriminate .. | exact G'].
Qed.

Print Assumptions goes_to.
Print Assumptions stays_stuck.
Print Assumptions branch_fails.
