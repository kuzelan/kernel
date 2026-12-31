(* K1.11. Every call at a failure loop jumps to itself or traps to the wrapper loop. *)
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
From K1 Require Import Masked Routine Stuck PmpCalls SwitchCode SwitchCheck.
From K1 Require Import CommitCode CommitSteps MachineException DeniedFetch.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition commit_loop mem s a := InRam a /\ (may_fetch s a -> read_le32 mem a = 0x6f).
Definition commit_guard mem s b :=
  commit_loop mem s (b + 84) /\ register_lookup mtvec s = Z_to_bv 64 (b + 84).
Definition Contained mem s b :=
  commit_guard mem s b /\ (Masked s (b + 84) \/ (Masked s (b + 216) /\ commit_loop mem s (b + 216))).
Definition commit_stays mem s b := forall clock i n, (forall j, clocked (clock j)) ->
  exists t, commit_after mem clock i s n = Some t /\ Contained mem t b /\ commit_kept s t /\
  let j := i + Z.of_nat n in exists a u es, (a = b + 84 \/ a = b + 216) /\ Masked t a /\
    serve_run mem (updated (clock j) t) (try_step j false) = Some (false, u, es) /\
    ((may_fetch t a /\ buses es = [bus_event a (Z_to_bv 32 0x6f)] /\ Masked u a) \/
     (fetch_denied t a /\ buses es = [] /\ Masked u (b + 84))).
Definition commit_branch mem s b o :=
  InRam (b + o) /\
  (may_fetch s (b + o) -> read_le32 mem (b + o) = nth (Z.to_nat (o / 4)) commit_words 0 /\
    (o <> 64 -> commit_loop mem s (b + 216))) /\
  ((o = 64 /\ held s 5 <> held s 28) \/
   exists r, In (o,r) [(136,5); (144,0); (152,10); (160,11); (168,12); (176,13);
                       (184,14); (192,15); (200,16); (208,17)] /\ held s 7 <> held s r).

(* A word needed after the call was already fetchable before it. *)
Lemma commit_loop_kept mem s t a : commit_pmp s t -> commit_loop mem s a -> commit_loop mem t a.
Proof.
  intros [C P] [A W]. split; [exact A |]. intros G.
  apply W. exact (fetch_same t s a (eq_sym C) (eq_sym P) G).
Qed.

(* Taken branches and jumps only change the bookkeeping registers. *)
Lemma commit_guard_frame mem s t b : commit_guard mem s b -> frame s t bookkept ->
  commit_guard mem t b /\ commit_kept s t.
Proof.
  intros [L V] F. pose proof (commit_kept_frame _ _ F) as K. split; [| exact K]. split.
  - exact (commit_loop_kept _ _ _ _ (proj1 K) L).
  - rewrite F by (cbn; intuition discriminate). exact V.
Qed.

(* A denied fetch can be anywhere in RAM, including at the vector itself. *)
Lemma contained_denial mem s b clock i : commit_guard mem s b -> (forall j, clocked (clock j)) ->
  forall a, Masked s a -> InRam a -> fetch_denied s a ->
    exists t es, serve_run mem (updated (clock i) s) (try_step i false) = Some (false, t, es) /\
      buses es = [] /\ Contained mem t b /\ Masked t (b + 84) /\ commit_kept s t.
Proof.
  intros [L V] C a M R D.
  destruct (denied_call mem s a i _ _ M R D (C i) (proj1 L) V) as (t & es & X & B & T & W & K).
  exists t, es. split; [exact X |]. split; [exact B |]. split; [| exact (conj T K)].
  split; [| left; exact T]. exact (conj (commit_loop_kept _ _ _ _ (proj1 K) L) W).
Qed.

(* Keep the bus observation of this call as well as the premises for the next one. *)
Lemma contained_next mem s b clock i : Contained mem s b -> (forall j, clocked (clock j)) ->
  exists a t es, (a = b + 84 \/ a = b + 216) /\ Masked s a /\
    serve_run mem (updated (clock i) s) (try_step i false) = Some (false, t, es) /\
    Contained mem t b /\ commit_kept s t /\
    ((may_fetch s a /\ buses es = [bus_event a (Z_to_bv 32 0x6f)] /\ Masked t a) \/
     (fetch_denied s a /\ buses es = [] /\ Masked t (b + 84))).
Proof.
  intros [G P] C.
  assert (exists a, (a = b + 84 \/ a = b + 216) /\ Masked s a /\ commit_loop mem s a) as (a & A & M & L).
  { destruct P as [M | [M L]].
    - exists (b + 84). exact (conj (or_introl eq_refl) (conj M (proj1 G))).
    - exists (b + 216). exact (conj (or_intror eq_refl) (conj M L)). }
  destruct (fetch_cases s a (proj1 L)) as [H | D].
  - destruct (stays_stuck mem a clock 1 C s i) as (t & X & S & F).
    { constructor; [exact M | exact (proj1 L) | exact (proj2 L H) | exact H]. }
    destruct (commit_guard_frame _ _ _ _ G F) as [Gt K].
    pose proof (stuck_masked _ _ _ S) as T.
    assert (U : Contained mem t b).
    { split; [exact Gt |]. destruct A as [-> | ->]; [left; exact T |].
      right. exact (conj T (commit_loop_kept _ _ _ _ (proj1 K) L)). }
    cbn [List.repeat Follows] in X.
    destruct X as (_ & ws & n & (es & X & _ & B & _) & _ & _ & _ & ->).
    eexists a, _, es. split; [exact A |]. split; [exact M |]. split; [exact X |].
    split; [exact U |]. split; [exact K |]. left. exact (conj H (conj B T)).
  - destruct (contained_denial mem s b clock i G C a M (proj1 L) D) as (t & es & X & B & U & T & K).
    exists a, t, es. split; [exact A |]. split; [exact M |]. split; [exact X |].
    split; [exact U |]. split; [exact K |]. right. exact (conj D (conj B T)).
Qed.

(* The clock index advances even when the fetch failed. *)
Theorem contained_stays mem s b : Contained mem s b -> commit_stays mem s b.
Proof.
  intros H clock i n C. revert s i H. induction n as [| n IH]; intros s i H.
  - exists s. split; [reflexivity |]. split; [exact H |]. split; [repeat split; reflexivity |].
    destruct (contained_next mem s b clock (i + Z.of_nat 0) H C) as (a & t & es & A & M & X & _ & _ & B).
    exists a, t, es. exact (conj A (conj M (conj X B))).
  - destruct (contained_next mem s b clock i H C) as (a & u & es & _ & _ & X & U & K & _).
    destruct (IH u (i + 1) U) as (t & Y & T & J & B).
    exists t. cbn [commit_after]. rewrite X. split; [exact Y |]. split; [exact T |].
    split; [exact (commit_kept_trans _ _ _ K J) |].
    replace (i + Z.of_nat (S n)) with (i + 1 + Z.of_nat n) by lia. exact B.
Qed.

(* Unequal operands at 64 lead straight to the wrapper loop. This branch never needs the word at 216. *)
Lemma contained_wrong mem s b clock i : commit_guard mem s b -> (forall j, clocked (clock j)) ->
  Masked s (b + 64) -> InRam (b + 64) -> read_le32 mem (b + 64) = commit_word 16 ->
  may_fetch s (b + 64) -> held s 5 <> held s 28 ->
  exists t, commit_after mem clock i s 1 = Some t /\ Contained mem t b /\ commit_kept s t.
Proof.
  intros G C M R W P D. assert (B : b + 64 + 20 = b + 84) by lia.
  destruct (goes_to mem s _ _ _ (b + 84) clock i M R (commit_encodes 16 ltac:(lia)) W P C)
    as (t & F & T & X).
  { intros u H Pc.
    destruct (pmp_compare mem u (b + 64) 20 5 28 ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(rewrite B; exact (proj1 (proj1 G))) Pc) as [n N].
    rewrite (pmp_held s u 5 [] ltac:(lia) H ltac:(tauto)), (pmp_held s u 28 [] ltac:(lia) H ltac:(tauto)), B in N.
    destruct (eq_vec (n := 64) (held s 5) (held s 28)) eqn:E; [apply eq_vec_true_iff in E; contradiction |].
    exists n. exact N. }
  destruct (commit_guard_frame _ _ _ _ G F) as [Gt K].
  exists t. split; [| exact (conj (conj Gt (or_introl T)) K)].
  exact (follows_after _ _ _ _ _ _ _ (X [] _ t (conj T eq_refl))).
Qed.

(* A failed comparison of the switch branches to 216 even when the next fetch there will fail. The one at 64 goes
   to stop. *)
Theorem contained_branch mem s b clock i : commit_guard mem s b -> (forall j, clocked (clock j)) ->
  forall o, Masked s (b + o) -> commit_branch mem s b o ->
    exists t, commit_after mem clock i s 1 = Some t /\ Contained mem t b /\ commit_kept s t.
Proof.
  intros G C o M (R & W & D).
  destruct (fetch_cases s (b + o) R) as [P | H].
  2: { destruct (contained_denial mem s b clock i G C _ M R H) as (t & es & X & _ & U & _ & K).
    exists t. cbn [commit_after]. rewrite X. exact (conj eq_refl (conj U K)). }
  destruct (W P) as [A L]. destruct D as [[-> D] | (r & I & D)].
  { exact (contained_wrong mem s b clock i G C M R A P D). }
  assert (0 <= r < 32 /\ 136 <= o <= 208 /\
    Encodes (commit_word (Z.to_nat (o / 4))) (BTYPE (Z_to_bv 13 (216 - o), xreg r, xreg 7, BNE))) as (Q & J & E).
  { cbn [In] in I. repeat destruct I as [I | I]; [.. | contradiction].
    all: injection I as <- <-; split; [lia |]; split; [lia |].
    all: match goal with |- Encodes (commit_word ?k) _ => exact (commit_encodes k ltac:(cbn; lia)) end. }
  specialize (L ltac:(lia)). assert (B : b + o + (216 - o) = b + 216) by lia.
  destruct (switch_bne mem s (b + o) _ (216 - o) r clock i Q ltac:(lia) R
    ltac:(rewrite B; exact (proj1 L)) E M A P C) as (t & X & F).
  destruct (eq_vec (n := 64) (held s 7) (held s r)) eqn:Y; [apply eq_vec_true_iff in Y; contradiction |].
  rewrite B in X. destruct (commit_guard_frame _ _ _ _ G F) as [Gt K].
  exists t. split; [exact (follows_after _ _ _ _ _ _ _ X) |]. split; [| exact K].
  split; [exact Gt |]. right. split; [exact (follows_last _ _ _ _ _ _ _ X) |].
  exact (commit_loop_kept _ _ _ _ (proj1 K) L).
Qed.

(* An exception with any cause, whatever the address that it interrupts. *)
Theorem contained_exception mem s b a e : commit_guard mem s b -> Masked s a ->
  exists t, commit_inject mem s e = Some t /\ Contained mem t b /\ Masked t (b + 84) /\ commit_kept s t.
Proof.
  intros [L V] M. destruct (machine_exception mem s a _ e M (proj1 L) V) as (t & X & T & W & K).
  exists t. split; [exact X |]. split; [| exact (conj T K)].
  split; [| left; exact T]. exact (conj (commit_loop_kept _ _ _ _ (proj1 K) L) W).
Qed.

Print Assumptions commit_loop_kept.
Print Assumptions commit_guard_frame.
Print Assumptions contained_denial.
Print Assumptions contained_next.
Print Assumptions contained_stays.
Print Assumptions contained_wrong.
Print Assumptions contained_branch.
Print Assumptions contained_exception.
