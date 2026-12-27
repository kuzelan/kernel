From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture.
From K06 Require Import Replies.
From K07 Require Import Steps Round.
From K08 Require Import Decode Certified Traces.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* K0.8. The two recorded QEMU runs. Each base comes from its linked file and
   never from the recording. Memory is 1,024 words from the base. *)
Record Run := { run_base : Z; run_file : File; run_trace : list (list Z); run_before : list Z; run_after : list Z }.
Definition runs : list Run :=
  map (fun '((b, f), (trace, before, after)) =>
    {| run_base := b; run_file := f; run_trace := trace; run_before := before; run_after := after |})
  (combine linked [(first_trace, first_before, first_after); (second_trace, second_before, second_after)]).

Definition recorded_byte words o := nth (Z.to_nat (o / 8)) words 0 / 256 ^ (o mod 8) mod 256.
Definition recorded_ram b words : ram := fun a => Z_to_bv 8 (recorded_byte words (a - b)).
Definition offsets := map Z.of_nat (seq 0 (Z.to_nat 8192)).
Definition program_recorded f words := forallb (fun o =>
  match file_at f o with Some x => bv_unsigned x =? recorded_byte words o | None => true end) offsets.
Definition same_words (before after : list Z) :=
  match first_field 0 before after with None => Z.of_nat (length before) =? 1024 | Some _ => false end.

Definition verdict run := decode (run_trace run).
Definition difference run :=
  first_difference 0 (certified (run_base run) (inputs_from (hd [] (run_trace run))) true) (run_trace run).
Eval vm_compute in map verdict runs.
Eval vm_compute in map difference runs.

(* Fixed before the control and checked in this order. *)
Theorem observed_program :
  map (fun run => program_recorded (run_file run) (run_before run) && program_recorded (run_file run) (run_after run)
    && same_words (run_before run) (run_after run))%bool runs = [true; true].
Proof.
  vm_compute. reflexivity.
Qed.
Theorem observed_call_required :
  map verdict runs = map (fun run => OneCall (run_base run + 4100) 291 (run_base run + 4104)) runs.
Proof.
  vm_compute. reflexivity.
Qed.
Theorem observed_states_certified : map difference runs = [None; None].
Proof.
  vm_compute. reflexivity.
Qed.

(* One altered observation at a time, in both recorded traces. *)
Definition replaced {A} k (v : A) row := firstn k row ++ v :: skipn (S k) row.
Definition altered k i (v : Z) trace := replaced k (replaced i v (nth k trace [])) trace.
Definition challenges run :=
  let trace := run_trace run in let retired := recorded trace 3 39 in
  (map decode [altered 3 f_mcause 2 trace; altered 8 f_privilege 3 trace; altered 4 f_privilege 0 trace;
     altered 8 f_pc (recorded trace 2 f_pc) trace; altered 8 (f_x 5) 43 trace;
     firstn 9 trace; replaced 9 (firstn 65 (nth 9 trace [])) trace],
   map (fun t => difference {| run_base := run_base run; run_file := run_file run; run_trace := t;
       run_before := []; run_after := [] |})
     [altered 3 39%nat (retired + 1) trace; altered 0 50%nat 0 trace;
      firstn 9 trace; replaced 9 (firstn 65 (nth 9 trace [])) trace]).
Theorem observed_challenges : map challenges runs = map (fun run =>
  let call := run_base run + 4100 in let retired := recorded (run_trace run) 3 39 in
  ([Mismatch Cause 8 2; Mismatch Privileges 0 3; Mismatch Privileges 3 0; Mismatch ResumedPC (call + 4) call;
    Mismatch CallerRegister 42 43; Malformed; Malformed],
   [Some (3%nat, 39%nat, Some retired, Some (retired + 1));
    Some (0%nat, 50%nat, Some (run_base run / 4 + 1535), Some 0);
    Some (9%nat, 0%nat, None, None); Some (9%nat, 65%nat, Some 0, None)])) runs.
Proof.
  vm_compute. reflexivity.
Qed.

(* The recorded memory meets the premise of the theorem, so recorded state k
   is what k calls of the model leave from the recorded inputs. *)
Lemma recorded_holds b f words : program_recorded f words = true -> Holds b f (recorded_ram b words).
Proof.
  intros P o x E. unfold recorded_ram. replace (b + o - b) with o by lia.
  destruct (Z.lt_ge_cases o 0) as [N | N]; [|destruct (Z.lt_ge_cases o 8192) as [U | U]].
  1, 3: rewrite (proj1 (proj2 (file_layout 0 f (fun _ => Z_to_bv 8 0))) o ltac:(lia)) in E; discriminate.
  apply (proj1 (forallb_forall _ _)) with (x := o) in P.
  - rewrite E in P. apply Z.eqb_eq in P. rewrite <- P. apply bv_eq. apply Z_to_bv_small, bv_unsigned_in_range.
  - apply in_map_iff. exists (Z.to_nat o). split; [lia | apply in_seq; lia].
Qed.
Lemma no_difference i row other : first_field i row other = None -> row = other.
Proof.
  revert i other. induction row as [|v row IH]; intros i [|w other]; cbn [first_field]; try discriminate; [reflexivity |].
  destruct (Z.eqb_spec v w) as [->|]; [|discriminate]. intro E. rewrite (IH _ _ E). reflexivity.
Qed.
Lemma no_trace_difference k trace other : first_difference k trace other = None -> trace = other.
Proof.
  revert k other. induction trace as [|row trace IH]; intros k [|row' other]; cbn [first_difference]; try discriminate; [reflexivity |].
  destruct (first_field 0 row row') as [[[i v] w]|] eqn:E; [discriminate |].
  intro R. rewrite (no_difference _ _ _ E), (IH _ _ R). reflexivity.
Qed.
Theorem recorded_runs_certified : Forall (fun run => forall k, (k <= 9)%nat -> exists t es,
  exec (recorded_ram (run_base run) (run_before run)) (start (run_base run) (inputs_from (hd [] (run_trace run))) true)
    (calls 0 k) = Some (List.repeat false k, t, es) /\ nth_error (run_trace run) k = Some (observe t)) runs.
Proof.
  pose proof observed_program as P. pose proof observed_states_certified as D.
  assert (forall b f, In (b, f) linked -> file_case f = Some AdvanceCase) as C.
  { intros b f [I | [I | []]]; injection I as <- <-; vm_compute; reflexivity. }
  assert (Forall (fun run => In (run_base run, run_file run) linked) runs) as I
    by (constructor; [left; reflexivity | constructor; [right; left; reflexivity | constructor]]).
  assert (forall run, program_recorded (run_file run) (run_before run) = true -> In (run_base run, run_file run) linked ->
    difference run = None -> forall k, (k <= 9)%nat -> exists t es,
      exec (recorded_ram (run_base run) (run_before run)) (start (run_base run) (inputs_from (hd [] (run_trace run))) true)
        (calls 0 k) = Some (List.repeat false k, t, es) /\ nth_error (run_trace run) k = Some (observe t)) as One.
  { intros run H K E k N. destruct (file_words _ _ _ K (recorded_holds _ _ _ H)) as (c & F & _ & A & L).
    rewrite (C _ _ K) in F. injection F as <-.
    destruct (proj1 (certified_call _ (inputs_from (hd [] (run_trace run))) true _ A L) k N) as (t & es & X & O).
    rewrite (no_trace_difference _ _ _ E) in O. exists t, es. split; [exact X | exact O]. }
  revert P D I. generalize runs. intros [|r1 [|r2 [|r3 l]]]; try discriminate. cbn [map]. intros P D I.
  injection P as P1 P2. injection D as D1 D2. rewrite !Bool.andb_true_iff in P1, P2.
  inversion I as [|? ? I1 J]. inversion J as [|? ? I2 _].
  constructor; [apply One; tauto | constructor; [apply One; tauto | constructor]].
Qed.
Print Assumptions observed_program.
Print Assumptions observed_call_required.
Print Assumptions observed_states_certified.
Print Assumptions observed_challenges.
Print Assumptions recorded_holds.
Print Assumptions no_difference.
Print Assumptions no_trace_difference.
Print Assumptions recorded_runs_certified.
Check observed_program.
Check observed_call_required.
Check observed_states_certified.
Check observed_challenges.
Check recorded_runs_certified.
