(* K0.12. What a load shows, as a function of what User may read, and two
   machines that agree on that and differ in the rest. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps.
From K09 Require Import Loads Access Fault Program.
From K12 Require Import Table Partition Supply Split Guard Parts Registers Execute OneLoad.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* The observation. x1 to x31 are in order. *)
Record Observation := Observe {
  seen_result : Step;
  seen_bus : list k05_event;
  seen_pc : bv 64;
  seen_mode : Privilege;
  seen_status : bv 64;
  seen_registers : list (bv 64);
  seen_trap : list (bv 64)
}.
Definition register_numbers := map Z.of_nat (seq 1 31).
Definition observed (r : Step) (v : regstate) (es : list k05_event) : Observation :=
  Observe r (buses es) (register_lookup PC v) (register_lookup cur_privilege v) (register_lookup mstatus v)
    (map (held v) register_numbers)
    (match r with
     | Step_Execute (Trap _, _) => [register_lookup mcause v; register_lookup mepc v; register_lookup mtval v;
         register_lookup mtval2 v; register_lookup mtinst v]
     | _ => [] end).
(* The specification's outcome. x gives the integer registers before the load. *)
Definition outcome b t p (mpie : bool) n u (x : Z -> bv 64) (mem : ram) : Observation :=
  let w := read_le32 mem p in
  let a := (bv_unsigned (x (source w)) + signed_offset (offset w)) mod 2^64 in
  let bus := bus_event p (Z_to_bv 32 w) :: readings mem a (part n a) (Z.to_nat (pieces b a n)) in
  let result := Step_Execute (carried_out b a n (Z_to_bv 64 p), info false w (load_inst w n u)) in
  if whole b a n
  then Observe result bus (Z_to_bv 64 (p + 4)) User (status mpie false false false)
    (map (fun k => if k =? dest w then load_value u mem a n else x k) register_numbers) []
  else Observe result bus (Z_to_bv 64 t) Machine trapped (map x register_numbers)
    [Z_to_bv 64 5; Z_to_bv 64 p; Z_to_bv 64 (blamed b a); Z_to_bv 64 0; Z_to_bv 64 0].

(* It depends on the 31 registers and on the bytes of the window only. *)
Definition same_window b (mem other : ram) := forall a, b + 4096 <= a < b + 8192 -> other a = mem a.
Lemma read_le_same mem other a n : (forall i, 0 <= i < Z.of_nat n -> other (a + i) = mem (a + i)) ->
  read_le other a n = read_le mem a n.
Proof.
  revert a. induction n as [|n IH]; intros a H; [reflexivity |]. cbn [read_le].
  pose proof (H 0 ltac:(lia)) as E. rewrite Z.add_0_r in E. rewrite E. do 2 f_equal. apply IH.
  intros i I. replace (a + 1 + i) with (a + (1 + i)) by lia. apply H. lia.
Qed.
Lemma part_known n a : In n sizes -> In (part n a) sizes.
Proof.
  intro I. destruct (part_cases n a I) as [_ [-> | [C _]]]; [exact I |].
  cbn [In] in C. repeat destruct C as [[= _ <-] | C]; [in_list .. | contradiction].
Qed.
Lemma pieces_inside b a n i : In n sizes -> (i < Z.to_nat (pieces b a n))%nat ->
  Open b (a + Z.of_nat i * part n a) (part n a).
Proof.
  intros I L. unfold pieces, starts in L.
  assert (0 < part n a) as P by (pose proof (part_known n a I) as G; cbn [sizes In] in G; lia).
  destruct (Z.leb_spec (b + 4096) a); [|cbn in L; lia]. destruct (Z.ltb_spec a (b + 8192)); [|cbn in L; lia].
  cbn [andb] in L.
  pose proof (Z.mul_div_le (Z.min n (b + 8192 - a)) (part n a) P) as Q. unfold Open. nia.
Qed.
Lemma event_same b mem other a n : same_window b mem other -> In n sizes -> 0 <= b -> b + 8192 < 2^64 -> Open b a n ->
  data_event other a n = data_event mem a n.
Proof.
  intros S I B T [L H]. assert (0 < n) as N by (cbn [sizes In] in I; lia).
  unfold data_event, ram_bytes, data_request. cbn [MemReq.address MemReq.size MemReq.num_tag].
  rewrite word_value by (unfold Word; lia). rewrite (read_le_same mem other); [reflexivity |].
  intros i J. apply S. lia.
Qed.
Lemma outcome_local b t p mpie n u x y mem other : Allowed b -> b + 4096 <= p < b + 8192 -> p mod 4 = 0 -> In n sizes ->
  same_window b mem other -> (forall k, 0 <= k < 32 -> y k = x k)
    -> outcome b t p mpie n u y other = outcome b t p mpie n u x mem.
Proof.
  intros (D & L & H) P A I S X. unfold outcome.
  assert (read_le32 other p = read_le32 mem p) as ->.
  { rewrite <- !word_bytes. apply read_le_same. intros i J. apply S. Z.to_euclidean_division_equations; lia. }
  destruct (load_ranges (read_le32 mem p)) as (R1 & R2 & _). rewrite X by exact R1. cbv zeta.
  set (a := (bv_unsigned (x (source (read_le32 mem p))) + signed_offset (offset (read_le32 mem p))) mod 2^64).
  assert (forall k, In k register_numbers -> y k = x k) as Y.
  { intros k K. apply in_map_iff in K as (i & <- & K). apply in_seq in K. apply X. lia. }
  assert (readings other a (part n a) (Z.to_nat (pieces b a n)) = readings mem a (part n a)
    (Z.to_nat (pieces b a n))) as ->.
  { apply map_ext_in. intros i K. apply in_seq in K. apply (event_same b);
      [exact S | exact (part_known n a I) | lia | lia | apply pieces_inside; [exact I | lia]]. }
  destruct (whole b a n) eqn:W; f_equal; [|apply map_ext_in; exact Y].
  apply map_ext_in. intros k K. rewrite (Y k K). destruct (k =? _); [|reflexivity]. unfold load_value.
  rewrite (read_le_same mem other); [reflexivity |]. intros i J. apply S. unfold whole in W. lia.
Qed.

(* No bus operation leaves the window, none stores, and protection, vector,
   scratch and interrupt enables keep their values. *)
Definition stays_in b (e : k05_event) := exists q v, e = IEvent (MemRead q) v /\
  b + 4096 <= bv_unsigned q.(MemReq.address) /\ bv_unsigned q.(MemReq.address) + Z.of_N q.(MemReq.size) <= b + 8192.
Definition Confines b s v es : Prop := Forall (stays_in b) (buses es) /\
  register_lookup pmpcfg_n v = register_lookup pmpcfg_n s /\
    register_lookup pmpaddr_n v = register_lookup pmpaddr_n s /\
  register_lookup mtvec v = register_lookup mtvec s /\ register_lookup mscratch v = register_lookup mscratch s /\
  register_lookup mie v = register_lookup mie s.
Local Ltac after_load := unfold load_writes, load_own, load_last, samples, fault_saves; rewrite ?updated_app;
  cbn [updated List.fold_left List.app projT1 projT2 put_reg];
  repeat first [rewrite register_lookup_set | rewrite irrelevant_register_set by reflexivity
    | rewrite gpr_apart by (first [reflexivity | assumption])].
Theorem load_shows mem b t p mpie old n u s index : Allowed b -> b + 4096 <= p < b + 8192 -> p mod 4 = 0 ->
  t mod 4 = 0 ->
  UserStart b t p mpie old s -> classify (read_le32 mem p) = Loads n u ->
  let r := load_result mem b p n u s in let v := updated (load_writes mem b t p n u s) s in exists es,
  Finishes mem index s r v es /\ observed r v es = outcome b t p mpie n u (held s) mem /\ Confines b s v es /\
  writes es = load_writes mem b t p n u s /\ List.length es = load_effects mem b p n s old.
Proof.
  intros A P D T S C r v. destruct (load_step mem b t p mpie old n u s index A P D T S C) as (es & F & W & B & N).
  exists es. split; [exact F |]. pose proof (proj1 (load_facts _ _ _ C)) as I.
  destruct (load_ranges (read_le32 mem p)) as (R1 & R2 & _). destruct S as [[Ha Pc Mo St] G V E Q].
  assert (forall k, In k register_numbers -> 1 <= k < 32) as K by (intros k K; apply in_map_iff in K as (i & <- & K);
    apply in_seq in K; lia).
  split; [|split; [|split; assumption]].
  - unfold observed. rewrite B. unfold outcome, r, v, load_result, load_buses. cbv zeta.
    fold (target s (source (read_le32 mem p)) (offset (read_le32 mem p))). unfold carried_out.
    destruct (whole b _ n) eqn:Wh.
    all: after_load; rewrite ?Wh; after_load; rewrite ?Mo, ?St; f_equal; apply map_ext_in; intros k J;
           specialize (K k J).
    all: rewrite !held_apart by (reflexivity || lia). 2: reflexivity.
    match goal with |- held (List.fold_left _ (put_gpr ?d ?w) ?q) k = _ => change (held (updated (put_gpr d w) q)
      k = if k =? d then w else held s k) end.
    rewrite gpr_after, !held_apart by (reflexivity || lia).
    destruct (Z.eqb_spec k (dest (read_le32 mem p))) as [<- |]; [|reflexivity]. rewrite (proj2 (Z.eqb_neq k 0))
      by lia. reflexivity.
  - split.
    + rewrite B. constructor; [|apply List.Forall_forall; intros e J; apply in_map_iff in J as (i & <- & J);
        apply in_seq in J].
      * exists (fetch_request p). eexists. split; [reflexivity |]. cbn [fetch_request MemReq.address MemReq.size].
        destruct A as (? & ? & ?).
        rewrite word_value by (unfold Word; lia). Z.to_euclidean_division_equations; lia.
      * pose proof (pieces_inside b (target s (source (read_le32 mem p)) (offset (read_le32 mem p)))
          n i I ltac:(lia)) as [L H].
        eexists. eexists. split; [reflexivity |]. cbn [data_request MemReq.address MemReq.size].
        destruct A as (? & ? & ?).
        pose proof (part_known n (target s (source (read_le32 mem p)) (offset (read_le32 mem p))) I) as Z.
        cbn [sizes In] in Z.
        rewrite word_value by (unfold Word; lia). lia.
    + unfold v. destruct (whole b (target s (source (read_le32 mem p)) (offset (read_le32 mem p))) n) eqn:Wh.
      all: after_load; rewrite ?Wh; after_load; repeat split; reflexivity.
Qed.

(* Two machines. They share the base, the PC, mstatus, the 31 registers, the
   trap vector and the bytes of the window. Nothing else is said of the second
   one, so all its other memory and registers may differ. *)
Definition other_vector (t : Z) := t.
Lemma other_aligned t : t mod 4 = 0 -> other_vector t mod 4 = 0.
Proof. unfold other_vector. intro A. Z.to_euclidean_division_equations; lia. Qed.
Record Related b t p mpie (mem other : ram) (s q : regstate) : Prop := {
  first_starts : exists old, UserStart b t p mpie old s;
  second_starts : exists old, UserStart b (other_vector t) p mpie old q;
  same_registers : forall k, In k register_numbers -> held q k = held s k;
  shared_window : same_window b mem other
}.
Lemma starts_again mem b t p mpie old n u s : t mod 4 = 0 -> UserStart b t p mpie old s ->
  whole b (target s (source (read_le32 mem p)) (offset (read_le32 mem p))) n = true ->
  UserStart b t (p + 4) mpie (due s) (updated (load_writes mem b t p n u s) s).
Proof.
  intros T [[Ha Pc Mo St] [G1 G2] V E Q] Wh. destruct (load_ranges (read_le32 mem p)) as (_ & R2 & _). destruct Ha.
  constructor; [constructor; [constructor |..] | split |..]; after_load; rewrite ?Wh; after_load;
    first [assumption | reflexivity].
Qed.
(* One result serves both: the outcome of each run is the same function, and
   only the vector t is given to it twice. *)
Theorem load_pair mem other b t p mpie n u s q index other_index : Allowed b -> b + 4096 <= p < b + 8192 ->
  p mod 4 = 0 -> t mod 4 = 0 ->
  Related b t p mpie mem other s q -> classify (read_le32 mem p) = Loads n u -> exists r v es r' v' es',
  Finishes mem index s r v es /\ Finishes other other_index q r' v' es' /\
  observed r v es = outcome b t p mpie n u (held s) mem /\ observed r' v' es' = outcome b (other_vector t)
    p mpie n u (held s) mem /\
  Confines b s v es /\ Confines b q v' es' /\
  (seen_mode (observed r v es) = User -> Related b t (p + 4) mpie mem other v v').
Proof.
  intros A P D T [[old S] [old' S'] X M] C.
  assert (read_le32 other p = read_le32 mem p) as W.
  { rewrite <- !word_bytes. apply read_le_same. intros i J. apply M. destruct A as (? & ? & ?).
    Z.to_euclidean_division_equations; lia. }
  assert (forall k, 0 <= k < 32 -> held q k = held s k) as Y.
  { intros k K. destruct (Z.eqb_spec k 0) as [-> |]; [reflexivity |]. apply X, in_map_iff. exists (Z.to_nat k).
    split; [lia | apply in_seq; lia]. }
  assert (classify (read_le32 other p) = Loads n u) as C' by (rewrite W; exact C).
  destruct (load_shows mem b t p mpie old n u s index A P D T S C) as (es & F & O & K & _).
  destruct (load_shows other b (other_vector t) p mpie old' n u q other_index A P D (other_aligned t T) S' C')
    as (es' & F' & O' & K' & _).
  rewrite (outcome_local b (other_vector t) p mpie n u (held s) (held q) mem other A P D (proj1 (load_facts _ _ _ C))
    M Y) in O'.
  do 6 eexists. split; [exact F |]. split; [exact F' |]. split; [exact O |]. split; [exact O' |]. split; [exact K |].
  split; [exact K' |].
  intro Us. rewrite O in Us. pose proof (f_equal seen_registers O) as Q.
  pose proof (f_equal seen_registers O') as Q'. revert Us Q Q'.
  unfold outcome. cbv zeta. fold (target s (source (read_le32 mem p)) (offset (read_le32 mem p))).
  destruct (whole b _ n) eqn:Wh; [intros _ Q Q' | discriminate].
  assert (target q (source (read_le32 other p)) (offset (read_le32 other p)) = target s (source (read_le32 mem p))
    (offset (read_le32 mem p))) as Ta.
  { rewrite W. unfold target. rewrite Y by apply load_ranges. reflexivity. }
  constructor.
  - exists (due s). apply (starts_again mem b t p mpie old); assumption.
  - exists (due q). apply (starts_again other b (other_vector t) p mpie old');
      [exact (other_aligned t T) | exact S' | rewrite Ta; exact Wh].
  - apply map_ext_in_iff. exact (eq_trans Q' (eq_sym Q)).
  - exact M.
Qed.

Check load_shows.
Check load_pair.

Print Assumptions read_le_same.
Print Assumptions part_known.
Print Assumptions pieces_inside.
Print Assumptions event_same.
Print Assumptions outcome_local.
Print Assumptions load_shows.
Print Assumptions other_aligned.
Print Assumptions starts_again.
Print Assumptions load_pair.
