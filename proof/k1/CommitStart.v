(* K1.11. Every call from entry to the switch or to stop, for any number in t0. *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps.
From K09 Require Import Loads Access Program.
From K10 Require Import Handler.
From K11 Require Import Shared.
From K12 Require Import Registers.
From K1 Require Import Address Representable Rights Encoder Decoder Slots Readback Priority Windows.
From K1 Require Import Masked Unlocked Packed Code Routine PmpCalls SwitchCode SwitchCheck Switch SwitchRole.
From K1 Require Import CommitCode CommitSteps CommitInstructions.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition commit_entry L mem s b ra x :=
  commit_at mem b /\ Masked s b /\ held s 1 = Z_to_bv 64 ra /\ Word ra /\ ra mod 4 = 0 /\
  held s 5 = x /\ forall i, 0 <= i < 8 -> held s (10 + i) = switch_values L i.
Definition commit_role (x : bv 64) :=
  match bv_unsigned x with 1 => Some RoleA | 2 => Some RoleB | 3 => Some RoleS | _ => None end.
Definition commit_count x :=
  match commit_role x with Some RoleA => 45 | Some RoleB => 48 | Some RoleS => 53 | None => 17 end%nat.
Definition commit_changes := switch_changes ++
  [R_bitvector_64 x1; R_bitvector_64 x5; R_bitvector_64 x6; R_bitvector_64 x28;
   R_bitvector_64 mscratch; R_bitvector_64 mtvec].

(* Split a run at a completed call, including the advance of the clock index. *)
Lemma commit_append mem clock n : forall i s t k,
  commit_after mem clock i s n = Some t ->
  commit_after mem clock i s (n + k) = commit_after mem clock (i + Z.of_nat n) t k.
Proof.
  induction n as [|n IH]; intros i s t k; cbn [commit_after Nat.add].
  - intros [= ->]. rewrite Z.add_0_r. reflexivity.
  - destruct (serve_run mem (updated (clock i) s) (try_step i false)) as [[[[] u] es]|]; try discriminate.
    replace (i + Z.of_nat (S n)) with (i + 1 + Z.of_nat n) by lia. apply IH.
Qed.

(* The wrapper instructions write only these registers. None can affect Masked before tick_pc. *)
Definition commit_regs := [R_bitvector_64 nextPC; R_bitvector_64 x1; R_bitvector_64 x5; R_bitvector_64 x6;
  R_bitvector_64 x7; R_bitvector_64 x28; R_bitvector_64 mscratch; R_bitvector_64 mtvec].

Lemma commit_step mem clock i b k s own target :
  commit_at mem b -> (k < 22)%nat -> Masked s (b + 4 * Z.of_nat k) -> unlocked s ->
  (forall j, clocked (clock j)) -> (forall r, In r (map (@projT1 _ _) own) -> In r commit_regs) ->
  (forall u, frame s u bookkept -> register_lookup cur_privilege u = Machine ->
    register_lookup PC u = Z_to_bv 64 (b + 4 * Z.of_nat k) ->
    register_lookup nextPC u = Z_to_bv 64 (b + 4 * Z.of_nat k + 4) ->
    (exists n, Serves mem u (execute (commit_instruction k)) (Retire_Success tt) own [] n) /\
    register_lookup nextPC (updated own u) = Z_to_bv 64 target) ->
  exists t, commit_after mem clock i s 1 = Some t /\ Masked t target /\ frame (updated own s) t bookkept.
Proof.
  intros A K M U C R X. destruct (commit_place mem b k A ltac:(lia)) as (B & E & W).
  destruct (commit_call mem s _ _ _ i own target _ M B E W (unlocked_fetch _ _ B U) (C i))
    as (t & es & Y & _ & _ & F & T).
  - destruct M. constructor; rewrite updated_elsewhere; try assumption;
      intros J; specialize (R _ J); cbn in R; intuition discriminate.
  - intros u F. apply X; [exact F|]. rewrite F by (cbn; intuition discriminate). exact (masked_mode _ _ M).
  - exists t. cbn [commit_after]. rewrite Y. auto.
Qed.

(* Up to switch_window or stop, both PMP vectors and a0 to a7 survive.
   Call one clears the marker and call four sets the vector. *)
Definition commit_early s b n u :=
  frame s u (bookkept ++ commit_regs) /\
  register_lookup mtvec u = (if (n <? 4)%nat then register_lookup mtvec s else Z_to_bv 64 (b + 84)) /\
  register_lookup mscratch u = (if (n =? 0)%nat then register_lookup mscratch s else Z_to_bv 64 0).
Definition commit_path mem clock i s b n k t :=
  commit_after mem clock i s n = Some t /\ Masked t (b + 4 * Z.of_nat k) /\ commit_early s b n t /\
  forall j, (j <= n)%nat -> exists u a, commit_after mem clock i s j = Some u /\
    Masked u a /\ InRam a /\ b <= a < b + 220 /\ commit_early s b j u.

Lemma commit_begin mem clock i s b : commit_at mem b -> Masked s b -> commit_path mem clock i s b 0 0 s.
Proof.
  intros A M. assert (E : commit_early s b 0 s) by (repeat split; intros; reflexivity).
  split; [reflexivity|]. split; [rewrite Z.add_0_r; exact M|]. split; [exact E|].
  intros j J. assert (j = 0%nat) as -> by lia. exists s, b. split; [reflexivity|]. split; [exact M|].
  destruct A as (D & L & H & _). split; [split; lia|]. split; [lia|exact E].
Qed.

Lemma commit_next mem clock i s b n k t h own :
  commit_at mem b -> unlocked s -> (forall j, clocked (clock j)) ->
  commit_path mem clock i s b n k t -> (k < 22)%nat -> (h < 55)%nat ->
  (forall r, In r (map (@projT1 _ _) own) -> In r commit_regs) ->
  (forall u, frame t u bookkept -> register_lookup cur_privilege u = Machine ->
    register_lookup PC u = Z_to_bv 64 (b + 4 * Z.of_nat k) ->
    register_lookup nextPC u = Z_to_bv 64 (b + 4 * Z.of_nat k + 4) ->
    (exists m, Serves mem u (execute (commit_instruction k)) (Retire_Success tt) own [] m) /\
    register_lookup nextPC (updated own u) = Z_to_bv 64 (b + 4 * Z.of_nat h)) ->
  (register_lookup mtvec t = (if (n <? 4)%nat then register_lookup mtvec s else Z_to_bv 64 (b + 84)) ->
    register_lookup mtvec (updated own t) =
      (if (S n <? 4)%nat then register_lookup mtvec s else Z_to_bv 64 (b + 84))) ->
  (register_lookup mscratch t = (if (n =? 0)%nat then register_lookup mscratch s else Z_to_bv 64 0) ->
    register_lookup mscratch (updated own t) = Z_to_bv 64 0) ->
  exists v, commit_path mem clock i s b (S n) h v /\ frame (updated own t) v bookkept.
Proof.
  intros A U C (Y & M & (F & V & Z) & Past) K H R X Vec Mark.
  assert (T : unlocked t) by (unfold unlocked, slot_byte; rewrite F by (cbn; intuition discriminate); exact U).
  destruct (commit_step mem clock (i + Z.of_nat n) b k t own _ A K M T C R X) as (v & Run & B & G).
  assert (L : commit_after mem clock i s (S n) = Some v).
  { rewrite <- Nat.add_1_r, (commit_append _ _ _ _ _ _ _ Y). exact Run. }
  assert (E : commit_early s b (S n) v).
  { split.
    - intros r J. rewrite G by (intro D; apply J, in_or_app; left; exact D).
      rewrite updated_elsewhere; [exact (F r J)|]. intro D. apply J, in_or_app. right. exact (R _ D).
    - split; rewrite G by (cbn; intuition discriminate); [exact (Vec V)|exact (Mark Z)]. }
  exists v. split; [|exact G]. split; [exact L|]. split; [exact B|]. split; [exact E|].
  intros j J. destruct (Nat.eq_dec j (S n)) as [->|N]; [|apply Past; lia].
  exists v, (b + 4 * Z.of_nat h). split; [exact L|]. split; [exact B|].
  split; [exact (proj1 (commit_place _ _ _ A H))|]. split; [lia|exact E].
Qed.

Definition commit_config r := match r with
  | RoleA => 0x1b1d | RoleB => 0x1b1d0000 | RoleS => 0x19191b1d00000000 end.

(* The slots are fixed even when a role has no rights in a part. *)
Lemma commit_packs f L r : Fits f L ->
  Packs (Z_to_bv 64 (commit_config r)) (switch_bytes L r) /\
  forall i, 0 <= i < 8 -> legal_config (switch_bytes L r i) = true /\ value_kept (switch_values L i).
Proof.
  intros F. destruct (fixed_slots f L F) as [v H].
  destruct (H RoleA) as (a & A & _). destruct (H r) as (c & C & P & _).
  unfold switch_bytes, switch_values. rewrite A, C. cbn [fst snd].
  assert (B : forall i, 0 <= i < 8 ->
    vec_access_dec c i = config_for r (nth (Z.to_nat i) window_parts StorePart) /\
    value_kept (vec_access_dec v i)).
  { intros i I. specialize (P (Z.to_nat i) _ (@nth_error_nth' _ window_parts (Z.to_nat i) StorePart
      ltac:(change (length _) with 8%nat; lia))).
    rewrite Z2Nat.id in P by lia. split; [exact (proj1 P)|].
    destruct P as [_ P]. apply encode_exact in P as [_ [K _]]; exact K. }
  split.
  - set (byte := fun j => config_for r (nth (Z.to_nat j) window_parts StorePart)).
    eapply (packs_ext _ byte); [intros j J; symmetry; exact (proj1 (B j J))|].
    pose proof (eight_packed (byte 7) (byte 6) (byte 5) (byte 4) (byte 3) (byte 2) (byte 1) (byte 0)
      byte eq_refl) as E.
    destruct r; exact E.
  - intros i I. destruct (B i I) as [-> K]. split; [apply legal_needed; eauto | exact K].
Qed.

(* Carry a register value back through the frames until its last write. *)
Local Ltac prior_value :=
  repeat first [assumption | reflexivity
    | match goal with |- held ?u ?r = _ =>
        let reg := eval cbv in (gpr r) in change (held u r) with (register_lookup reg u) end
    | match goal with F : frame _ ?t bookkept |- register_lookup ?r ?t = _ =>
        rewrite (F r) by (cbn; intuition discriminate) end
    | progress cbn [updated List.fold_left projT1 projT2 put_reg]
    | rewrite register_lookup_set | rewrite irrelevant_register_set by reflexivity].

(* Take one step. Leave just the effect of execute for the instruction lemma. *)
Local Ltac advance_commit A U C P h own :=
  let t := fresh "state" in let F := fresh "saved" in let Q := fresh "path" in
  let u := fresh "before" in let H := fresh "same" in let M := fresh "mode" in
  let PC := fresh "pc" in let N := fresh "next" in
  destruct (commit_next _ _ _ _ _ _ _ _ h own A U C P ltac:(lia) ltac:(lia)) as (t & Q & F);
  [ cbn; intros dest Where; repeat destruct Where as [<-|Where]; tauto
  | intros u H M PC N; split;
    [ | cbn [updated List.fold_left projT1 projT2 put_reg];
        repeat first [rewrite register_lookup_set | rewrite irrelevant_register_set by reflexivity];
        try rewrite N; f_equal; lia ]
  | intros; prior_value
  | intros; prior_value
  | clear P; rename Q into P ].

Local Ltac commit_ram :=
  match goal with A : commit_at _ _ |- _ =>
    destruct A as (D & Lo & Hi & _); split; [lia|Z.to_euclidean_division_equations; lia] end.

(* Both successful tests and the last fall-through arrive at go with the same register contract. *)
Lemma commit_go mem clock i s b ra x n t r :
  commit_at mem b -> unlocked s -> (forall j, clocked (clock j)) ->
  (4 <= n)%nat -> commit_path mem clock i s b n 17 t ->
  register_lookup x6 t = Z_to_bv 64 ra -> register_lookup x7 t = Z_to_bv 64 (commit_config r) ->
  register_lookup x28 t = x ->
  exists u, commit_path mem clock i s b (S (S n)) 22 u /\
    held u 1 = Z_to_bv 64 (b + 76) /\ held u 5 = Z_to_bv 64 (commit_config r) /\
    register_lookup x6 u = Z_to_bv 64 ra /\ register_lookup x28 u = x.
Proof.
  intros A U C N P Six Seven Num.
  do 4 (destruct n as [|n]; [lia|]).
  advance_commit A U C P 18%nat [put_reg x5 (Z_to_bv 64 (commit_config r))].
  { apply (commit_copy _ _ 5 7 _); [auto|lia|]. prior_value. }
  advance_commit A U C P 22%nat
    [put_reg nextPC (Z_to_bv 64 (b + 88)); put_reg x1 (Z_to_bv 64 (b + 76))].
  { replace (b + 88) with (b + 4 * Z.of_nat 18 + 16) by lia.
    replace (b + 76) with (b + 4 * Z.of_nat 18 + 4) by lia.
    apply commit_link; [commit_ram|assumption..]. }
  eexists. split; [exact P|]. repeat split; prior_value.
Qed.

(* The three failed comparisons exclude exactly 1, 2 and 3 as full words. *)
Lemma commit_other (x : bv 64) :
  eq_vec (n := 64) x (Z_to_bv 64 1) = false -> eq_vec (n := 64) x (Z_to_bv 64 2) = false ->
  eq_vec (n := 64) x (Z_to_bv 64 3) = false -> commit_role x = None.
Proof.
  intros A B C. unfold commit_role. destruct (bv_unsigned x) as [|[[]|[]|]|] eqn:E; try reflexivity.
  all: exfalso; apply Bool.diff_true_false; symmetry.
  1: rewrite <- C. 2: rewrite <- B. 3: rewrite <- A.
  all: apply eq_vec_true_iff, bv_eq; exact E.
Qed.

(* Read the two operands through the frames. Only the taken arm writes nextPC. *)
Local Ltac commit_test pc E :=
  lazymatch type of E with eq_vec (n := 64) ?x ?y = _ =>
  lazymatch goal with |- exists _, Serves ?mem ?u _ _ _ _ _ =>
    let L := fresh "left" in let R := fresh "right" in let J := fresh "test" in
    assert (L : held u 5 = x) by prior_value;
    assert (R : held u 28 = y) by prior_value;
    let site := match type of pc with _ = Z_to_bv _ ?a => a end in
    lazymatch site with
    | _ + 4 * Z.of_nat 8 => pose proof (commit_equal mem u site 36 (or_introl eq_refl) ltac:(commit_ram) pc) as J
    | _ + 4 * Z.of_nat 11 => pose proof (commit_equal mem u site 24 (or_intror eq_refl) ltac:(commit_ram) pc) as J
    | _ + 4 * Z.of_nat 16 =>
      pose proof (pmp_compare mem u site 20 5 28 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(commit_ram) pc) as J
    end;
    rewrite L, R, E in J;
    first [exact J | match goal with |- exists _, Serves _ _ _ _ [put_reg _ (Z_to_bv _ ?v)] _ _ =>
      match type of J with context [put_reg _ (Z_to_bv _ ?a)] => replace a with v in J by lia; exact J end end]
  end end.

Local Ltac enter_switch ra A U C P E role n :=
  apply eq_vec_true_iff in E; rewrite E;
  let num := match type of P with commit_path _ _ _ _ _ ?k _ _ => k end in
  let val := match type of E with _ = ?v => v end in
  destruct (commit_go _ _ _ _ _ ra val num _ role A U C ltac:(lia) P) as (u & Path & Rest);
  [prior_value | prior_value | prior_value | exists n, u; split; [split; [lia|reflexivity]|exact (conj Path Rest)]].

Theorem commit_start mem clock i s b ra x : commit_at mem b -> Masked s b -> unlocked s ->
  held s 1 = Z_to_bv 64 ra -> held s 5 = x -> (forall j, clocked (clock j)) ->
  match commit_role x with
  | Some r => exists n t, (4 <= n /\ n + 34 = commit_count x)%nat /\ commit_path mem clock i s b n 22 t /\
      held t 1 = Z_to_bv 64 (b + 76) /\ held t 5 = Z_to_bv 64 (commit_config r) /\
      register_lookup x6 t = Z_to_bv 64 ra /\ register_lookup x28 t = x
  | None => exists t, commit_path mem clock i s b 17 21 t
  end.
Proof.
  intros A M U R X C. change (held s 1) with (register_lookup x1 s) in R.
  change (held s 5) with (register_lookup x5 s) in X.
  pose proof (commit_begin mem clock i s b A M) as P.
  assert (Stop : InRam (b + 84)) by exact (proj1 (commit_place _ _ 21 A ltac:(lia))).
  advance_commit A U C P 1%nat [put_reg mscratch (Z_to_bv 64 0)].
  { apply (commit_mark _ _ 0); [assumption|lia|reflexivity]. }
  advance_commit A U C P 2%nat [put_reg x6 (Z_to_bv 64 (b + 4))].
  { apply commit_pc. exact pc. }
  advance_commit A U C P 3%nat [put_reg x6 (Z_to_bv 64 (b + 84))].
  { replace (b + 84) with (b + 4 + 80) by lia. apply commit_offset. prior_value. }
  advance_commit A U C P 4%nat [put_reg mtvec (Z_to_bv 64 (b + 84))].
  { apply commit_vector; [exact Stop|assumption|]. prior_value. }
  advance_commit A U C P 5%nat [put_reg x6 (Z_to_bv 64 ra)].
  { apply (commit_copy _ _ 6 1); [auto|lia|]. prior_value. }
  advance_commit A U C P 6%nat [put_reg x7 (Z_to_bv 64 0x2000)].
  { apply (commit_upper _ _ 2). auto. }
  advance_commit A U C P 7%nat [put_reg x7 (Z_to_bv 64 0x1b1d)].
  { apply (commit_low _ _ 0x2000). prior_value. }
  advance_commit A U C P 8%nat [put_reg x28 (Z_to_bv 64 1)].
  { apply commit_number. auto. }
  destruct (eq_vec (n := 64) x (Z_to_bv 64 1)) eqn:One.
  { advance_commit A U C P 17%nat [put_reg nextPC (Z_to_bv 64 (b + 68))].
    - commit_test pc One.
    - enter_switch ra A U C P One RoleA 11%nat. }
  advance_commit A U C P 9%nat (@nil update).
  { commit_test pc One. }
  advance_commit A U C P 10%nat [put_reg x7 (Z_to_bv 64 0x1b1d0000)].
  { apply (commit_shift _ _ 0x1b1d 16); [auto|prior_value]. }
  advance_commit A U C P 11%nat [put_reg x28 (Z_to_bv 64 2)].
  { apply commit_number. auto. }
  destruct (eq_vec (n := 64) x (Z_to_bv 64 2)) eqn:Two.
  { advance_commit A U C P 17%nat [put_reg nextPC (Z_to_bv 64 (b + 68))].
    - commit_test pc Two.
    - enter_switch ra A U C P Two RoleB 14%nat. }
  advance_commit A U C P 12%nat (@nil update).
  { commit_test pc Two. }
  advance_commit A U C P 13%nat [put_reg x7 (Z_to_bv 64 0x19192000)].
  { apply (commit_upper _ _ 0x19192). auto. }
  advance_commit A U C P 14%nat [put_reg x7 (Z_to_bv 64 0x19191b1d)].
  { apply (commit_low _ _ 0x19192000). prior_value. }
  advance_commit A U C P 15%nat [put_reg x7 (Z_to_bv 64 0x19191b1d00000000)].
  { apply (commit_shift _ _ 0x19191b1d 32); [auto|prior_value]. }
  advance_commit A U C P 16%nat [put_reg x28 (Z_to_bv 64 3)].
  { apply commit_number. auto. }
  destruct (eq_vec (n := 64) x (Z_to_bv 64 3)) eqn:Three.
  { advance_commit A U C P 17%nat (@nil update).
    - commit_test pc Three.
    - enter_switch ra A U C P Three RoleS 19%nat. }
  advance_commit A U C P 21%nat [put_reg nextPC (Z_to_bv 64 (b + 84))].
  - commit_test pc Three.
  - rewrite (commit_other _ One Two Three). eexists. exact P.
Qed.

Print Assumptions commit_append.
Print Assumptions commit_step.
Print Assumptions commit_begin.
Print Assumptions commit_next.
Print Assumptions commit_packs.
Print Assumptions commit_go.
Print Assumptions commit_other.
Print Assumptions commit_start.
