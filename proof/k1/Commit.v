(* K1.11. Compose the wrapper with the complete 32-call contract of switch_window. *)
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
From K1 Require Import MachineException Containment CommitStart.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition commit_window_ok L r x t :=
  register_lookup mscratch t = x /\ window_of r L (window_settings L r) /\
  reads_as t (window_settings L r) /\ switch_matches t (switch_bytes L r) (switch_values L).
Definition commit_prefix L s b x n t :=
  frame s t commit_changes /\
  (exists a, Masked t a /\ ((n < commit_count x)%nat -> InRam a /\ b <= a < b + 220)) /\
  (if (n <? 4)%nat then register_lookup mtvec t = register_lookup mtvec s
   else register_lookup mtvec t = Z_to_bv 64 (b + 84)) /\
  ((n <= 4)%nat \/ commit_role x = None -> commit_pmp s t) /\
  match n with
  | O => register_lookup mscratch t = register_lookup mscratch s
  | S _ => match commit_role x with
    | Some r => if (S n <? commit_count x)%nat then register_lookup mscratch t = Z_to_bv 64 0
                else commit_window_ok L r x t
    | None => register_lookup mscratch t = Z_to_bv 64 0 end
  end.
Definition commit_until L mem clock i s b x k :=
  forall n, (n <= k)%nat -> exists t, commit_after mem clock i s n = Some t /\ commit_prefix L s b x n t.

(* The same stop word protects bad numbers and all injections from the fifth boundary on. *)
Lemma commit_guard_at mem b s : commit_at mem b -> register_lookup mtvec s = Z_to_bv 64 (b + 84) ->
  commit_guard mem s b.
Proof.
  intros A V. destruct (commit_place _ _ 21 A ltac:(lia)) as (R & _ & W).
  split; [split; [exact R|intros _; exact W]|exact V].
Qed.

Lemma commit_early_frame s t : frame s t (bookkept ++ commit_regs) -> frame s t commit_changes /\ commit_pmp s t.
Proof.
  intros F. split.
  - intros r D. apply F. intros H. apply D. apply in_app_or in H as [H|H].
    + apply in_or_app. left. apply in_or_app. left. exact H.
    + cbn in H. repeat destruct H as [<-|H]; cbn; tauto.
  - split; apply F; cbn; intuition discriminate.
Qed.

(* Turn the common prefix invariant into the specified observations. *)
Lemma commit_before L mem clock i s b x n k t : commit_path mem clock i s b n k t ->
  (commit_role x = None \/ (S n < commit_count x)%nat) -> commit_until L mem clock i s b x n.
Proof.
  intros (_ & _ & _ & Path) N j J.
  destruct (Path j J) as (u & a & Run & M & R & H & F & V & Z).
  destruct (commit_early_frame _ _ F) as [G P]. exists u. split; [exact Run|].
  split; [exact G|]. split; [exists a; auto|]. split; [destruct (j <? 4)%nat; exact V|].
  split; [auto|]. destruct j as [|j]; [exact Z|]. destruct (commit_role x) as [r|]; [|exact Z].
  rewrite (proj2 (Nat.ltb_lt (S (S j)) (commit_count x)) ltac:(destruct N; [discriminate|lia])). exact Z.
Qed.

(* The eight argument registers pass through the wrapper unchanged. *)
Lemma commit_inputs s t : frame s t (bookkept ++ commit_regs) ->
  forall j, 0 <= j < 8 -> held t (10 + j) = held s (10 + j).
Proof.
  intros F j J. apply (pmp_held s t (10 + j) commit_regs ltac:(lia) F).
  assert (j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7) as E by lia.
  repeat destruct E as [->|E]; [.. |subst j]; cbn; intuition discriminate.
Qed.

(* Execute the commit and the return. Both endpoints have the same non-bookkeeping registers. *)
Lemma commit_finish mem clock i s b ra x :
  commit_at mem b -> Masked s (b + 76) -> unlocked s -> (forall j, clocked (clock j)) ->
  register_lookup x28 s = x -> register_lookup x6 s = Z_to_bv 64 ra -> Word ra -> ra mod 4 = 0 ->
  forall j, (j = 1%nat \/ j = 2%nat) ->
  exists t, commit_after mem clock i s j = Some t /\
    Masked t (if (j =? 1)%nat then b + 80 else ra) /\ frame (register_set mscratch x s) t bookkept.
Proof.
  intros A M U C Num Six V D.
  destruct (commit_step mem clock i b 19 s [put_reg mscratch x] (b + 80) A ltac:(lia) M U C)
    as (u & Run & B & F).
  - cbn. intros r [<-|[]]. tauto.
  - intros z G Mode _ N. split.
    + apply (commit_mark _ _ 28); [exact Mode|lia|].
      change (held z 28) with (register_lookup x28 z). rewrite G by (cbn; intuition discriminate). exact Num.
    + replace (b + 80) with (b + 4 * Z.of_nat 19 + 4) by lia. looked_up.
  - intros j [->| ->]; [exists u; exact (conj Run (conj B F))|].
    change (frame (register_set mscratch x s) u bookkept) in F.
    assert (Free : unlocked u).
    { unfold unlocked, slot_byte. rewrite F by (cbn; intuition discriminate).
      rewrite irrelevant_register_set by reflexivity. exact U. }
    destruct (commit_place _ _ 20 A ltac:(lia)) as (R & E & W).
    destruct (pmp_follow_word mem clock (i + 1) u _ _ _ [put_reg nextPC (Z_to_bv 64 ra)] ra
      R E B W (unlocked_fetch _ _ R Free) C) as (t & Follow & G).
    + cbn. tauto.
    + intros z H _. apply commit_return; [exact V|exact D|].
      rewrite H, F by (cbn; intuition discriminate). looked_up.
    + looked_up.
    + exists t. split.
      * change 2%nat with (1 + 1)%nat. rewrite (commit_append _ _ 1 _ _ _ 1 Run).
        exact (follows_after _ _ _ _ _ _ _ Follow).
      * split; [exact (follows_last _ _ _ _ _ _ _ Follow)|]. intros r J. rewrite G by exact J.
        rewrite updated_elsewhere; [exact (F _ J)|]. intros [<-|[]]. apply J. cbn. tauto.
Qed.

(* While switch_window runs, the vector and the zero marker survive. *)
Lemma commit_during L s b x n t j u a r :
  commit_early s b n t -> (4 <= n < j)%nat -> (S j < commit_count x)%nat -> commit_role x = Some r ->
  frame t u switch_changes -> Masked u a -> InRam a -> b <= a < b + 220 -> commit_prefix L s b x j u.
Proof.
  intros (F & V & Z) N J Role G M R B.
  split.
  - intros d H. rewrite G by (intro K; apply H, in_or_app; left; exact K).
    exact (proj1 (commit_early_frame _ _ F) d H).
  - split; [exists a; auto|]. split.
    + rewrite (proj2 (Nat.ltb_ge j 4) ltac:(lia)), G by (cbn; intuition discriminate).
      rewrite (proj2 (Nat.ltb_ge n 4) ltac:(lia)) in V. exact V.
    + split; [intros [H|H]; [lia|congruence]|]. destruct j; [lia|].
      rewrite Role, (proj2 (Nat.ltb_lt _ _) J), G by (cbn; intuition discriminate).
      rewrite (proj2 (Nat.eqb_neq n 0) ltac:(lia)) in Z. exact Z.
Qed.

(* The two final boundaries share the checked window. *)
Lemma commit_final L mem clock i s b ra x n t u r :
  commit_at mem b -> (forall j, clocked (clock j)) -> Word ra -> ra mod 4 = 0 ->
  commit_role x = Some r -> (4 <= n /\ n + 34 = commit_count x)%nat ->
  commit_after mem clock i s (n + 32) = Some u -> commit_early s b n t ->
  register_lookup x6 t = Z_to_bv 64 ra -> register_lookup x28 t = x ->
  Masked u (b + 76) -> unlocked u -> frame t u switch_changes ->
  switch_matches u (switch_bytes L r) (switch_values L) ->
  window_of r L (window_settings L r) -> reads_as u (window_settings L r) ->
  forall j, (n + 32 < j <= commit_count x)%nat ->
  exists v, commit_after mem clock i s j = Some v /\ commit_prefix L s b x j v /\
    (j = commit_count x -> Masked v ra) /\ commit_window_ok L r x v.
Proof.
  intros A C W D Role [N Count] Run (F & V & _) Six Num M U G Match Win Read j J.
  assert (K : (j - (n + 32) = 1 \/ j - (n + 32) = 2)%nat) by lia.
  destruct (commit_finish mem clock (i + Z.of_nat (n + 32)) u b ra x A M U C
    ltac:(rewrite G by (cbn; intuition discriminate); exact Num)
    ltac:(rewrite G by (cbn; intuition discriminate); exact Six) W D _ K) as (v & Y & B & H).
  assert (Ok : commit_window_ok L r x v).
  { split; [rewrite H by (cbn; intuition discriminate); apply register_lookup_set|].
    split; [exact Win|]. unfold reads_as, switch_matches, slot_byte, slot_value.
    rewrite !H by (cbn; intuition discriminate). rewrite !irrelevant_register_set by reflexivity. auto. }
  exists v. split.
  - replace j with (n + 32 + (j - (n + 32)))%nat by lia. rewrite (commit_append _ _ _ _ _ _ _ Run). exact Y.
  - split.
    + split.
      * intros d Q. rewrite H by (intro I; apply Q, in_or_app; left; apply in_or_app; left; exact I).
        change (register_lookup d (updated [put_reg mscratch x] u) = register_lookup d s).
        rewrite updated_elsewhere; [|intros [<-|[]]; apply Q; cbn; tauto].
        rewrite G by (intro I; apply Q, in_or_app; left; exact I). exact (proj1 (commit_early_frame _ _ F) d Q).
      * split.
        -- eexists. split; [exact B|]. intros Lt.
           replace (j - (n + 32))%nat with 1%nat by lia.
           split; [exact (proj1 (commit_place _ _ 20 A ltac:(lia)))|]. change (b <= b + 80 < b + 220). lia.
        -- split.
           ++ rewrite (proj2 (Nat.ltb_ge j 4) ltac:(lia)), H, irrelevant_register_set, G
                by (reflexivity || (cbn; intuition discriminate)).
              rewrite (proj2 (Nat.ltb_ge n 4) N) in V. exact V.
           ++ split; [intros [P|P]; [lia|congruence]|]. destruct j; [lia|].
              rewrite Role, (proj2 (Nat.ltb_ge (S (S j)) (commit_count x)) ltac:(lia)). exact Ok.
    + split; [|exact Ok]. intros E. replace (j - (n + 32))%nat with 2%nat in B by lia. exact B.
Qed.

Theorem commit_switch : forall f L mem clock i s b ra x,
  Fits f L -> commit_entry L mem s b ra x -> unlocked s -> (forall j, clocked (clock j)) ->
  commit_until L mem clock i s b x (commit_count x) /\
  exists t, commit_after mem clock i s (commit_count x) = Some t /\
    match commit_role x with
    | Some r => Masked t ra /\ commit_window_ok L r x t
    | None => Contained mem t b /\ Masked t (b + 84) /\ commit_pmp s t /\ register_lookup mscratch t = Z_to_bv 64 0
    end.
Proof.
  intros f L mem clock i s b ra x Fit (A & M & R & W & D & X & Args) U C.
  pose proof (commit_start mem clock i s b ra x A M U R X C) as Start.
  destruct (commit_role x) as [r|] eqn:Role.
  2: { destruct Start as [t Path]. unfold commit_count. rewrite Role. split.
    - exact (commit_before L _ _ _ _ _ x _ _ _ Path (or_introl Role)).
    - destruct Path as (Run & B & (F & V & Z) & _). exists t. split; [exact Run|].
      split; [split; [exact (commit_guard_at _ _ _ A V)|left; exact B]|].
      exact (conj B (conj (proj2 (commit_early_frame _ _ F)) Z)). }
  destruct Start as (n & t & [N Count] & Path & Link & Config & Six & Num).
  pose proof (commit_before L mem clock i s b x n 22 t Path ltac:(right; lia)) as Before.
  destruct Path as (Run & B & Early & _). pose proof (proj1 Early) as F.
  assert (Ready : switch_ready mem t (b + 88) (b + 76)).
  { split; [exact (commit_switch_at _ _ A)|]. split; [exact B|]. split.
    - unfold unlocked, slot_byte. rewrite F by (cbn; intuition discriminate). exact U.
    - split; [exact Link|]. destruct A as (Div & Lo & Hi & _).
      split; [unfold Word; lia|Z.to_euclidean_division_equations; lia]. }
  destruct (commit_packs f L r Fit) as [Pack Legal].
  assert (Given : switch_args t (switch_bytes L r) (switch_values L)).
  { split; [rewrite Config; exact Pack|]. intros j J. rewrite (commit_inputs _ _ F j J). exact (Args j J). }
  set (index := i + Z.of_nat n).
  destruct (switch_role f L r mem t _ _ clock index Fit Ready Given C)
    as (u & (Whole & End & Free & Match & _ & _ & G) & Win & Read & _).
  assert (At : commit_after mem clock i s (n + 32) = Some u).
  { rewrite (commit_append _ _ _ _ _ _ _ Run). exact (follows_after _ _ _ _ _ _ _ Whole). }
  pose proof (commit_final L mem clock i s b ra x n t u r A C W D Role (conj N Count) At Early Six Num
    End Free G Match Win Read) as Final.
  split.
  - intros j J. destruct (Nat.le_gt_cases j n) as [H|H]; [exact (Before j H)|].
    destruct (Nat.lt_ge_cases j (n + 32)) as [K|K].
    + (* The switch contract supplies the next PC and frame for every strict prefix. *)
      destruct (proj2 (switch_installs mem t _ _ _ _ clock index Ready Given Legal C) (j - n)%nat ltac:(lia))
        as (v & Prefix & Frame).
      exists v. split.
      * replace j with (n + (j - n))%nat by lia. rewrite (commit_append _ _ _ _ _ _ _ Run).
        pose proof (follows_after _ _ _ _ _ _ _ Prefix) as After. rewrite length_firstn in After.
        change (length (switch_calls _ _ _ _)) with 32%nat in After. rewrite Nat.min_l in After by lia. exact After.
      * apply (commit_during L s b x n t j v _ r Early ltac:(lia) ltac:(lia) Role Frame
          (follows_last _ _ _ _ _ _ _ Prefix)).
        -- exact (proj1 (switch_place _ (j - n)%nat (proj1 (proj1 Ready)) ltac:(lia))).
        -- lia.
    + destruct (Nat.eq_dec j (n + 32)) as [->|Late].
      * exists u. split; [exact At|].
        apply (commit_during L s b x n t (n + 32)%nat u _ r Early ltac:(lia) ltac:(lia) Role G End).
        -- exact (proj1 (commit_place _ _ 19 A ltac:(lia))).
        -- lia.
      * destruct (Final j ltac:(lia)) as (v & Y & P & _). exists v. exact (conj Y P).
  - destruct (Final (commit_count x) ltac:(lia)) as (v & Y & _ & Return & Ok).
    exists v. exact (conj Y (conj (Return eq_refl) Ok)).
Qed.

Print Assumptions commit_guard_at.
Print Assumptions commit_early_frame.
Print Assumptions commit_before.
Print Assumptions commit_inputs.
Print Assumptions commit_finish.
Print Assumptions commit_during.
Print Assumptions commit_final.
Print Assumptions commit_switch.
