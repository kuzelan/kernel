(* K2.1. The fields of the manifest that can vary between candidates with Shape. *)
From Stdlib Require Import NArith List Lia.
From K11 Require Import Shared.
Import ListNotations.
Local Open Scope N_scope.

Record ClientOutline := client_outline { code_length : N; data_length : N; entry_address : N }.
Record Outline := {
  outline_revision : N;
  outline_layout : Layout;
  outline_first : ScheduleSlot;
  outline_slots : Slots;
  outline_clients : Each ClientOutline
}.
Definition outline_of (C : Candidate) : Outline :=
  let describe x := let p := client_programs C x in
    client_outline (N.of_nat (length (program_code p))) (N.of_nat (length (program_data p))) (program_entry p) in
  {| outline_revision := candidate_revision C; outline_layout := candidate_layout C; outline_first := first_slot C;
     outline_slots := slot_lengths C; outline_clients := per_client (describe ClientA) (describe ClientB) |}.

(* Each number fits in one word, in any order of the fields. *)
Definition Fitting (m : Outline) : Prop :=
  outline_revision m < 2 ^ 64 /\
  (forall p, part_start (outline_layout m) p < 2 ^ 64 /\ part_size (outline_layout m) p < 2 ^ 64) /\
  (forall s, slot_ticks (outline_slots m) s < 2 ^ 64) /\
  forall x, let a := outline_clients m x in
    code_length a < 2 ^ 64 /\ data_length a < 2 ^ 64 /\ entry_address a < 2 ^ 64.

(* Shape, the outline and well-formed grants settle Checked. *)
Theorem outline_complete T C D : Shape C -> Shape D ->
  GrantsFormed (candidate_grants C) -> GrantsFormed (candidate_grants D) ->
  outline_of C = outline_of D -> (Checked T C <-> Checked T D).
Proof.
  intros SC SD GC GD E. injection E as R L _ S Ca Da Ea Cb Db Eb.
  unfold Checked. rewrite R, L, S.
  assert (P : Loadable (candidate_layout D) (client_programs C) <->
              Loadable (candidate_layout D) (client_programs D)).
  { split; intros H x; specialize (H x); destruct x; cbn [of_client] in *;
      [rewrite Ca, Da, Ea in H | rewrite Cb, Db, Eb in H | rewrite Ca, Da, Ea | rewrite Cb, Db, Eb]; exact H. }
  rewrite P. tauto.
Qed.

(* Subjects 0 to 2 occur once each. Only 0 and 1 have routes, one each to 2. Only S asks to read the store. *)
Theorem single_owners C : Shape C ->
  (forall n, count_occ N.eq_dec (subjects C) n = (if n <? 3 then 1%nat else 0%nat)) /\
  (forall n, map snd (filter (fun r => fst r =? n) (routes C)) = if n <? 2 then [2] else []) /\
  forall r op, requested_access C r op StorePart = true <-> r = RoleS /\ op = ReadOp.
Proof.
  intros [S [R A]]. rewrite S, R. split; [|split].
  - intros [|[[p|p|]|[p|p|]|]]; reflexivity.
  - intros [|[[p|p|]|[p|p|]|]]; reflexivity.
  - intros r op. rewrite A. destruct r, op; intuition discriminate.
Qed.

(* With a revision that fits, every number in a checked candidate's outline fits. *)
Lemma checked_fitting T C : profile_revision T < 2 ^ 64 -> Checked T C -> Fitting (outline_of C).
Proof.
  intros R [_ [E [[_ [_ B]] [[_ [F _]] [L _]]]]]. unfold fdt in F.
  unfold Fitting. cbn [outline_of outline_revision outline_layout outline_slots].
  split; [rewrite E; exact R |]. split; [|split].
  - intros p. specialize (F p). lia.
  - intros s. specialize (B s). lia.
  - intros x. pose proof (F (CodePart (role_of x))) as A. pose proof (F (DataPart (role_of x))) as D.
    specialize (L x). destruct x; cbn [outline_of outline_clients of_client for_A for_B code_length data_length
      entry_address] in *; lia.
Qed.

Print Assumptions outline_complete.
Print Assumptions single_owners.
Print Assumptions checked_fitting.
