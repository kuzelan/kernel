(* K2.2. What two checked candidates held by the same image have in common. *)
From Stdlib Require Import NArith List Lia.
From stdpp Require Import base decidable finite list.
From K11 Require Import Shared Sample Facts Instances.
From K2 Require Import Outline Writer Parser RoundTrip.
Local Open Scope N_scope.

(* The image names the start of Input in both layouts. *)
Lemma same_input L M bytes bytes' I : HoldsBytes L bytes I -> HoldsBytes M bytes' I ->
  length (bytes Input) = length (bytes' Input) -> bytes Input = bytes' Input.
Proof.
  intros [A [_ P]] [B [_ Q]] E. apply padded_equal; [exact E |]. intros j.
  assert (S : part_start L Input = part_start M Input) by exact (eq_trans (eq_sym (P InputPage)) (Q InputPage)).
  destruct (A Input) as [U X], (B Input) as [V Y].
  destruct (N.lt_ge_cases j (N.of_nat (length (bytes Input)))) as [H|H].
  - specialize (X j ltac:(lia)). rewrite S, (Y j ltac:(lia)) in X. injection X as X. symmetry. exact X.
  - rewrite !pad_beyond by lia. reflexivity.
Qed.

(* The lengths distinguish a final zero byte from padding. *)
Lemma same_program (p q : ClientProgram) :
  N.of_nat (length (program_code p)) = N.of_nat (length (program_code q)) ->
  N.of_nat (length (program_data p)) = N.of_nat (length (program_data q)) ->
  program_entry p = program_entry q ->
  (forall j, pad (program_code p) j = pad (program_code q) j) ->
  (forall j, pad (program_data p) j = pad (program_data q) j) -> p = q.
Proof.
  destruct p as [a b c], q as [a' b' c']. cbn [program_code program_data program_entry]. intros C D -> X Y.
  rewrite (padded_equal _ _ (Nat2N.inj _ _ C) X), (padded_equal _ _ (Nat2N.inj _ _ D) Y). reflexivity.
Qed.

(* Each candidate has its own service variant. The access requests agree at every argument. *)
Theorem one_candidate T C D v w I :
  Faithful T -> profile_revision T < 2 ^ 64 -> (forall c, manifest_bytes T c = write_manifest c) ->
  Checked T C -> Checked T D ->
  HoldsBytes (candidate_layout C) (own_content T v C) I ->
  HoldsBytes (candidate_layout D) (own_content T w D) I ->
  candidate_revision C = candidate_revision D /\ subjects C = subjects D /\ routes C = routes D /\
  (forall r op p, requested_access C r op p = requested_access D r op p) /\
  candidate_layout C = candidate_layout D /\ first_slot C = first_slot D /\ slot_lengths C = slot_lengths D /\
  client_programs C = client_programs D /\ candidate_store C = candidate_store D /\
  candidate_grants C = candidate_grants D.
Proof.
  intros [Stores Grants] R W K K' H H'.
  assert (M : write_manifest C = write_manifest D).
  { rewrite <- !W. apply (same_input _ _ _ _ I H H').
    change (length (manifest_bytes T C) = length (manifest_bytes T D)).
    rewrite !W, (manifest_length T C R K), (manifest_length T D R K'). reflexivity. }
  assert (E : outline_of C = outline_of D).
  { assert (P : parse_manifest (write_manifest C) = Some (outline_of C))
      by (apply candidate_parsed; exact (conj (proj1 K) (conj (checked_fitting _ _ R K) eq_refl))).
    rewrite M in P. apply candidate_parsed in P as [_ [_ P]]. exact P. }
  injection E as Rev L F S Ca Da Ea Cb Db Eb. rewrite L in H.
  pose proof (fun p j => same_content _ _ _ I p j H H') as V.
  assert (A : client_programs C ClientA = client_programs D ClientA)
    by exact (same_program _ _ Ca Da Ea (V (CodePart RoleA)) (V (DataPart RoleA))).
  assert (B : client_programs C ClientB = client_programs D ClientB)
    by exact (same_program _ _ Cb Db Eb (V (CodePart RoleB)) (V (DataPart RoleB))).
  destruct K as [[U [T1 P]] [_ [_ [_ [_ G]]]]], K' as [[U' [T2 P']] [_ [_ [_ [_ G']]]]].
  repeat split; try assumption.
  - rewrite U, U'. reflexivity.
  - rewrite T1, T2. reflexivity.
  - intros r op p. rewrite P, P'. reflexivity.
  - destruct (client_programs C), (client_programs D). f_equal; assumption.
  - exact (Stores _ _ (V StorePart)).
  - exact (Grants _ _ G G' (V GrantsPart)).
Qed.

(* The sample profile with the manifest and its size in place. *)
Definition manifest_profile : Profile :=
  let T := example_profile in let f := kernel_footprint T in
  {| profile_revision := profile_revision T; costs := costs T;
     kernel_footprint :=
       {| needed_size := fun p => match p with Input => 448 | _ => needed_size f p end;
          part_alignment := part_alignment f; guard_gap := guard_gap f |};
     boot_bytes := boot_bytes T; text_bytes := text_bytes T; fixed_bytes := fixed_bytes T;
     service_bytes := service_bytes T; manifest_bytes := write_manifest;
     store_bytes := store_bytes T; grant_bytes := grant_bytes T |}.

Theorem image_sample :
  let T := manifest_profile in
  Faithful T /\ profile_revision T < 2 ^ 64 /\ (forall c, manifest_bytes T c = write_manifest c) /\
  needed_size (kernel_footprint T) Input = 448 /\ Checked T production /\
  forall v, exists I, HoldsBytes (candidate_layout production) (own_content T v production) I.
Proof.
  intros T. split; [exact example_faithful |]. do 3 (split; [reflexivity |]).
  assert (F : Fits (kernel_footprint T) (candidate_layout production)) by decided.
  split.
  - destruct matched_checked as [A [B [C [_ D]]]]. exact (conj A (conj B (conj C (conj F D)))).
  - intros v. eexists. eapply assemble_holds; [exact F |]. intros [| | | | | | | | |[]|[]]; discriminate.
Qed.

Print Assumptions same_input.
Print Assumptions same_program.
Print Assumptions one_candidate.
Print Assumptions image_sample.
