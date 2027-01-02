(* K2.3. Compare a parsed manifest with the trusted profile. *)
From Stdlib Require Import NArith List Lia Bool.
From stdpp Require Import base decidable finite list.
From K11 Require Import Shared Sample Facts.
From K1 Require Import Representable.
From K2 Require Import Outline Writer Examples Parser RoundTrip.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope list_scope.

Definition budget_checked (c : Costs) (b : Slots) : bool :=
  let d := demand c in
  let client := opening_demand d + admission_demand d + user_demand d * ordinary (hardware c) in
  (0 <? user_demand d) && (client <=? ticks_a b) && (client <=? ticks_b b) &&
  (service_demand d <=? ticks_serve_a b) && (service_demand d <=? ticks_serve_b b) &&
  forallb (fun n => (n + transition_demand d <=? guard_demand d) && (n + guard_demand d <? 2 ^ 64))
    [ticks_a b; ticks_serve_a b; ticks_b b; ticks_serve_b b].

Definition part_checked (f : KernelFootprint) (L : Layout) (p : Part) : bool :=
  (needed_size f p <=? part_size L p) && (part_start L p mod part_alignment f =? 0) &&
  (ram_base <=? part_start L p) && (part_start L p + part_size L p <=? fdt) &&
  (negb (is_window p) || representable_region (place_of L p)).
Definition clear_of (f : KernelFootprint) (L : Layout) (p q : Part) : bool :=
  part_start L p + part_size L p + guard_gap f <=? part_start L q.
Definition layout_checked (f : KernelFootprint) (L : Layout) : bool :=
  (part_start L Boot =? ram_base) && forallb (part_checked f L) all_parts &&
  forallb (fun p => forallb (fun q => bool_decide (p = q) || clear_of f L p q || clear_of f L q p) all_parts)
    all_parts &&
  forallb (fun r => 4096 <=? part_size L (page_part r)) [BootPage; ScratchPage; StackPage; InputPage].

Definition client_checked (L : Layout) (x : Client) (a : ClientOutline) : bool :=
  let code := CodePart (role_of x) in
  (code_length a <=? part_size L code) && (data_length a <=? part_size L (DataPart (role_of x))) &&
  (entry_address a mod 4 =? 0) && (part_start L code <=? entry_address a) &&
  (entry_address a + 4 <=? part_start L code + code_length a).

Definition host_answers (T : Profile) (m : Outline) : list bool :=
  let L := outline_layout m in
  [outline_revision m =? profile_revision T; budget_checked (costs T) (outline_slots m);
   layout_checked (kernel_footprint T) L;
   client_checked L ClientA (outline_clients m ClientA) && client_checked L ClientB (outline_clients m ClientB)].
Definition host_check (T : Profile) (l : ByteString) : option Outline :=
  match parse_manifest l with Some m => if forallb id (host_answers T m) then Some m else None | None => None end.

(* Each part has to be at least as large as in the larger layout. *)
Definition tight_footprint : KernelFootprint :=
  {| needed_size := part_size larger_layout; part_alignment := 16; guard_gap := 4096 |}.
Definition host_profile (f : KernelFootprint) : Profile :=
  let T := example_profile in
  {| profile_revision := 7; costs := costs T; kernel_footprint := f;
     boot_bytes := boot_bytes T; text_bytes := text_bytes T; fixed_bytes := fixed_bytes T;
     service_bytes := service_bytes T; manifest_bytes := write_manifest;
     store_bytes := store_bytes T; grant_bytes := grant_bytes T |}.

Definition host_cases : list (KernelFootprint * Outline) :=
  let f := tight_footprint in
  let extra p := {| needed_size := fun q => part_size larger_layout q + N.b2n (bool_decide (p = q));
                    part_alignment := 16; guard_gap := 4096 |} in
  let a := client_outline 20 5 0x80100008 in let b := client_outline 12 3 0x87d00004 in
  let claim r L s x y := Build_Outline r L ServeB s (per_client x y) in
  let slots := Build_Slots 64 64 64 25 in
  let usual := claim 7 larger_layout slots a b in
  let times x y z w := claim 7 larger_layout (Build_Slots x y z w) a b in
  let clients x y := claim 7 larger_layout slots x y in
  let move p start size :=
    let e q := if bool_decide (p = q) then extent start size else place_of larger_layout q in
    let L := Build_Layout (e Boot) (e Text) (e FixedData) (e KernelState) (e Stack) (e Scratch) (e Input)
      (e StorePart) (e GrantsPart) (e (CodePart RoleA)) (e (CodePart RoleB)) (e (CodePart RoleS))
      (e (DataPart RoleA)) (e (DataPart RoleB)) (e (DataPart RoleS)) in
    claim 7 L slots a b in
  [(f, usual);
   (f, move Stack 0x80040000 0x4011);
   (f, claim 8 larger_layout slots a b);
   (f, times 63 64 64 25);
   (f, times 64 64 64 24);
   (f, times 64 65 64 25);
   (f, move Boot 0x80001000 0x3000);
   (extra (CodePart RoleS), usual);
   (extra (DataPart RoleS), usual);
   (f, move Stack 0x80040000 0x400f);
   (example_footprint, move Stack 0x80040000 4095);
   (f, move Text 0x80010008 0x5010);
   (f, move Text 0x7fff0000 0x5010);
   (f, move Stack 0x87dfbff0 0x4011);
   (f, move Scratch 0x80044000 0x1800);
   (f, move Scratch 0x80045000 0x1800);
   (example_footprint, move KernelState 0x80010010 0);
   (f, move (DataPart RoleS) 0x80400000 0x3000);
   (f, move (DataPart RoleS) 0x80301000 0x2000);
   (f, clients a (client_outline 12 3 0x87d0000c));
   (f, clients a (client_outline 14 3 0x87d0000c));
   (f, clients (client_outline 20 5 0x80100006) b);
   (f, clients (client_outline 20 5 0x800ffffc) b);
   (f, clients a (client_outline 0 3 0x87d00000));
   (f, clients a (client_outline 0x40001 3 0x87d00004));
   (f, clients a (client_outline 12 0x20001 0x87d00004))].

(* Revision, budget, layout and both clients, in that order. *)
Theorem host_case_answers :
  map (fun '(f, m) => host_answers (host_profile f) m) host_cases =
  [[true; true; true; true]; [true; true; true; true]; [false; true; true; true];
   [true; false; true; true]; [true; false; true; true]; [true; false; true; true];
   [true; true; false; true]; [true; true; false; true]; [true; true; false; true]; [true; true; false; true];
   [true; true; false; true]; [true; true; false; true]; [true; true; false; true]; [true; true; false; true];
   [true; true; false; true]; [true; true; false; true]; [true; true; false; true]; [true; true; false; true];
   [true; true; false; true];
   [true; true; true; false]; [true; true; true; false]; [true; true; true; false]; [true; true; true; false];
   [true; true; true; false]; [true; true; true; false]; [true; true; true; false]].
Proof. vm_compute. reflexivity. Qed.

Theorem budget_exact c b : budget_checked c b = true <-> BudgetOK c b.
Proof.
  unfold budget_checked, BudgetOK. cbn [forallb]. rewrite !andb_true_iff, !N.ltb_lt, !N.leb_le. split.
  - intros H. split; [tauto |]. split; intros []; cbn [slot_ticks own_slot service_slot]; tauto.
  - intros [U [X S]]. pose proof (X ClientA). pose proof (X ClientB).
    pose proof (S SlotA). pose proof (S ServeA). pose proof (S SlotB). pose proof (S ServeB).
    cbn [slot_ticks own_slot service_slot] in *. tauto.
Qed.

Theorem layout_exact f L : layout_checked f L = true <-> Fits f L.
Proof.
  unfold layout_checked, clear_of. rewrite !andb_true_iff, N.eqb_eq, !forallb_forall. split.
  - intros [[[B R] G] P]. split; [exact B |]. split; [|split; [|split]].
    + intros p. specialize (R p (every_part p)). unfold part_checked in R.
      rewrite !andb_true_iff, !N.leb_le, N.eqb_eq in R. tauto.
    + intros p q N. specialize (G p (every_part p)). rewrite forallb_forall in G. specialize (G q (every_part q)).
      rewrite !orb_true_iff, !N.leb_le, bool_decide_eq_true in G. tauto.
    + intros r. apply N.leb_le, P. destruct r; cbn; tauto.
    + intros p W. specialize (R p (every_part p)). unfold part_checked in R.
      rewrite W, andb_true_iff in R. destruct R as [_ H]. cbn [negb orb] in H.
      unfold representable_region in H. rewrite !andb_true_iff, N.leb_le, !N.eqb_eq in H.
      unfold part_size, part_start. tauto.
  - intros F. pose proof F as [B [R [G [P _]]]]. repeat split.
    + exact B.
    + intros p _. specialize (R p). unfold part_checked. rewrite !andb_true_iff, !N.leb_le, N.eqb_eq.
      split; [tauto |]. destruct (is_window p) eqn:W; [apply (window_representable f L p F W) | reflexivity].
    + intros p _. rewrite forallb_forall. intros q _. rewrite !orb_true_iff, !N.leb_le, bool_decide_eq_true.
      destruct (decide (p = q)) as [E|N]; [tauto |]. specialize (G p q N). tauto.
    + intros r _. apply N.leb_le, P.
Qed.

Theorem clients_exact C : let m := outline_of C in
  client_checked (outline_layout m) ClientA (outline_clients m ClientA) &&
  client_checked (outline_layout m) ClientB (outline_clients m ClientB) = true <->
  Loadable (candidate_layout C) (client_programs C).
Proof.
  cbv zeta. unfold client_checked, Loadable. rewrite !andb_true_iff, !N.leb_le, !N.eqb_eq. cbn. split.
  - intros H []; cbn; tauto.
  - intros H. pose proof (H ClientA). pose proof (H ClientB). cbn in *. tauto.
Qed.

Theorem host_exact T l m :
  host_check T l = Some m <-> Fitting m /\ l = outline_bytes m /\ forallb id (host_answers T m) = true.
Proof.
  rewrite <- Logic.and_assoc, <- manifest_parsed. unfold host_check.
  destruct (parse_manifest l) as [n|]; [|split; [discriminate | intros [E _]; discriminate]]. split.
  - destruct (forallb id (host_answers T n)) eqn:A; [intros [= <-]; auto | discriminate].
  - intros [[= ->] A]. rewrite A. reflexivity.
Qed.

Lemma answers_exact T C : Shape C -> GrantsFormed (candidate_grants C) ->
  (forallb id (host_answers T (outline_of C)) = true <-> Checked T C).
Proof.
  intros S G. unfold host_answers. cbn [forallb]. unfold id.
  rewrite !andb_true_iff, N.eqb_eq, budget_exact, layout_exact.
  pose proof (clients_exact C) as E. cbv zeta in E. rewrite andb_true_iff in E. rewrite E. unfold Checked. cbn. tauto.
Qed.

(* For every candidate, right or wrong. The check does not see the grants. *)
Theorem host_candidate T C m : profile_revision T < 2 ^ 64 ->
  (host_check T (write_manifest C) = Some m /\ GrantsFormed (candidate_grants C) <->
   Checked T C /\ m = outline_of C).
Proof.
  intros R. rewrite host_exact, <- Logic.and_assoc, <- manifest_parsed, candidate_parsed. split.
  - intros [[[S [_ ->]] A] G]. split; [apply (answers_exact T C S G), A | reflexivity].
  - intros [K ->]. pose proof K as (S & _ & _ & _ & _ & G). split; [|exact G]. split.
    + exact (conj S (conj (checked_fitting T C R K) eq_refl)).
    + apply (answers_exact T C S G), K.
Qed.

(* The witness has no grants, and zeros for the code and data of both clients. *)
Theorem accepted_candidate T l m : host_check T l = Some m ->
  exists C, Checked T C /\ write_manifest C = l /\ outline_of C = m.
Proof.
  intros [_ [E A]]%host_exact.
  assert (R : outline_revision m = profile_revision T).
  { unfold host_answers in A. apply andb_true_iff in A as [R _]. apply N.eqb_eq, R. }
  set (zeros := fun n => repeat (number_byte 0) (N.to_nat n)).
  set (program := fun a => Build_ClientProgram (zeros (code_length a)) (zeros (data_length a)) (entry_address a)).
  set (d := Build_Deployment least_policy (outline_layout m) (outline_first m) (outline_slots m)
    (per_client (program (outline_clients m ClientA)) (program (outline_clients m ClientB)))).
  assert (O : outline_of (manifest_for T d) = m).
  { unfold outline_of, d, program, zeros. destruct m as [r L s b [[ca da ea] [cb db eb]]]. cbn in R |- *.
    rewrite !repeat_length, !N2Nat.id, R. reflexivity. }
  assert (S : Shape (manifest_for T d)) by (repeat split).
  exists (manifest_for T d). split; [|rewrite (shaped_manifest _ S), O, E; auto].
  apply (answers_exact T _ S (table_formed least_policy)). rewrite O. exact A.
Qed.

Theorem supported_admitted T d : profile_revision T < 2 ^ 64 -> Supported T d ->
  host_check T (write_manifest (manifest_for T d)) = Some (outline_of (manifest_for T d)).
Proof. intros R S. apply (host_candidate T _ _ R). split; [apply (manifest_valid T d S) | reflexivity]. Qed.

(* Bounds for the first four bytes of Boot, the four pages that an image names and the entry of each client. *)
Theorem boot_pointers T l m : host_check T l = Some m ->
  let L := outline_layout m in
  part_start L Boot = ram_base /\ (forall j, j < 4 -> in_part L Boot (ram_base + j)) /\
  (forall r, let p := page_part r in
    ram_base <= part_start L p /\ part_start L p + part_size L p <= fdt /\ 4096 <= part_size L p) /\
  forall x, let a := outline_clients m x in let p := CodePart (role_of x) in
    entry_address a mod 4 = 0 /\ forall j, j < 4 ->
      in_part L p (entry_address a + j) /\ entry_address a + j < part_start L p + code_length a.
Proof.
  intros (C & (_ & _ & _ & (B & F & _ & P & _) & D & _) & _ & <-)%accepted_candidate.
  cbn [outline_of outline_layout]. split; [exact B |]. split; [|split].
  - intros j J. specialize (P BootPage). cbn [page_part] in P.
    unfold in_part, in_extent, part_start, part_size in *. lia.
  - intros r. destruct (F (page_part r)) as [_ [_ [S E]]]. exact (conj S (conj E (P r))).
  - intros x. specialize (D x). destruct x; cbn in *; unfold in_part, in_extent, part_start, part_size in *;
      (split; [tauto | intros j J; lia]).
Qed.

(* One accepted string. *)
Theorem larger_admitted :
  let T := host_profile tight_footprint in let C := manifest_for T (larger_deployment (costs T)) in
  host_check T (write_manifest C) = Some (outline_of C).
Proof.
  apply supported_admitted; [reflexivity |]. apply larger_supported.
  - unfold Roomy. decided.
  - apply sample_premises.
Qed.

Print Assumptions host_case_answers.
Print Assumptions budget_exact.
Print Assumptions layout_exact.
Print Assumptions clients_exact.
Print Assumptions host_exact.
Print Assumptions answers_exact.
Print Assumptions host_candidate.
Print Assumptions accepted_candidate.
Print Assumptions supported_admitted.
Print Assumptions boot_pointers.
Print Assumptions larger_admitted.
