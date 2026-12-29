(* K0.11 in Rocq. What holds of the definitions, for every profile and policy. *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base option list bitvector.definitions.
From SailStdpp Require Import Base.
From Riscv Require Import rv64d_types.
From K11 Require Import Shared Handoff.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope list_scope.

(* The authority relation is K0.1's list of 14 permissions. *)
Definition authority_list : list (Role * AccessKind * Object) := [
  (RoleA, ReadOp, CodeOf RoleA); (RoleA, ExecuteOp, CodeOf RoleA);
  (RoleA, ReadOp, DataOf RoleA); (RoleA, WriteOp, DataOf RoleA);
  (RoleB, ReadOp, CodeOf RoleB); (RoleB, ExecuteOp, CodeOf RoleB);
  (RoleB, ReadOp, DataOf RoleB); (RoleB, WriteOp, DataOf RoleB);
  (RoleS, ReadOp, CodeOf RoleS); (RoleS, ExecuteOp, CodeOf RoleS);
  (RoleS, ReadOp, DataOf RoleS); (RoleS, WriteOp, DataOf RoleS);
  (RoleS, ReadOp, StoreObject); (RoleS, ReadOp, GrantsObject)].
Theorem authority_exact r op o : authorised r op o = true <-> In (r, op, o) authority_list.
Proof.
  split.
  - destruct r, op, o as [[]|[]| | | |]; try discriminate; intros _; cbn; tauto.
  - cbn. intros H. repeat destruct H as [[= <- <- <-]|H]; try reflexivity. contradiction.
Qed.
Theorem write_confined r o : authorised r WriteOp o = true -> o = DataOf r.
Proof. destruct r, o as [[]|[]| | | |]; (reflexivity || discriminate). Qed.
Theorem peer_denied r owner op : r <> owner ->
  authorised r op (CodeOf owner) = false /\ authorised r op (DataOf owner) = false.
Proof. destruct r, owner, op; (contradiction || (split; reflexivity)). Qed.
Theorem kernel_devices_denied r op : authorised r op KernelObject = false /\ authorised r op DeviceObject = false.
Proof. destruct r, op; split; reflexivity. Qed.

(* 1. One shared premise, three uses. *)
Theorem accepted_split T P C I s : Accepted T P C I s <-> Structural T None C I s /\ Agrees P C.
Proof.
  unfold Accepted, Structural, Valid, Linked, own_content, Agrees.
  split; [intros [[K [G [D A]]] [B E]] | intros [[K [B E]] [G [D A]]]]; rewrite G, D, A in *; tauto.
Qed.
Theorem diagnostic_split T case P C I s : Diagnostic T case P C I s <->
  Structural T None C I s /\ candidate_grants C = with_mismatch case (policy_table P) /\
  candidate_store C = policy_store P /\ initial_data (client_programs C) = policy_data P.
Proof.
  unfold Diagnostic, Structural, own_content.
  split; [intros [K [G [D [A [B E]]]]] | intros [[K [B E]] [G [D A]]]]; rewrite D, A in *; tauto.
Qed.
Theorem fault_split T case C I s : FaultFixture T case C I s <-> Structural T (Some case) C I s /\ exists P, Agrees P C.
Proof.
  split; [intros [[P [K A]] [B E]] | intros [[K [B E]] [P A]]].
  - exact (conj (conj K (conj B E)) (ex_intro _ P A)).
  - exact (conj (ex_intro _ P (conj K A)) (conj B E)).
Qed.

(* 2. Every checked manifest, grant table and service variant has an instance. *)
Theorem table_formed P : GrantsFormed (policy_table P).
Proof. destruct P as [[] [] []]; intros [] []; cbn; repeat split. Qed.
Theorem mismatch_formed case t : GrantsFormed t -> GrantsFormed (with_mismatch case t).
Proof. intros F x k. pose proof (F x k) as H. destruct case, x, k; first [exact H | split; reflexivity]. Qed.
Theorem grants_free T C t : Checked T C -> GrantsFormed t -> Checked T (regranted C t).
Proof. intros [S [R [B [F [L _]]]]] W. exact (conj S (conj R (conj B (conj F (conj L W))))). Qed.

(* Lay the parts out as declared and load RAM with the result. The registers and vector entries that Entry does not
   mention keep any value. *)
Definition holds_address (L : Layout) (a : N) (p : Part) : bool :=
  (part_start L p <=? a) && (a <? part_start L p + part_size L p).
Definition part_at (L : Layout) (a : N) : option Part := List.find (holds_address L a) all_parts.
Definition assemble (L : Layout) (bytes : Part -> ByteString) : Image :=
  {| image_byte := fun a => option_map (fun p => pad (bytes p) (a - part_start L p)) (part_at L a);
     image_page := fun r => part_start L (page_part r) |}.
Definition handed_over (r : regstate) : regstate :=
  let r := register_set PC (Z_to_bv 64 0x80000000) (register_set cur_privilege Machine r) in
  let r := register_set mstatus (Z_to_bv 64 0x200000000) (register_set misa (Z_to_bv 64 0x8000000000100100) r) in
  let r := register_set mie (Z_to_bv 64 0) (register_set mip (Z_to_bv 64 0) r) in
  let r := register_set mtvec (Z_to_bv 64 0) (register_set menvcfg (Z_to_bv 64 0) r) in
  let r := register_set mcounteren (Z_to_bv 32 0) (register_set mcountinhibit (Z_to_bv 32 0) r) in
  let events := vec_init_fn 32 (fun i => if (i <? 3)%Z then vec_access_dec (register_lookup mhpmevent r) i
    else Z_to_bv 64 0) in
  let configs := vec_init_fn 64 (fun i => if (i <? 16)%Z then Z_to_bv 8 0
    else vec_access_dec (register_lookup pmpcfg_n r) i) in
  let addresses := vec_init_fn 64 (fun i => if (i <? 16)%Z then Z_to_bv 64 0
    else vec_access_dec (register_lookup pmpaddr_n r) i) in
  let r := register_set mhpmevent events (register_set marchid (Z_to_bv 64 42) r) in
  let r := register_set mhartid (Z_to_bv 64 0) (register_set mvendorid (Z_to_bv 32 0) r) in
  let r := register_set mimpid (Z_to_bv 64 0) (register_set mconfigptr (Z_to_bv 64 0) r) in
  let r := register_set pmpcfg_n configs (register_set pmpaddr_n addresses r) in
  register_set msip (Z_to_bv 32 0) (register_set mtimecmp (Z_to_bv 64 0) r).
Definition required_board : Board :=
  {| harts := 1; has_isa := true; can_fetch := true; can_read_scratch := true; can_write_scratch := true;
     can_write_stack := true; pmp_count := 16; pmp_granularity := 4; plic_enable := fun _ => Z_to_bv 32 0;
     plic_threshold := Z_to_bv 32 0 |}.
Definition handoff_of (r : regstate) (I : Image) : HandoffState :=
  {| regs := handed_over r; board := required_board;
     memory := fun a => match image_byte I (Z.to_N a) with Some b => b | None => Z_to_bv 8 0 end |}.

Lemma every_part p : In p all_parts.
Proof. destruct p as [| | | | | | | | |[]|[]]; cbn; tauto. Qed.
Lemma holds_address_spec L a p : holds_address L a p = true <-> in_part L p a.
Proof. unfold holds_address, in_part. rewrite andb_true_iff, N.leb_le, N.ltb_lt. reflexivity. Qed.
Theorem parts_apart f L p q a : Fits f L -> in_part L p a -> in_part L q a -> p = q.
Proof.
  intros [_ [_ [A _]]] [Lp Up] [Lq Uq]. assert (D : {p = q} + {p <> q}) by repeat decide equality.
  destruct D as [E|N]; [exact E |].
  unfold part_start, part_size in A. destruct (A p q N); lia.
Qed.
Theorem assemble_byte f L bytes p a : Fits f L -> in_part L p a ->
  image_byte (assemble L bytes) a = Some (pad (bytes p) (a - part_start L p)).
Proof.
  intros F H. cbn [assemble image_byte]. destruct (part_at L a) as [q|] eqn:E.
  - apply find_some in E as [_ E]. apply holds_address_spec in E. rewrite (parts_apart f L p q a F H E). reflexivity.
  - apply (proj2 (holds_address_spec L a p)) in H. rewrite (find_none _ _ E p (every_part p)) in H. discriminate.
Qed.
Theorem assemble_holds f L bytes : Fits f L -> (forall p, N.of_nat (length (bytes p)) <= part_size L p) ->
  HoldsBytes L bytes (assemble L bytes).
Proof.
  intros F S. split; [|split].
  - intros p. split; [exact (S p) |]. intros j J.
    rewrite (assemble_byte f L bytes p) by (exact F || (split; unfold part_start, part_size in *; lia)).
    do 2 f_equal. lia.
  - intros a b. cbn [assemble image_byte]. destruct (part_at L a) as [q|] eqn:E; [| discriminate].
    apply find_some in E as [_ E]. exists q. apply holds_address_spec. exact E.
  - reflexivity.
Qed.

Local Tactic Notation "entry_cases" ident(i) integer(n) :=
  rewrite <- (Z2Nat.id i) by lia; generalize (Z.to_nat i) (Z2Nat.id i ltac:(lia)); intros j Hj;
  do n (destruct j as [|j]; [solve [repeat split | lia] |]); lia.
Lemma handed_over_words r :
  let r := handed_over r in
  register_lookup PC r = Z_to_bv 64 0x80000000 /\ register_lookup cur_privilege r = Machine /\
  register_lookup mstatus r = Z_to_bv 64 0x200000000 /\ register_lookup misa r = Z_to_bv 64 0x8000000000100100 /\
  Controls r /\ Identity r /\ register_lookup msip r = Z_to_bv 32 0 /\ register_lookup mtimecmp r = Z_to_bv 64 0 /\
  forall i, (0 <= i < 16)%Z -> vec_access_dec (register_lookup pmpcfg_n r) i = Z_to_bv 8 0 /\
    vec_access_dec (register_lookup pmpaddr_n r) i = Z_to_bv 64 0.
Proof.
  destruct r. unfold Controls, Identity. repeat apply conj; try reflexivity.
  - right. reflexivity.
  - intros i Hi. entry_cases i 32.
  - intros i Hi. entry_cases i 16.
Qed.
Lemma loaded_byte r I a :
  byte_at (handoff_of r I) a = match image_byte I a with Some b => b | None => Z_to_bv 8 0 end.
Proof. cbn. rewrite N2Z.id. reflexivity. Qed.
Lemma empty_page f L bytes I r (page : Page) j : Fits f L -> HoldsBytes L bytes I -> bytes (page_part page) = [] ->
  j < 4096 -> byte_at (handoff_of r I) (image_page I page + j) = Z_to_bv 8 0.
Proof.
  intros [_ [_ [_ [W _]]]] [H [_ S]] E J. rewrite loaded_byte, S.
  destruct (H (page_part page)) as [_ B]. rewrite B, E by (pose proof (W page); lia).
  unfold pad. destruct (N.to_nat j); reflexivity.
Qed.
Theorem loaded_entry f L bytes I r : Fits f L -> HoldsBytes L bytes I -> bytes Stack = [] -> bytes Scratch = [] ->
  Entry I (handoff_of r I).
Proof.
  intros F H St Sc. destruct (handed_over_words r) as [Pc [Mode [Status [Isa [Con [Id [Soft [Cmp Pmp]]]]]]]].
  split; [| intros a b E; rewrite loaded_byte, E; reflexivity].
  split; [| split; [reflexivity |]].
  - do 3 (split; [reflexivity |]). split; [reflexivity |]. split; [exact Pc |]. split; [exact Mode |].
    split; [reflexivity |]. split; [cbn [handoff_of regs]; rewrite Status; reflexivity |].
    intros j _. rewrite loaded_byte. reflexivity.
  - split; [exact Status |]. split; [exact Isa |]. split; [exact Con |]. split; [exact Id |]. split; [| split].
    + split; [exact Pmp | split; reflexivity].
    + split; [exact Soft |]. split; [exact Cmp |]. split; reflexivity.
    + intros j J. split; [exact (empty_page f L bytes I r ScratchPage j F H Sc J) |].
      split; [exact (empty_page f L bytes I r StackPage j F H St J) |].
      rewrite loaded_byte. reflexivity.
Qed.

Theorem content_short T v C p : Sized T -> Checked T C ->
  N.of_nat (length (own_content T v C p)) <= part_size (candidate_layout C) p.
Proof.
  intros S K. pose proof (S v C K p) as N. destruct K as [_ [_ [_ [[_ [F _]] [B _]]]]].
  pose proof (proj1 (F p)) as M. destruct (B ClientA) as [Ca [Da _]], (B ClientB) as [Cb [Db _]].
  destruct p as [| | | | | | | | |[]|[]]; try assumption;
    (etransitivity; [apply N; intros []; split; discriminate | exact M]).
Qed.
Theorem structural_exists T v C r : Sized T -> Checked T C ->
  let I := assemble (candidate_layout C) (own_content T v C) in Structural T v C I (handoff_of r I).
Proof.
  intros S K I. pose proof K as [_ [_ [_ [F _]]]].
  assert (H : HoldsBytes (candidate_layout C) (own_content T v C) I)
    by exact (assemble_holds _ _ _ F (fun p => content_short T v C p S K)).
  exact (conj K (conj H (loaded_entry _ _ _ _ r F H eq_refl eq_refl))).
Qed.
(* The bound is written out, so that a stricter GrantsFormed would leave this without a proof. *)
Theorem shared_free T v C t r : Sized T -> Checked T C ->
  (forall x k g, granted_pair t x k = Some g -> fst g < 256 /\ snd g < 256) ->
  exists I, Structural T v (regranted C t) I (handoff_of r I).
Proof.
  intros S K W. eexists. apply structural_exists; [exact S |]. apply grants_free; [exact K |].
  intros x k. destruct (granted_pair t x k) as [g|] eqn:E; [exact (W x k g E) | exact Logic.I].
Qed.

(* 3. All three branches are inhabited, and production approval refuses two of them. *)
Theorem branches T P C r : Sized T -> Valid T P C ->
  (exists I, Accepted T P C I (handoff_of r I)) /\
  (forall case, exists I,
    Diagnostic T case P (regranted C (with_mismatch case (policy_table P))) I (handoff_of r I)) /\
  forall case, exists I, FaultFixture T case C I (handoff_of r I).
Proof.
  intros S [K A]. split; [|split].
  - eexists. apply accepted_split. split; [apply structural_exists; assumption | exact A].
  - intros case. eexists. apply diagnostic_split. split; [| exact (conj eq_refl (proj2 A))].
    apply structural_exists; [exact S |]. exact (grants_free T C _ K (mismatch_formed case _ (table_formed P))).
  - intros case. eexists. apply fault_split. split; [apply structural_exists; assumption | exists P; exact A].
Qed.
Theorem mismatch_not_approved case t P : with_mismatch case t <> policy_table P.
Proof.
  intros E. pose proof (f_equal (fun u => granted_pair u ClientA (case_key case)) E) as H.
  destruct P as [[] [] ?], case; discriminate H.
Qed.
Theorem diagnostic_refused T case P P' C I s : Diagnostic T case P C I s -> ~ Valid T P' C.
Proof.
  intros [_ [G _]] [_ [G' _]]. rewrite G in G'. exact (mismatch_not_approved case (policy_table P) P' G').
Qed.
Lemma pad_beyond l j : N.of_nat (length l) <= j -> pad l j = Z_to_bv 8 0.
Proof. intros H. apply nth_overflow. lia. Qed.
(* Two contents that hold in one part of the same image are equal, zeros included. *)
Theorem same_content L bytes bytes' I p j : HoldsBytes L bytes I -> HoldsBytes L bytes' I ->
  pad (bytes p) j = pad (bytes' p) j.
Proof.
  intros [H _] [H' _]. destruct (H p) as [S B], (H' p) as [S' B'].
  destruct (N.lt_ge_cases j (part_size L p)) as [Lt|Ge].
  - specialize (B j Lt). rewrite (B' j Lt) in B. injection B as E. symmetry. exact E.
  - rewrite !pad_beyond by lia. reflexivity.
Qed.
Theorem fault_refused T case P C I s : Distinct T -> FaultFixture T case C I s -> ~ Linked T P C I.
Proof.
  intros D [[P' [[_ [_ [_ [F _]]]] _]] [H _]] K. destruct (D (candidate_layout C) case F) as [j N].
  exact (N (same_content _ _ _ I (CodePart RoleS) j H K)).
Qed.
Theorem images_apart T case P P' C C' I s s' : Faithful T -> Accepted T P C I s -> Diagnostic T case P' C' I s' ->
  candidate_layout C <> candidate_layout C'.
Proof.
  intros [_ F] [_ [B _]] [[_ [_ [_ [_ [_ W]]]]] [G [_ [_ [B' _]]]]] E. unfold Linked in B. rewrite E in B.
  pose proof (F _ _ (table_formed P) W (fun j => same_content _ _ _ I GrantsPart j B B')) as Same.
  rewrite G in Same. symmetry in Same. exact (mismatch_not_approved case (policy_table P') P Same).
Qed.

(* 4. Both directions of existence. *)
Theorem accepted_supported T P C I s : Accepted T P C I s -> Supported T (deployed P C).
Proof. intros [[[_ [_ [B [F [L _]]]]] [_ [_ D]]] _]. exact (conj F (conj L (conj B D))). Qed.
Theorem one_image T P C I I' a : Linked T P C I -> Linked T P C I' -> image_byte I a = image_byte I' a.
Proof.
  assert (One : forall J J' b, Linked T P C J -> Linked T P C J' -> image_byte J a = Some b ->
    image_byte J' a = Some b).
  { intros J J' b [H [O _]] [H' _] E. destruct (O a b E) as [p [Lo Hi]].
    fold (part_start (candidate_layout C) p) (part_size (candidate_layout C) p) in Lo, Hi.
    destruct (H p) as [_ B], (H' p) as [_ B'].
    assert (J0 : a - part_start (candidate_layout C) p < part_size (candidate_layout C) p) by lia.
    specialize (B _ J0). specialize (B' _ J0).
    replace (part_start (candidate_layout C) p + (a - part_start (candidate_layout C) p)) with a in B, B' by lia.
    rewrite B', <- B. exact E. }
  intros K K'. destruct (image_byte I a) as [b|] eqn:E; [symmetry; exact (One I I' b K K' E) |].
  destruct (image_byte I' a) as [b|] eqn:E'; [| reflexivity].
  rewrite (One I' I b K' K E') in E. discriminate E.
Qed.
(* A policy and a manifest determine the image. *)
Theorem linked_unique T P C I I' : Linked T P C I -> Linked T P C I' ->
  (forall a, image_byte I a = image_byte I' a) /\ forall r, image_page I r = image_page I' r.
Proof.
  intros K K'. split; [intros a; exact (one_image T P C I I' a K K') |].
  intros r. destruct K as [_ [_ E]], K' as [_ [_ E']]. rewrite E, E'. reflexivity.
Qed.
Definition manifest_for (T : Profile) (d : Deployment) : Candidate :=
  {| candidate_revision := profile_revision T; subjects := [0; 1; 2]; routes := [(0, 2); (1, 2)];
     requested_access := fun r op p => authorised r op (object_of p); candidate_layout := deployed_layout d;
     first_slot := deployed_phase d; slot_lengths := deployed_slots d; client_programs := deployed_programs d;
     candidate_store := policy_store (deployed_policy d); candidate_grants := policy_table (deployed_policy d) |}.
Definition build_for (T : Profile) (d : Deployment) : Candidate * Image :=
  let C := manifest_for T d in (C, assemble (candidate_layout C) (own_content T None C)).
Theorem manifest_valid T d : Supported T d -> Valid T (deployed_policy d) (manifest_for T d).
Proof.
  intros [F [L [B D]]]. split; [| exact (conj eq_refl (conj eq_refl D))].
  exact (conj (conj eq_refl (conj eq_refl (fun _ _ _ => eq_refl))) (conj eq_refl (conj B (conj F (conj L
    (table_formed (deployed_policy d))))))).
Qed.
Theorem buildable T r : Sized T -> Buildable T (build_for T) (handoff_of r).
Proof.
  intros S d D. destruct (manifest_valid T d D) as [K A]. split; [destruct d; reflexivity |].
  apply accepted_split. split; [exact (structural_exists T None _ r S K) | exact A].
Qed.
Theorem supported_accepted T d r : Sized T -> Supported T d ->
  exists C I, deployed (deployed_policy d) C = d /\ Accepted T (deployed_policy d) C I (handoff_of r I).
Proof. intros S D. do 2 eexists. exact (buildable T r S d D). Qed.
(* r with every platform register as in p, and only the entries that Entry leaves open from p's three vectors. *)
Definition on_platform (p r : regstate) : regstate :=
  let r' := List.fold_left (fun r g => register_set g (register_lookup g p) r) platform_registers r in
  let r' := register_set mhpmevent (vec_init_fn 32 (fun i =>
    vec_access_dec (register_lookup mhpmevent (if (i <? 3)%Z then p else r)) i)) r' in
  let r' := register_set pmpcfg_n (vec_init_fn 64 (fun i =>
    vec_access_dec (register_lookup pmpcfg_n (if (i <? 16)%Z then r else p)) i)) r' in
  register_set pmpaddr_n (vec_init_fn 64 (fun i =>
    vec_access_dec (register_lookup pmpaddr_n (if (i <? 16)%Z then r else p)) i)) r'.
(* A structural state stays structural with any values of a platform in it. *)
Theorem platform_free T v C I s p : Structural T v C I s ->
  (forall g, In g platform_registers \/ register_lookup g (on_platform p (regs s)) = register_lookup g (regs s)) /\
  Structural T v C I {| regs := on_platform p (regs s); board := board s; memory := memory s |}.
Proof.
  destruct s as [r b m]. destruct r. cbn [regs board memory]. intros H. split.
  - intros [g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g]; destruct g;
      first [right; reflexivity | left; cbn; tauto].
  - destruct H as [K [H [[E [St [Status [Isa [Con [Id [[Pmp Gr] Rest]]]]]]] Ram]]].
    split; [exact K |]. split; [exact H |]. split; [| exact Ram].
    split; [exact E |]. split; [exact St |]. split; [exact Status |]. split; [exact Isa |]. split.
    + destruct Con as [Ie [Ip [Tv [En [Ct [Ih Ev]]]]]]. do 6 (split; [assumption |]).
      intros i Hi. rewrite <- (Ev i Hi). entry_cases i 32.
    + split; [exact Id |]. split; [| exact Rest]. split; [| exact Gr].
      intros i Hi. destruct (Pmp i Hi) as [<- <-]. entry_cases i 16.
Qed.
Theorem entry_envelope I s : Entry I s -> Envelope I s.
Proof. intros [[E _] _]. exact E. Qed.

(* 5. The public minimum of user work. *)
Theorem user_work c b x : BudgetOK c b -> 0 < user_demand (demand c) /\
  user_demand (demand c) * ordinary (hardware c)
    <= slot_ticks b (own_slot x) - opening_demand (demand c) - admission_demand (demand c).
Proof. intros [U [B _]]. split; [exact U |]. pose proof (proj1 (B x)). lia. Qed.
(* A deadline set outside the guard does not wrap. *)
Theorem deadline_fits c b s now : BudgetOK c b -> now + guard_demand (demand c) < 2 ^ 64 ->
  now + slot_ticks b s + transition_demand (demand c) < 2 ^ 64.
Proof. intros [_ [_ B]] O. pose proof (proj1 (B s)). lia. Qed.

(* 6. G(X), the cells of X with a matching grant. *)
Theorem approved_iff_granted P x k : Granted (policy_table P) x k <-> approves P x k = true.
Proof. destruct P as [[] [] [] ? ?], x, k; split; (reflexivity || discriminate). Qed.
(* Everything else may differ: key 1, a key without a grant and the peer's row. The stores here differ in one cell. *)
Theorem unseen_free t x y j D D' :
  (forall z i, ~ (z = y /\ i = j) -> stored_value D z i = stored_value D' z i) ->
  (forall k, y = x -> j = key_cell k -> ~ Granted t x k) -> Alike t x D D'.
Proof. intros S U k G. apply S. intros [Y J]. exact (U k (eq_sym Y) (eq_sym J) G). Qed.

Print Assumptions authority_exact.
Print Assumptions write_confined.
Print Assumptions peer_denied.
Print Assumptions kernel_devices_denied.
Print Assumptions accepted_split.
Print Assumptions diagnostic_split.
Print Assumptions fault_split.
Print Assumptions table_formed.
Print Assumptions mismatch_formed.
Print Assumptions grants_free.
Print Assumptions every_part.
Print Assumptions holds_address_spec.
Print Assumptions parts_apart.
Print Assumptions assemble_byte.
Print Assumptions assemble_holds.
Print Assumptions handed_over_words.
Print Assumptions loaded_byte.
Print Assumptions empty_page.
Print Assumptions loaded_entry.
Print Assumptions content_short.
Print Assumptions structural_exists.
Print Assumptions shared_free.
Print Assumptions branches.
Print Assumptions mismatch_not_approved.
Print Assumptions diagnostic_refused.
Print Assumptions pad_beyond.
Print Assumptions same_content.
Print Assumptions fault_refused.
Print Assumptions images_apart.
Print Assumptions accepted_supported.
Print Assumptions one_image.
Print Assumptions linked_unique.
Print Assumptions manifest_valid.
Print Assumptions buildable.
Print Assumptions supported_accepted.
Print Assumptions platform_free.
Print Assumptions entry_envelope.
Print Assumptions user_work.
Print Assumptions deadline_fits.
Print Assumptions approved_iff_granted.
Print Assumptions unseen_free.
