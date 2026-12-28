(* K0.12. Also answer an aligned data load of one, two or eight bytes from
   ordinary RAM. Every K0.9 execution carries over. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types.
From K05 Require Import Effects Entry.
From K06 Require Import Replies.
From K09 Require Import Loads.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* The n bytes from a on, lowest address first. *)
Fixpoint read_le (mem : ram) (a : Z) (n : nat) : Z :=
  match n with O => 0 | S k => bv_unsigned (mem a) + 256 * read_le mem (a + 1) k end.
Definition sizes := [1; 2; 4; 8].
(* Membership in a short list. tauto would search the whole context. *)
Ltac in_list := cbn; repeat first [reflexivity | left; reflexivity | right].
Definition data_request a n := MemReq.make (AK_Read (Read_plain, Load Data)) (Z_to_bv 64 a) tt (Z.to_N n) 0.
Definition data_load (q : MemReq.t) : bool :=
  match q.(MemReq.access_kind) with
  | AK_Read (Read_plain, Load Data) =>
      let a := bv_unsigned q.(MemReq.address) in let n := Z.of_N q.(MemReq.size) in
      existsb (Z.eqb n) sizes && ((0x80000000 <=? a) && (a + n <=? 0x87e00000)) && (a mod n =? 0) &&
      N.eqb q.(MemReq.num_tag) 0
  | _ => false
  end.
Definition Aligned a n := In n sizes /\ 0x80000000 <= a /\ a + n <= 0x87e00000 /\ a mod n = 0.
Lemma data_load_exact q : data_load q = true <-> exists a n, Aligned a n /\ q = data_request a n.
Proof.
  split.
  - destruct q as [[[wk payload] | [rk payload]] addr [] size tags];
      cbn [data_load MemReq.access_kind MemReq.address MemReq.size MemReq.num_tag]; [discriminate |].
    destruct rk; try discriminate. destruct payload as [[]| | | | | | |]; try discriminate.
    rewrite !Bool.andb_true_iff, !Z.leb_le, Z.eqb_eq, N.eqb_eq, existsb_exists.
    intros [[[(n & I & E) [L H]] D] ->]. apply Z.eqb_eq in E. subst n. exists (bv_unsigned addr), (Z.of_N size).
    split; [exact (conj I (conj L (conj H D))) |]. unfold data_request. rewrite Z_to_bv_bv_unsigned, N2Z.id.
    reflexivity.
  - intros (a & n & (I & L & H & D) & ->).
    unfold data_load, data_request; cbn [MemReq.access_kind MemReq.address MemReq.size MemReq.num_tag].
    assert (0 < n <= 8) as N by (cbn [sizes In] in I; lia).
    rewrite Z_to_bv_small, Z2N.id by (change (bv_modulus 64) with (2^64); lia).
    rewrite D, (proj2 (Z.leb_le _ _) L), (proj2 (Z.leb_le _ _) H).
    replace (existsb (Z.eqb n) sizes) with true by (symmetry; apply existsb_exists; exists n; split;
      [exact I | apply Z.eqb_refl]).
    reflexivity.
Qed.
Definition ram_bytes mem (q : MemReq.t) : (bv (8 * q.(MemReq.size)) * bv q.(MemReq.num_tag)) + Arch.abort :=
  inl (Z_to_bv (8 * q.(MemReq.size)) (read_le mem (bv_unsigned q.(MemReq.address)) (N.to_nat q.(MemReq.size))),
       Z_to_bv q.(MemReq.num_tag) 0).
Definition supply {T} (mem : ram) (s : regstate) (e : outcome (fun _ => exception) T) : option (T * regstate) :=
  match e in outcome _ U return option (U * regstate) with
  | MemRead q => if data_load q then Some (ram_bytes mem q, s) else serve mem s (MemRead q)
  | other => serve mem s other
  end.
Definition data_reply {T} (mem : ram) (s : regstate) (e : outcome (fun _ => exception) T) : T -> regstate -> Prop :=
  match e in outcome _ U return U -> regstate -> Prop with
  | MemRead q => fun v u => (exists a n, Aligned a n /\ (q = data_request a n \/ n = 4 /\ q = fetch_request a)) /\
      v = ram_bytes mem q /\ u = s
  | other => permitted_reply mem s other
  end.
Lemma word_bytes mem a : read_le mem a 4 = read_le32 mem a.
Proof. unfold read_le32. cbn [read_le]. rewrite <- !Z.add_assoc. change (1 + 1) with 2. change (1 + 2) with 3.
  change (1 + (1 + 1)) with 3. lia. Qed.
Fixpoint supply_run {A} (mem : ram) (s : regstate) (m : M A) : execution A :=
  match m with
  | Ret x => Some (x, s, [])
  | Next e k => match supply mem s e with
    | Some (v, s') => prepend (IEvent e v) (supply_run mem s' (k v)) | None => None end
  end.
Lemma supply_extends {T} mem s (e : outcome (fun _ => exception) T) r : serve mem s e = Some r ->
  supply mem s e = Some r.
Proof.
  destruct e; cbn [supply]; try exact id. destruct (data_load mr) eqn:L; [|exact id].
  apply data_load_exact in L as (a & n & (I & _) & ->). cbn [serve].
  destruct (ram_load (data_request a n)) eqn:R; [|discriminate].
  assert (n = 4) as -> by (unfold ram_load, data_request in
    R; cbn [MemReq.access_kind MemReq.address MemReq.size MemReq.num_tag] in R;
    rewrite !Bool.andb_true_iff, N.eqb_eq in R; cbn [sizes In] in I; lia).
  intros <-. unfold ram_bytes, ram_word. cbn [data_request MemReq.size MemReq.address MemReq.num_tag].
  change (N.to_nat (Z.to_N 4)) with 4%nat. rewrite word_bytes. reflexivity.
Qed.
Lemma run_extends {A} mem s (m : M A) r : serve_run mem s m = Some r -> supply_run mem s m = Some r.
Proof.
  revert s r. induction m as [y | T e k IH]; intros s r; cbn [serve_run supply_run]; [exact id |].
  destruct (serve mem s e) as [[v u]|] eqn:E; [|discriminate]. rewrite (supply_extends _ _ _ _ E).
  destruct (serve_run mem u (k v)) as [q|] eqn:K; [|discriminate]. rewrite (IH v u q K). exact id.
Qed.
Lemma supply_exact {T} mem s (e : outcome (fun _ => exception) T) v u : supply mem s e = Some (v, u) ->
  data_reply mem s e v u /\ forall w z, data_reply mem s e w z -> w = v /\ z = u.
Proof.
  destruct e; try exact (reply_exact mem s _ v u). cbn [supply data_reply].
  enough (supply mem s (MemRead mr) = Some (v, u) -> (exists a n, Aligned a n /\ (mr = data_request a n \/ n = 4 /\
    mr = fetch_request a)) /\
    v = ram_bytes mem mr /\ u = s) as G
    by (intro H; destruct (G H) as (Q & -> & ->); split; [auto | intros w z [_ W]; exact W]).
  cbn [supply]. destruct (data_load mr) eqn:L.
  - intro H. injection H as <- <-. apply data_load_exact in L as (a & n & R & ->). split; [exists a, n; split;
      [exact R | left; reflexivity] | split; reflexivity].
  - cbn [serve]. destruct (ram_load mr) eqn:M.
    { apply ram_load_exact in M as (a & R & D & ->). exfalso. rewrite <- Bool.not_true_iff_false in L. apply L.
      apply data_load_exact. exists a, 4. split; [split; [in_list |] | reflexivity].
      Z.to_euclidean_division_equations; lia. }
    cbn [respond]. destruct (ram_fetch mr) eqn:F; [|discriminate]. intro H. injection H as <- <-.
    apply ram_fetch_exact in F as (a & R & D & ->). split; [|split; [|reflexivity]].
    + exists a, 4. split; [split; [in_list |] | right; split; reflexivity]. Z.to_euclidean_division_equations; lia.
    + unfold ram_bytes. cbn [fetch_request MemReq.size MemReq.address MemReq.num_tag]. change (N.to_nat 4) with 4%nat.
      rewrite word_bytes. reflexivity.
Qed.

(* Progress and uniqueness at every node, the bound on every prefix and the
   one complete trace, as K0.6 and K0.9 state them. *)
Fixpoint data_events mem s (es : list k05_event) t : Prop :=
  match es with
  | [] => s = t
  | IEvent e v :: fs => exists u, data_reply mem s e v u /\ data_events mem u fs t
  end.
Fixpoint one_path {A} mem s (m : M A) x t (es : list k05_event) : Prop :=
  match m with
  | Ret y => y = x /\ s = t /\ es = []
  | Next e k => exists v u fs, data_reply mem s e v u /\ es = IEvent e v :: fs /\
      forall w z, data_reply mem s e w z -> w = v /\ z = u /\ one_path mem z (k w) x t fs
  end.
Fixpoint goes_on {A} mem s (m : M A) (n : nat) : Prop :=
  match n, m with
  | O, _ => True
  | S _, Ret _ => False
  | S j, Next e k => exists v u, data_reply mem s e v u /\ goes_on mem u (k v) j
  end.
Definition Supplied {A} mem s (m : M A) x t es : Prop :=
  one_path mem s m x t es /\ ~ goes_on mem s m (S (List.length es)) /\
  (iTrace_match m (es, inl x) /\ data_events mem s es t) /\
  forall tr u, iTrace_match m tr -> data_events mem s (fst tr) u -> tr = (es, inl x) /\ u = t.
Theorem supply_complete {A} mem s (m : M A) x t es : supply_run mem s m = Some (x, t, es) -> Supplied mem s m x t es.
Proof.
  intro H. assert (one_path mem s m x t es /\ iTrace_match m (es, inl x) /\ data_events mem s es t) as (F & M & P).
  { revert s es H. induction m as [y | T e k IH]; intros s es; cbn [supply_run one_path].
    - intro H. inversion H; subst. repeat split. apply TMSuccess.
    - destruct (supply mem s e) as [[v u]|] eqn:E; [|discriminate].
      destruct (supply_run mem u (k v)) as [[[a b] fs]|] eqn:K; [|discriminate].
      cbn [prepend]. intro H. inversion H; subst. destruct (supply_exact _ _ _ _ _ E) as [R U].
      destruct (IH v u _ K) as (F & M & P). split; [|split].
      + exists v, u, fs. split; [exact R |]. split; [reflexivity |].
        intros w z W. destruct (U w z W) as [-> ->]. repeat split; exact F.
      + apply TMNext. exact M.
      + exists u. split; assumption. }
  split; [exact F |]. split; [|split; [split; assumption |]].
  - clear H M P. revert s es F. induction m as [y | T e k IH]; intros s es F L; [exact L |].
    destruct F as (v & u & fs & _ & -> & all). destruct L as (w & z & W & L).
    exact (IH w z fs (proj2 (proj2 (all w z W))) L).
  - clear H M P. intros tr u M. revert s es F. induction M as
      [T e k w fs r M IH | ty k w tr M IH | y | k msg]; intros s es F P.
    + destruct F as (v & z & gs & _ & -> & all). destruct P as (b & W & tail).
      destruct (all w b W) as [-> [_ K]]. destruct (IH b gs K tail) as [E U]. inversion E; subst. split; reflexivity.
    + destruct F as (v & z & gs & [] & _).
    + destruct F as [-> [-> ->]]. split; [reflexivity | symmetry; exact P].
    + destruct F as (v & z & gs & [] & _).
Qed.

(* Executions in sequence. *)
Lemma run_in {A B} (C : M A -> M B) mem s (m : M A) x t es r u fs : Passes C ->
  supply_run mem s m = Some (x, t, es) -> supply_run mem t (C (Ret x)) = Some (r, u, fs) ->
    supply_run mem s (C m) = Some (r, u, es ++ fs).
Proof.
  intro P. revert s es. induction m as [a | T e c IH]; intros s es; cbn [supply_run].
  - intros E F. inversion E; subst. exact F.
  - destruct (supply mem s e) as [[v z]|] eqn:R; [|discriminate].
    destruct (supply_run mem z (c v)) as [[[a w] gs]|] eqn:K; [|discriminate].
    cbn [prepend]. intros E F. inversion E; subst. specialize (IH v z gs K F).
    rewrite P by (destruct e; exact I || discriminate R). cbn [supply_run]. rewrite R, IH. reflexivity.
Qed.
Lemma run_after {A} mem s (m : M A) es t rest x u fs : Prefix mem s m es t rest ->
  supply_run mem t rest = Some (x, u, fs) -> supply_run mem s m = Some (x, u, es ++ fs).
Proof.
  intros P F. induction P as [|s T e k v z es t rest E P IH]; [exact F |].
  pose proof (carry_reply mem mem s e _ eq_refl eq_refl E) as R.
  cbn [supply_run]. rewrite (supply_extends _ _ _ _ (serve_extends _ _ _ _ R)), (IH F). reflexivity.
Qed.

(* K0.9's Serves over this relation. *)
Definition Does {A} mem s (m : M A) x ws bs n : Prop := exists es,
  supply_run mem s m = Some (x, updated ws s, es) /\ writes es = ws /\ buses es = bs /\ List.length es = n.
Lemma serves_does {A} mem s (m : M A) x ws bs n : Serves mem s m x ws bs n -> Does mem s m x ws bs n.
Proof. intros (es & E & rest). exists es. split; [exact (run_extends _ _ _ _ E) | exact rest]. Qed.
Lemma performs_does {A} mem s (m : M A) x ws bs n : Performs mem s m x ws bs n -> Does mem s m x ws bs n.
Proof. intro H. apply serves_does, performs_serves, H. Qed.
Lemma does_as {A} mem s (m : M A) x ws bs n y vs cs j :
  Does mem s m x ws bs n -> x = y -> ws = vs -> bs = cs -> n = j -> Does mem s m y vs cs j.
Proof. intros H -> -> -> ->. exact H. Qed.
Lemma does_read {A} mem s r v (k : type_of_register r -> M A) x ws bs n :
  register_lookup r s = v -> Does mem s (k v) x ws bs n -> Does mem s (Next (RegRead r None) k) x ws bs (S n).
Proof.
  intros <- (es & E & <- & <- & <-). exists (rd_ev r (register_lookup r s) :: es).
  cbn [supply_run supply serve respond answer]. rewrite E. repeat split; reflexivity.
Qed.
Lemma does_write {A} mem s r v w (k : unit -> M A) x ws bs n :
  w = v -> Does mem (register_set r v s) (k tt) x ws bs n ->
  Does mem s (Next (RegWrite r None w) k) x (put_reg r v :: ws) bs (S n).
Proof.
  intros -> (es & E & <- & <- & <-). exists (wr_ev r v :: es).
  cbn [supply_run supply serve respond answer]. rewrite E. repeat split; reflexivity.
Qed.
Definition data_event mem a n : k05_event := IEvent (MemRead (data_request a n)) (ram_bytes mem (data_request a n)).
Lemma does_load {A} mem s a n (k : _ -> M A) x ws bs j :
  Aligned a n -> Does mem s (k (ram_bytes mem (data_request a n))) x ws bs j ->
  Does mem s (Next (MemRead (data_request a n)) k) x ws (data_event mem a n :: bs) (S j).
Proof.
  intros R (es & E & <- & <- & <-). exists (data_event mem a n :: es). cbn [supply_run supply].
  rewrite (proj2 (data_load_exact _) (ex_intro _ a (ex_intro _ n (conj R eq_refl)))), E. repeat split; reflexivity.
Qed.
Lemma does_in {A B} (C : M A -> M B) mem s (m : M A) x ws bs n y vs cs j :
  Passes C -> Does mem s m x ws bs n -> Does mem (updated ws s) (C (Ret x)) y vs cs j ->
  Does mem s (C m) y (ws ++ vs) (bs ++ cs) (n + j).
Proof.
  intros P (es & E & <- & <- & <-) (fs & F & <- & <- & <-). exists (es ++ fs).
  split; [|split; [apply writes_app | split; [apply buses_app | apply List.length_app]]].
  rewrite updated_app. exact (run_in C _ _ _ _ _ _ _ _ _ P E F).
Qed.
(* Step a program under this relation, as K0.9 does under its own. *)
Ltac head_does f := lazymatch goal with |- @Does ?A ?m ?s ?t ?x ?w ?b ?n =>
  let u := f t in change (@Does A m s u x w b n) end.
Tactic Notation "asks" constr(name) :=
  let r := eval cbv beta in (name : register) in
  lazymatch goal with H : register_lookup r ?s = _ |- Does _ ?s _ _ _ _ _ =>
    eapply (does_read _ _ r); [exact H |] end.
(* Run a part of the program by what is already proved of it. *)
Ltac runs_part H :=
  let part := lazymatch type of H with Does _ _ ?m _ _ _ _ => m end in
  lazymatch goal with |- Does _ _ ?t _ _ _ _ => lazymatch eval pattern part in t with ?C _ =>
    eapply (does_in C _ _ part); [intros ? e ?; destruct e; intros []; reflexivity | exact H |];
      cbn [updated List.fold_left] end end.
Lemma does_done {A} mem s (x y : A) : y = x -> Does mem s (Ret y) x [] [] 0.
Proof. intro E. apply performs_does, performs_done, E. Qed.

Check supply_complete.

Print Assumptions data_load_exact.
Print Assumptions word_bytes.
Print Assumptions supply_extends.
Print Assumptions run_extends.
Print Assumptions supply_exact.
Print Assumptions supply_complete.
Print Assumptions run_in.
Print Assumptions run_after.
Print Assumptions serves_does.
Print Assumptions performs_does.
Print Assumptions does_as.
Print Assumptions does_read.
Print Assumptions does_write.
Print Assumptions does_load.
Print Assumptions does_in.
Print Assumptions does_done.
