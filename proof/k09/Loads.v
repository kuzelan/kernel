(* K0.9. Also answer an aligned four-byte data load from ordinary RAM, so that
   a load which the protection lets through can finish. Every K0.6 execution
   carries over, because K0.6 gives such a request no reply. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types.
From K05 Require Import Effects Entry.
From K06 Require Import Replies.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition load_request a := MemReq.make (AK_Read (Read_plain, Load Data)) (Z_to_bv 64 a) tt 4 0.
Definition ram_load (q : MemReq.t) : bool :=
  match q.(MemReq.access_kind) with
  | AK_Read (Read_plain, Load Data) =>
      let a := bv_unsigned q.(MemReq.address) in
      ((0x80000000 <=? a) && (a <? 0x87e00000) && (a mod 4 =? 0)) &&
      N.eqb q.(MemReq.size) 4 && N.eqb q.(MemReq.num_tag) 0
  | _ => false
  end.

Lemma ram_load_exact q : ram_load q = true <->
  exists a, 0x80000000 <= a < 0x87e00000 /\ a mod 4 = 0 /\ q = load_request a.
Proof.
  split.
  - destruct q as [[[wk payload] | [rk payload]] addr [] size tags];
      cbn [ram_load MemReq.access_kind MemReq.address MemReq.size MemReq.num_tag]; [discriminate|].
    destruct rk; try discriminate. destruct payload as [[]| | | | | | |]; try discriminate.
    rewrite !Bool.andb_true_iff, Z.leb_le, Z.ltb_lt, Z.eqb_eq, !N.eqb_eq.
    intros [[[[L H] D] ->] ->]. exists (bv_unsigned addr).
    split; [split; assumption |]. split; [exact D |].
    unfold load_request. rewrite Z_to_bv_bv_unsigned. reflexivity.
  - intros (a & R & D & ->).
    unfold ram_load, load_request; cbn [MemReq.access_kind MemReq.address MemReq.size MemReq.num_tag].
    rewrite Z_to_bv_small by (change (bv_modulus 64) with (2^64); lia).
    rewrite D, (proj2 (Z.leb_le _ _) (proj1 R)), (proj2 (Z.ltb_lt _ _) (proj2 R)). reflexivity.
Qed.

(* The bytes a load gets are those a fetch of the same address gets. *)
Definition ram_word mem (q : MemReq.t) :
    (bv (8 * q.(MemReq.size)) * bv q.(MemReq.num_tag)) + Arch.abort :=
  inl (Z_to_bv (8 * q.(MemReq.size)) (read_le32 mem (bv_unsigned q.(MemReq.address))),
       Z_to_bv q.(MemReq.num_tag) 0).
Definition serve {T} (mem : ram) (s : regstate) (e : outcome (fun _ => exception) T) : option (T * regstate) :=
  match e in outcome _ U return option (U * regstate) with
  | MemRead q => if ram_load q then Some (ram_word mem q, s) else respond mem s (MemRead q)
  | other => respond mem s other
  end.
Definition load_reply {T} (mem : ram) (s : regstate) (e : outcome (fun _ => exception) T) : T -> regstate -> Prop :=
  match e in outcome _ U return U -> regstate -> Prop with
  | MemRead q => fun v u =>
      (exists a, 0x80000000 <= a < 0x87e00000 /\ a mod 4 = 0 /\ (q = fetch_request a \/ q = load_request a)) /\
      v = ram_word mem q /\ u = s
  | other => permitted_reply mem s other
  end.
Lemma reply_extends {T} mem s (e : outcome (fun _ => exception) T) v u : ram_reply mem s e v u ->
  load_reply mem s e v u.
Proof. destruct e; try exact id. intros [(a & R & D & E) W]. split; [exists a; tauto | exact W]. Qed.
Fixpoint serve_run {A} (mem : ram) (s : regstate) (m : M A) : execution A :=
  match m with
  | Ret x => Some (x, s, [])
  | Next e k => match serve mem s e with
    | Some (v, s') => prepend (IEvent e v) (serve_run mem s' (k v)) | None => None end
  end.

Lemma serve_extends {T} mem s (e : outcome (fun _ => exception) T) r : respond mem s e = Some r ->
  serve mem s e = Some r.
Proof.
  destruct e; cbn [serve]; try exact id. destruct (ram_load mr) eqn:L; [|exact id].
  apply ram_load_exact in L as (a & _ & _ & ->). discriminate.
Qed.
Lemma exec_extends {A} mem s (m : M A) r : exec mem s m = Some r -> serve_run mem s m = Some r.
Proof.
  revert s r. induction m as [y | T e k IH]; intros s r; cbn [exec serve_run]; [exact id |].
  destruct (respond mem s e) as [[v u]|] eqn:E; [|discriminate]. rewrite (serve_extends _ _ _ _ E).
  destruct (exec mem u (k v)) as [q|] eqn:K; [|discriminate]. rewrite (IH v u q K). exact id.
Qed.

Lemma serve_exact {T} mem s (e : outcome (fun _ => exception) T) v u : serve mem s e = Some (v, u) ->
  load_reply mem s e v u /\ forall w z, load_reply mem s e w z -> w = v /\ z = u.
Proof.
  destruct e; try exact (reply_exact mem s _ v u). cbn [serve respond load_reply].
  destruct (ram_load mr) eqn:L; [|destruct (ram_fetch mr) eqn:E; [|discriminate]]; intro H; inversion H; subst.
  1: apply ram_load_exact in L as (a & R & D & ->).
  2: apply ram_fetch_exact in E as (a & R & D & ->).
  all: split; [split; [exists a; tauto | split; reflexivity] | intros w z [_ W]; exact W].
Qed.

(* K0.6's Complete for this relation: progress and uniqueness at every node,
   the bound on every prefix, and the one complete trace. *)
Fixpoint load_events mem s (es : list k05_event) t : Prop :=
  match es with
  | [] => s = t
  | IEvent e v :: fs => exists u, load_reply mem s e v u /\ load_events mem u fs t
  end.
Fixpoint sole_path {A} mem s (m : M A) x t (es : list k05_event) : Prop :=
  match m with
  | Ret y => y = x /\ s = t /\ es = []
  | Next e k => exists v u fs, load_reply mem s e v u /\ es = IEvent e v :: fs /\
      forall w z, load_reply mem s e w z -> w = v /\ z = u /\ sole_path mem z (k w) x t fs
  end.
Fixpoint may_take {A} mem s (m : M A) (n : nat) : Prop :=
  match n, m with
  | O, _ => True
  | S _, Ret _ => False
  | S j, Next e k => exists v u, load_reply mem s e v u /\ may_take mem u (k v) j
  end.
Definition Served {A} mem s (m : M A) x t es : Prop :=
  sole_path mem s m x t es /\ ~ may_take mem s m (S (List.length es)) /\
  (iTrace_match m (es, inl x) /\ load_events mem s es t) /\
  forall tr u, iTrace_match m tr -> load_events mem s (fst tr) u -> tr = (es, inl x) /\ u = t.

Theorem serve_complete {A} mem s (m : M A) x t es : serve_run mem s m = Some (x, t, es) -> Served mem s m x t es.
Proof.
  intro H. assert (sole_path mem s m x t es /\ iTrace_match m (es, inl x) /\ load_events mem s es t) as (F & M & P).
  { revert s es H. induction m as [y | T e k IH]; intros s es; cbn [serve_run sole_path].
    - intro H. inversion H; subst. repeat split. apply TMSuccess.
    - destruct (serve mem s e) as [[v u]|] eqn:E; [|discriminate].
      destruct (serve_run mem u (k v)) as [[[a b] fs]|] eqn:K; [|discriminate].
      cbn [prepend]. intro H. inversion H; subst. destruct (serve_exact _ _ _ _ _ E) as [R U].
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

(* K0.6's Performs over the same relation, with one rule for each effect. *)
Definition Serves {A} mem s (m : M A) x ws bs n : Prop := exists es,
  serve_run mem s m = Some (x, updated ws s, es) /\ writes es = ws /\ buses es = bs /\ List.length es = n.
Lemma performs_serves {A} mem s (m : M A) x ws bs n : Performs mem s m x ws bs n -> Serves mem s m x ws bs n.
Proof. intros (es & E & rest). exists es. split; [exact (exec_extends _ _ _ _ E) | exact rest]. Qed.
Lemma serves_as {A} mem s (m : M A) x ws bs n y vs cs j :
  Serves mem s m x ws bs n -> x = y -> ws = vs -> bs = cs -> n = j -> Serves mem s m y vs cs j.
Proof. intros H -> -> -> ->. exact H. Qed.
Lemma serves_read {A} mem s r v (k : type_of_register r -> M A) x ws bs n :
  register_lookup r s = v -> Serves mem s (k v) x ws bs n -> Serves mem s (Next (RegRead r None) k) x ws bs (S n).
Proof.
  intros <- (es & E & <- & <- & <-). exists (rd_ev r (register_lookup r s) :: es).
  cbn [serve_run serve respond answer]. rewrite E. repeat split; reflexivity.
Qed.
Lemma serves_write {A} mem s r v w (k : unit -> M A) x ws bs n :
  w = v -> Serves mem (register_set r v s) (k tt) x ws bs n ->
  Serves mem s (Next (RegWrite r None w) k) x (put_reg r v :: ws) bs (S n).
Proof.
  intros -> (es & E & <- & <- & <-). exists (wr_ev r v :: es).
  cbn [serve_run serve respond answer]. rewrite E. repeat split; reflexivity.
Qed.
Definition load_event a (w : bv 32) : k05_event := IEvent (MemRead (load_request a)) (inl (w, Z_to_bv 0 0)).
Lemma serves_fetch {A} mem s a w (k : _ -> M A) x ws bs n :
  0x80000000 <= a < 0x87e00000 /\ a mod 4 = 0 -> read_le32 mem a = w ->
  Serves mem s (k (inl (Z_to_bv 32 w, Z_to_bv 0 0))) x ws bs n ->
  Serves mem s (Next (MemRead (fetch_request a)) k) x ws (bus_event a (Z_to_bv 32 w) :: bs) (S n).
Proof.
  intros R L (es & E & <- & <- & <-). exists (bus_event a (Z_to_bv 32 w) :: es).
  destruct (performs_fetch mem s a w (fun v => Ret v) _ [] [] 0 R L (performs_done _ _ _ _ eq_refl))
    as (fs & F & _ & B & N).
  destruct fs as [|f [|]]; try discriminate N. cbn [exec] in F.
  destruct (respond mem s (MemRead (fetch_request a))) as [[v u]|] eqn:G; [|discriminate]. inversion F; subst.
  cbn [serve_run]. rewrite (serve_extends _ _ _ _ G). cbn [updated writes List.fold_left] in *. rewrite E.
  repeat split; reflexivity.
Qed.
Lemma serves_load {A} mem s a w (k : _ -> M A) x ws bs n :
  0x80000000 <= a < 0x87e00000 /\ a mod 4 = 0 -> read_le32 mem a = w ->
  Serves mem s (k (inl (Z_to_bv 32 w, Z_to_bv 0 0))) x ws bs n ->
  Serves mem s (Next (MemRead (load_request a)) k) x ws (load_event a (Z_to_bv 32 w) :: bs) (S n).
Proof.
  intros [R D] <- (es & E & <- & <- & <-). exists (load_event a (Z_to_bv 32 (read_le32 mem a)) :: es).
  assert (bv_unsigned (Z_to_bv 64 a) = a) as L by (apply Z_to_bv_small; change (bv_modulus 64) with (2^64); lia).
  assert (serve mem s (MemRead (load_request a)) = Some (inl (Z_to_bv 32 (read_le32 mem a), Z_to_bv 0 0), s)) as G.
  { cbn [serve]. rewrite (proj2 (ram_load_exact _) (ex_intro _ a (conj R (conj D eq_refl)))).
    change (Some (@inl _ Arch.abort (Z_to_bv 32 (read_le32 mem (bv_unsigned (Z_to_bv 64 a))), Z_to_bv 0 0), s) =
            Some (inl (Z_to_bv 32 (read_le32 mem a), Z_to_bv 0 0), s)). rewrite L. reflexivity. }
  cbn [serve_run]. rewrite G, E. repeat split; reflexivity.
Qed.

(* Sail nests binds and early-return wrappers. Each passes the effects of the
   part that runs first through unchanged, so one rule covers every nesting. *)
Definition Passes {A B} (C : M A -> M B) : Prop := forall T (e : outcome (fun _ => exception) T) k,
  match e with RegRead _ _ | RegWrite _ _ _ | MemRead _ => True | _ => False end ->
  C (Next e k) = Next e (fun v => C (k v)).
Lemma serves_in {A B} (C : M A -> M B) mem s (m : M A) x ws bs n y vs cs j :
  Passes C -> Serves mem s m x ws bs n -> Serves mem (updated ws s) (C (Ret x)) y vs cs j ->
  Serves mem s (C m) y (ws ++ vs) (bs ++ cs) (n + j).
Proof.
  intros P (es & E & <- & <- & <-) (fs & F & <- & <- & <-). exists (es ++ fs).
  split; [|split; [apply writes_app | split; [apply buses_app | apply List.length_app]]].
  rewrite updated_app. revert E F. generalize (updated (writes es) s) as t. intro t. revert s es.
  induction m as [a | T e c IH]; intros s es; cbn [serve_run].
  - intros E F. inversion E; subst. exact F.
  - destruct (serve mem s e) as [[v u]|] eqn:R; [|discriminate].
    destruct (serve_run mem u (c v)) as [[[a t'] gs]|] eqn:K; [|discriminate].
    cbn [prepend]. intros E F. inversion E; subst. specialize (IH v u gs K F).
    rewrite P by (destruct e; exact I || discriminate R). cbn [serve_run]. rewrite R, IH. reflexivity.
Qed.
Lemma serves_after {A} mem s (m : M A) es t rest x ws bs n : Prefix mem s m es t rest -> Serves mem t rest x ws bs n ->
  Serves mem s m x (writes es ++ ws) (buses es ++ bs) (List.length es + n).
Proof.
  intros P (fs & F & <- & <- & <-). exists (es ++ fs).
  split; [|split; [apply writes_app | split; [apply buses_app | apply List.length_app]]].
  rewrite <- writes_app. induction P as [|s T e k v z es t rest E P IH]; [exact F |].
  pose proof (carry_reply mem mem s e _ eq_refl eq_refl E) as R.
  assert (z = updated (writes [IEvent e v]) s) as -> by exact (respond_updates _ _ _ _ _ R).
  cbn [serve_run]. rewrite (serve_extends _ _ _ _ R), (IH F), <- updated_app, <- writes_app. reflexivity.
Qed.

(* K0.6's Finished over this relation. *)
Definition Completes {A} mem s (m : M A) x t ws bs n : Prop := exists es,
  serve_run mem s m = Some (x, t, es) /\ Served mem s m x t es /\ writes es = ws /\ buses es = bs /\ List.length es = n.
Lemma serves_completes {A} mem s (m : M A) x ws bs n :
  Serves mem s m x ws bs n -> Completes mem s m x (updated ws s) ws bs n.
Proof.
  intros (es & E & rest). exists es. split; [exact E |]. split; [exact (serve_complete _ _ _ _ _ _ E) | exact rest].
Qed.

Print Assumptions ram_load_exact.
Print Assumptions reply_extends.
Print Assumptions serve_extends.
Print Assumptions exec_extends.
Print Assumptions serve_exact.
Print Assumptions serve_complete.
Print Assumptions performs_serves.
Print Assumptions serves_as.
Print Assumptions serves_read.
Print Assumptions serves_write.
Print Assumptions serves_fetch.
Print Assumptions serves_load.
Print Assumptions serves_in.
Print Assumptions serves_after.
Print Assumptions serves_completes.
