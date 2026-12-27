(* K0.6. Answer every aligned instruction word in ordinary RAM. K0.5 answered
   only its own two addresses, so carry its executions over by a lemma. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types.
From K05 Require Import Effects Entry.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* The relation names no address the program should reach. *)
Definition ram_fetch (q : MemReq.t) : bool :=
  match q.(MemReq.access_kind) with
  | AK_Read (Read_plain, InstructionFetch tt) =>
      let a := bv_unsigned q.(MemReq.address) in
      ((0x80000000 <=? a) && (a <? 0x87e00000) && (a mod 4 =? 0)) &&
      N.eqb q.(MemReq.size) 4 && N.eqb q.(MemReq.num_tag) 0
  | _ => false
  end.

Lemma ram_fetch_exact q : ram_fetch q = true <->
  exists a, 0x80000000 <= a < 0x87e00000 /\ a mod 4 = 0 /\ q = fetch_request a.
Proof.
  split.
  - destruct q as [[[wk payload] | [rk payload]] addr [] size tags];
      cbn [ram_fetch MemReq.access_kind MemReq.address MemReq.size MemReq.num_tag];
      [discriminate|].
    destruct rk; try discriminate.
    destruct payload as [| | | | | |[]|]; try discriminate.
    rewrite !Bool.andb_true_iff, Z.leb_le, Z.ltb_lt, Z.eqb_eq, !N.eqb_eq.
    intros [[[[L H] D] ->] ->]. exists (bv_unsigned addr).
    split; [split; assumption |]. split; [exact D |].
    unfold fetch_request. rewrite Z_to_bv_bv_unsigned. reflexivity.
  - intros (a & R & D & ->).
    unfold ram_fetch, fetch_request; cbn [MemReq.access_kind MemReq.address MemReq.size MemReq.num_tag].
    rewrite Z_to_bv_small by (change (bv_modulus 64) with (2^64); lia).
    rewrite D, (proj2 (Z.leb_le _ _) (proj1 R)), (proj2 (Z.ltb_lt _ _) (proj2 R)). reflexivity.
Qed.

(* Only the fetch differs from K0.5's responder. *)
Definition respond {T} (mem : ram) (s : regstate)
    (e : outcome (fun _ => exception) T) : option (T * regstate) :=
  match e in outcome _ U return option (U * regstate) with
  | MemRead q =>
      if ram_fetch q then
        Some (inl (Z_to_bv (8 * q.(MemReq.size))
                     (read_le32 mem (bv_unsigned q.(MemReq.address))),
                   Z_to_bv q.(MemReq.num_tag) 0), s)
      else None
  | other => answer mem s other
  end.

Fixpoint exec {A} (mem : ram) (s : regstate) (m : M A) : execution A :=
  match m with
  | Ret x => Some (x, s, [])
  | Next e k =>
      match respond mem s e with
      | Some (v, s') => prepend (IEvent e v) (exec mem s' (k v))
      | None => None
      end
  end.

Lemma exec_bind {A B} mem s (m : M A) (f : A -> M B) :
  exec mem s (iMon_bind m f) =
  match exec mem s m with
  | Some (x, s', es) =>
      match exec mem s' (f x) with
      | Some (y, s'', fs) => Some (y, s'', List.app es fs)
      | None => None
      end
  | None => None
  end.
Proof.
  revert s. induction m as [x | T e k IH]; intro s; cbn [iMon_bind exec].
  - destruct (exec mem s (f x)) as [[[y t] fs]|]; reflexivity.
  - destruct (respond mem s e) as [[v t]|]; [|reflexivity].
    rewrite IH. destruct (exec mem t (k v)) as [[[x u] es]|]; [|reflexivity].
    cbn [prepend]. destruct (exec mem u (f x)) as [[[y w] fs]|]; reflexivity.
Qed.

(* A completed K0.5 execution used at most two words of its RAM. Any RAM
   with the same two words gives the same result, state and events. *)
Lemma carry_reply {T} old mem s (e : outcome (fun _ => exception) T) r :
  read_le32 mem 0x80000000 = read_le32 old 0x80000000 ->
  read_le32 mem 0x80001000 = read_le32 old 0x80001000 ->
  answer old s e = Some r -> respond mem s e = Some r.
Proof.
  intros B U. destruct e; cbn [answer respond]; try discriminate; try exact id.
  destruct (is_fetch mr) eqn:E; [|discriminate].
  apply is_fetch_exact in E as [-> | ->]; intro H; rewrite <- H.
  - change (bv_unsigned (MemReq.address (fetch_request 0x80000000))) with 0x80000000.
    rewrite B. reflexivity.
  - change (bv_unsigned (MemReq.address (fetch_request 0x80001000))) with 0x80001000.
    rewrite U. reflexivity.
Qed.

Lemma carry {A} old mem s (m : M A) r :
  read_le32 mem 0x80000000 = read_le32 old 0x80000000 ->
  read_le32 mem 0x80001000 = read_le32 old 0x80001000 ->
  run old s m = Some r -> exec mem s m = Some r.
Proof.
  intros B U. revert s r. induction m as [y | T e k IH]; intros s r; cbn [run exec]; [exact id |].
  destruct (answer old s e) as [[v u]|] eqn:E; [|discriminate].
  rewrite (carry_reply _ _ _ _ _ B U E).
  destruct (run old u (k v)) as [q|] eqn:K; [|discriminate].
  rewrite (IH v u q K). exact id.
Qed.

(* The same premise as a relation. K0.5's read_le32_bytes fixes the order in
   which Sail sees these bytes. *)
Definition ram_reply {T} (mem : ram) (s : regstate)
    (e : outcome (fun _ => exception) T) : T -> regstate -> Prop :=
  match e in outcome _ U return U -> regstate -> Prop with
  | MemRead q => fun v u =>
      (exists a, 0x80000000 <= a < 0x87e00000 /\ a mod 4 = 0 /\ q = fetch_request a) /\
      v = inl (Z_to_bv (8 * q.(MemReq.size))
                 (read_le32 mem (bv_unsigned q.(MemReq.address))),
               Z_to_bv q.(MemReq.num_tag) 0) /\ u = s
  | other => permitted_reply mem s other
  end.

Fixpoint ram_events mem s (es : list k05_event) t : Prop :=
  match es with
  | [] => s = t
  | IEvent e v :: fs => exists u, ram_reply mem s e v u /\ ram_events mem u fs t
  end.

(* Progress and uniqueness at every node, then the bound on every prefix. *)
Fixpoint only_path {A} mem s (m : M A) x t (es : list k05_event) : Prop :=
  match m with
  | Ret y => y = x /\ s = t /\ es = []
  | Next e k =>
      exists v u fs, ram_reply mem s e v u /\ es = IEvent e v :: fs /\
      forall w z, ram_reply mem s e w z ->
        w = v /\ z = u /\ only_path mem z (k w) x t fs
  end.

Fixpoint can_take {A} mem s (m : M A) (n : nat) : Prop :=
  match n with
  | O => True
  | S j =>
      match m with
      | Ret _ => False
      | Next e k => exists v u, ram_reply mem s e v u /\ can_take mem u (k v) j
      end
  end.

Definition Complete {A} mem s (m : M A) x t es : Prop :=
  only_path mem s m x t es /\
  ~ can_take mem s m (S (List.length es)) /\
  (iTrace_match m (es, inl x) /\ ram_events mem s es t) /\
  forall tr u, iTrace_match m tr -> ram_events mem s (fst tr) u ->
               tr = (es, inl x) /\ u = t.

Lemma respond_exact {T} mem s (e : outcome (fun _ => exception) T) v u :
  respond mem s e = Some (v, u) ->
  ram_reply mem s e v u /\
  forall w z, ram_reply mem s e w z -> w = v /\ z = u.
Proof.
  destruct e; try exact (reply_exact mem s _ v u).
  cbn [respond ram_reply]. destruct (ram_fetch mr) eqn:E; [|discriminate].
  apply ram_fetch_exact in E. intro H. inversion H; subst.
  split; [split; [exact E | split; reflexivity] | intros w z [_ W]; exact W].
Qed.

Lemma exec_only {A} mem s (m : M A) x t es :
  exec mem s m = Some (x, t, es) ->
  only_path mem s m x t es /\ iTrace_match m (es, inl x) /\ ram_events mem s es t.
Proof.
  revert s es. induction m as [y | T e k IH]; intros s es; cbn [exec only_path].
  - intro H. inversion H; subst. repeat split. apply TMSuccess.
  - destruct (respond mem s e) as [[v u]|] eqn:E; [|discriminate].
    destruct (exec mem u (k v)) as [[[a b] fs]|] eqn:K; [|discriminate].
    cbn [prepend]. intro H. inversion H; subst.
    destruct (respond_exact _ _ _ _ _ E) as [R U].
    destruct (IH v u _ K) as (F & M & P). split; [|split].
    + exists v, u, fs. split; [exact R |]. split; [reflexivity |].
      intros w z W. destruct (U w z W) as [-> ->]. repeat split; exact F.
    + apply TMNext. exact M.
    + exists u. split; assumption.
Qed.

Lemma only_bound {A} mem s (m : M A) x t es :
  only_path mem s m x t es -> ~ can_take mem s m (S (List.length es)).
Proof.
  revert s es. induction m as [y | T e k IH]; intros s es F L.
  - exact L.
  - destruct F as (v & u & fs & _ & -> & all).
    destruct L as (w & z & W & L).
    exact (IH w z fs (proj2 (proj2 (all w z W))) L).
Qed.

Lemma only_unique {A} mem s (m : M A) tr x t es u :
  iTrace_match m tr -> only_path mem s m x t es ->
  ram_events mem s (fst tr) u -> tr = (es, inl x) /\ u = t.
Proof.
  intro H. revert s es. induction H as
    [T e k w fs r H IH | ty k w tr H IH | y | k msg]; intros s es F P.
  - destruct F as (v & z & gs & _ & -> & all).
    destruct P as (b & W & tail). destruct (all w b W) as [-> [_ K]].
    destruct (IH b gs K tail) as [E U]. inversion E; subst. split; reflexivity.
  - destruct F as (v & z & gs & bad & _). contradiction.
  - destruct F as [-> [-> ->]]. split; [reflexivity | symmetry; exact P].
  - destruct F as (v & z & gs & bad & _). contradiction.
Qed.

Theorem exec_complete {A} mem s (m : M A) x t es :
  exec mem s m = Some (x, t, es) -> Complete mem s m x t es.
Proof.
  intro H. destruct (exec_only _ _ _ _ _ _ H) as (F & M & P).
  split; [exact F |]. split; [exact (only_bound _ _ _ _ _ _ F) |].
  split; [split; assumption |].
  intros tr u Mtr. exact (only_unique _ _ _ _ _ _ _ _ Mtr F).
Qed.

(* Long read lists hide the effects that matter. State the ordered register
   writes and every bus operation. The whole trace remains under Complete. *)
Definition update := {r : register & type_of_register r}.
Definition put_reg r (v : type_of_register r) : update := existT r v.

Fixpoint writes (es : list k05_event) : list update :=
  match es with
  | [] => []
  | IEvent (RegWrite r _ v) _ :: fs => put_reg r v :: writes fs
  | _ :: fs => writes fs
  end.

(* Everything except register events, so no other request can hide here. *)
Fixpoint buses (es : list k05_event) : list k05_event :=
  match es with
  | [] => []
  | IEvent (RegRead _ _) _ :: fs | IEvent (RegWrite _ _ _) _ :: fs => buses fs
  | ev :: fs => ev :: buses fs
  end.

Definition updated (ws : list update) (s : regstate) : regstate :=
  List.fold_left (fun t w => register_set (projT1 w) (projT2 w) t) ws s.

(* The writes in order also give the exact final state. Finished adds that
   no other permitted execution exists. *)
Definition Performs {A} mem s (m : M A) x ws bs n : Prop := exists es,
  exec mem s m = Some (x, updated ws s, es) /\
  writes es = ws /\ buses es = bs /\ List.length es = n.

Definition Finished {A} mem s (m : M A) x t ws bs n : Prop := exists es,
  exec mem s m = Some (x, t, es) /\ Complete mem s m x t es /\
  writes es = ws /\ buses es = bs /\ List.length es = n.

Lemma performs_finished {A} mem s (m : M A) x ws bs n :
  Performs mem s m x ws bs n -> Finished mem s m x (updated ws s) ws bs n.
Proof.
  intros (es & E & rest). exists es.
  split; [exact E | split; [exact (exec_complete _ _ _ _ _ _ E) | exact rest]].
Qed.

Lemma respond_updates {T} mem s (e : outcome (fun _ => exception) T) v u :
  respond mem s e = Some (v, u) -> u = updated (writes [IEvent e v]) s.
Proof.
  destruct e; cbn [respond answer]; try discriminate;
    [| | destruct (ram_fetch mr); [|discriminate]]; intro H; inversion H; reflexivity.
Qed.

Lemma updated_app ws vs s : updated (ws ++ vs) s = updated vs (updated ws s).
Proof. apply List.fold_left_app. Qed.

Lemma writes_app es fs : writes (es ++ fs) = writes es ++ writes fs.
Proof.
  induction es as [|[T e v] es IH]; [reflexivity |].
  destruct e; cbn [List.app writes]; rewrite IH; reflexivity.
Qed.

Lemma buses_app es fs : buses (es ++ fs) = buses es ++ buses fs.
Proof.
  induction es as [|[T e v] es IH]; [reflexivity |].
  destruct e; cbn [List.app buses]; rewrite IH; reflexivity.
Qed.

Lemma exec_performs {A} mem s (m : M A) x t es :
  exec mem s m = Some (x, t, es) ->
  t = updated (writes es) s /\ Performs mem s m x (writes es) (buses es) (List.length es).
Proof.
  intro H. assert (t = updated (writes es) s) as ->.
  - revert s es H. induction m as [y | T e k IH]; intros s es; cbn [exec].
    + intro H. inversion H; subst. reflexivity.
    + destruct (respond mem s e) as [[v u]|] eqn:E; [|discriminate].
      destruct (exec mem u (k v)) as [[[a b] fs]|] eqn:K; [|discriminate].
      cbn [prepend]. intro H. inversion H; subst.
      change (IEvent e v :: fs) with ([IEvent e v] ++ fs).
      rewrite writes_app, updated_app, <- (respond_updates _ _ _ _ _ E). exact (IH v u fs K).
  - split; [reflexivity |]. exists es. repeat split. exact H.
Qed.

(* One rule for each effect. Reads leave no mark except in the count. *)
Lemma performs_done {A} mem s (x y : A) : x = y -> Performs mem s (Ret x) y [] [] 0.
Proof. intros ->. exists []. repeat split. Qed.

Lemma performs_read {A} mem s r v (k : type_of_register r -> M A) x ws bs n :
  register_lookup r s = v ->
  Performs mem s (k v) x ws bs n ->
  Performs mem s (Next (RegRead r None) k) x ws bs (S n).
Proof.
  intros <- (es & E & W & B & N). exists (rd_ev r (register_lookup r s) :: es).
  cbn [exec respond answer]. rewrite E, <- N. repeat split; assumption.
Qed.

Lemma performs_write {A} mem s r v w (k : unit -> M A) x ws bs n :
  w = v ->
  Performs mem (register_set r v s) (k tt) x ws bs n ->
  Performs mem s (Next (RegWrite r None w) k) x (put_reg r v :: ws) bs (S n).
Proof.
  intros -> (es & E & W & B & N). exists (wr_ev r v :: es).
  cbn [exec respond answer]. rewrite E, <- N. repeat split; [|exact B].
  exact (f_equal (cons (put_reg r v)) W).
Qed.

Lemma performs_fetch {A} mem s a w (k : _ -> M A) x ws bs n :
  0x80000000 <= a < 0x87e00000 /\ a mod 4 = 0 -> read_le32 mem a = w ->
  Performs mem s (k (inl (Z_to_bv 32 w, Z_to_bv 0 0))) x ws bs n ->
  Performs mem s (Next (MemRead (fetch_request a)) k) x ws
    (bus_event a (Z_to_bv 32 w) :: bs) (S n).
Proof.
  intros [R D] <- (es & E & W & B & N).
  exists (bus_event a (Z_to_bv 32 (read_le32 mem a)) :: es).
  assert (bv_unsigned (Z_to_bv 64 a) = a) as L
    by (apply Z_to_bv_small; change (bv_modulus 64) with (2^64); lia).
  assert (respond mem s (MemRead (fetch_request a)) =
          Some (inl (Z_to_bv 32 (read_le32 mem a), Z_to_bv 0 0), s)) as G.
  { cbn [respond]. rewrite (proj2 (ram_fetch_exact _) (ex_intro _ a (conj R (conj D eq_refl)))).
    change (Some (@inl _ Arch.abort (Z_to_bv 32 (read_le32 mem (bv_unsigned (Z_to_bv 64 a))), Z_to_bv 0 0), s) =
            Some (inl (Z_to_bv 32 (read_le32 mem a), Z_to_bv 0 0), s)).
    rewrite L. reflexivity. }
  cbn [exec]. rewrite G, E, <- N. repeat split; [exact W | exact (f_equal (cons _) B)].
Qed.

Lemma performs_bind {A B} mem s (m : M A) (k : A -> M B) x ws bs n y vs cs j :
  Performs mem s m x ws bs n ->
  Performs mem (updated ws s) (k x) y vs cs j ->
  Performs mem s (Defs.bind m k) y (ws ++ vs) (bs ++ cs) (n + j).
Proof.
  intros (es & E & <- & <- & <-) (fs & F & <- & <- & <-). exists (es ++ fs).
  unfold Defs.bind. rewrite exec_bind, E, F, updated_app.
  split; [reflexivity |]. split; [apply writes_app |].
  split; [apply buses_app | apply List.length_app].
Qed.

(* The same rule under a second continuation, as in combine_pair. *)
Lemma performs_nested {A B C} mem s (m : M A) (k : A -> M B) (l : B -> M C) x ws bs n y vs cs j :
  Performs mem s m x ws bs n ->
  Performs mem (updated ws s) (Defs.bind (k x) l) y vs cs j ->
  Performs mem s (Defs.bind (Defs.bind m k) l) y (ws ++ vs) (bs ++ cs) (n + j).
Proof.
  intros P Q.
  destruct (performs_bind mem s m (fun a => Defs.bind (k a) l) _ _ _ _ _ _ _ _ P Q) as (es & E & rest).
  exists es. split; [|exact rest]. rewrite <- E. unfold Defs.bind.
  rewrite !exec_bind. destruct (exec mem s m) as [[[a t] fs]|]; [|reflexivity].
  rewrite exec_bind. destruct (exec mem t (k a)) as [[[b u] gs]|]; [|reflexivity].
  destruct (exec mem u (l b)) as [[[d w] hs]|]; [|reflexivity].
  rewrite List.app_assoc. reflexivity.
Qed.

(* Resume a program after K0.5's exact Prefix of it. *)
Lemma performs_after {A} mem s (m : M A) es t rest x ws bs n :
  Prefix mem s m es t rest -> Performs mem t rest x ws bs n ->
  Performs mem s m x (writes es ++ ws) (buses es ++ bs) (List.length es + n).
Proof.
  intros P (fs & F & <- & <- & <-). rewrite <- writes_app, <- buses_app, <- List.length_app.
  apply (fun H => proj2 (exec_performs mem s m x (updated (writes fs) t) (es ++ fs) H)).
  induction P as [|s T e k v z es t rest E P IH]; [exact F |].
  cbn [exec]. rewrite (carry_reply mem mem s e _ eq_refl eq_refl E), (IH F). reflexivity.
Qed.

Print Assumptions ram_fetch_exact.
Print Assumptions exec_bind.
Print Assumptions carry_reply.
Print Assumptions carry.
Print Assumptions respond_exact.
Print Assumptions exec_only.
Print Assumptions only_bound.
Print Assumptions only_unique.
Print Assumptions exec_complete.
Print Assumptions performs_finished.
Print Assumptions respond_updates.
Print Assumptions updated_app.
Print Assumptions writes_app.
Print Assumptions buses_app.
Print Assumptions exec_performs.
Print Assumptions performs_done.
Print Assumptions performs_read.
Print Assumptions performs_write.
Print Assumptions performs_fetch.
Print Assumptions performs_bind.
Print Assumptions performs_nested.
Print Assumptions performs_after.
