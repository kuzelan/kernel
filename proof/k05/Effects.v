(* K0.5, adapting K0.3 external responses for the generated Sail instruction monad. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types.

Import ListNotations Interface.
Local Open Scope Z_scope.

Definition ram := Z -> bv 8.
Definition read_le32 (mem : ram) (a : Z) : Z :=
  bv_unsigned (mem a) + 256 * bv_unsigned (mem (a + 1)) +
  65536 * bv_unsigned (mem (a + 2)) + 16777216 * bv_unsigned (mem (a + 3)).

Lemma read_le32_exact mem a :
  bv_unsigned (Z_to_bv 32 (read_le32 mem a)) = read_le32 mem a.
Proof.
  apply Z_to_bv_small. unfold read_le32.
  assert (H : forall x, 0 <= bv_unsigned (mem x) < 256)
    by (intro x; exact (bv_unsigned_in_range 8 (mem x))).
  change (bv_modulus 32) with 4294967296.
  specialize (H a) as H0. specialize (H (a + 1)) as H1.
  specialize (H (a + 2)) as H2. specialize (H (a + 3)) as H3.
  lia.
Qed.

(* The address space is unit. Require the entire physical address, without
   truncating to the number of implemented address bits. *)
Definition is_fetch (q : MemReq.t) : bool :=
  match q.(MemReq.access_kind) with
  | AK_Read (Read_plain, InstructionFetch tt) =>
      (Z.eqb (bv_unsigned q.(MemReq.address)) 0x80000000 ||
       Z.eqb (bv_unsigned q.(MemReq.address)) 0x80001000) &&
      N.eqb q.(MemReq.size) 4 && N.eqb q.(MemReq.num_tag) 0
  | _ => false
  end.

Definition fetch_request a :=
  MemReq.make (AK_Read (Read_plain, InstructionFetch tt))
    (Z_to_bv 64 a) tt 4 0.

Lemma is_fetch_exact q : is_fetch q = true <-> q = fetch_request 0x80000000 \/ q = fetch_request 0x80001000.
Proof.
  split; [|intros [-> | ->]; reflexivity].
  destruct q as [[[wk payload] | [rk payload]] addr [] size tags];
    cbn [is_fetch MemReq.access_kind MemReq.address MemReq.size MemReq.num_tag];
    [discriminate|].
  destruct rk; try discriminate.
  destruct payload as [| | | | | |[]|]; try discriminate.
  rewrite !Bool.andb_true_iff, Bool.orb_true_iff, !Z.eqb_eq, !N.eqb_eq.
  intros [[[Ha|Ha] ->] ->]; [left|right]; unfold fetch_request; f_equal; apply bv_eq; exact Ha.
Qed.

Definition k05_event := iEvent (fun _ => exception).

(* No default value for unhandled effects. In particular, a Choose anywhere
   on this path precludes success, even if one of its answers would work. *)
Definition answer {T} (mem : ram) (s : regstate)
    (e : outcome (fun _ => exception) T) : option (T * regstate) :=
  match e in outcome _ U return option (U * regstate) with
  | RegRead r _ => Some (register_lookup r s, s)
  | RegWrite r _ v => Some (tt, register_set r v s)
  | MemRead q =>
      if is_fetch q then
        let a := bv_unsigned q.(MemReq.address) in
        Some (inl (Z_to_bv (8 * q.(MemReq.size)) (read_le32 mem a),
                   Z_to_bv q.(MemReq.num_tag) 0), s)
      else None
  | _ => None
  end.

Definition execution (A : Type) := option (A * regstate * list k05_event).
Definition prepend {A} (ev : k05_event) (res : execution A) : execution A :=
  match res with
  | Some (x, s, es) => Some (x, s, ev :: es)
  | None => None
  end.

Fixpoint run {A} (mem : ram) (s : regstate) (m : M A) : execution A :=
  match m with
  | Ret x => Some (x, s, [])
  | Next e k =>
      match answer mem s e with
      | Some (v, s') => prepend (IEvent e v) (run mem s' (k v))
      | None => None
      end
  end.

Lemma run_read mem s r :
  run mem s (Defs.read_reg r) =
  Some (register_lookup r s, s, [IEvent (RegRead r None) (register_lookup r s)]).
Proof. reflexivity. Qed.

Lemma run_write mem s r v :
  run mem s (Defs.write_reg r v) =
  Some (tt, register_set r v s, [IEvent (RegWrite r None v) tt]).
Proof. reflexivity. Qed.

(* Defs.bytes_of_bv builds a list in decreasing index order. Check the
   indices used by Sail, including the byte at the lowest address. *)
Lemma read_le32_bytes mem a :
  let v := Defs.bytes_of_bv (n := 4) (Z_to_bv 32 (read_le32 mem a)) in
  vec_access_dec v 0 = mem a /\ vec_access_dec v 1 = mem (a + 1) /\
  vec_access_dec v 2 = mem (a + 2) /\ vec_access_dec v 3 = mem (a + 3).
Proof.
  intro v.
  assert (H : forall x, 0 <= bv_unsigned (mem x) < 256)
    by (intro x; exact (bv_unsigned_in_range 8 (mem x))).
  specialize (H a) as H0. specialize (H (a + 1)) as H1.
  specialize (H (a + 2)) as H2. specialize (H (a + 3)) as H3.
  set (w := Z_to_bv 32 (read_le32 mem a)).
  change (vec_access_dec v 0) with (bv_extract 0 8 w).
  change (vec_access_dec v 1) with (bv_extract 8 8 w).
  change (vec_access_dec v 2) with (bv_extract 16 8 w).
  change (vec_access_dec v 3) with (bv_extract 24 8 w).
  repeat split; apply bv_eq; rewrite bv_extract_unsigned; unfold w;
    rewrite read_le32_exact, Z.shiftr_div_pow2 by (cbv; discriminate);
    unfold bv_wrap, read_le32; change (bv_modulus 8) with 256;
    match goal with
    | |- context[2 ^ ?n] => let d := eval compute in (2 ^ n) in change (2 ^ n) with d
    end; lia.
Qed.

Lemma run_bind {A B} mem s (m : M A) (f : A -> M B) :
  run mem s (iMon_bind m f) =
  match run mem s m with
  | Some (x, s', es) =>
      match run mem s' (f x) with
      | Some (y, s'', fs) => Some (y, s'', List.app es fs)
      | None => None
      end
  | None => None
  end.
Proof.
  revert s. induction m as [x | T e k IH]; intro s; cbn [iMon_bind run].
  - destruct (run mem s (f x)) as [[[y t] fs]|]; reflexivity.
  - destruct (answer mem s e) as [[v t]|]; [|reflexivity].
    rewrite IH. destruct (run mem t (k v)) as [[[x u] es]|]; [|reflexivity].
    cbn [prepend]. destruct (run mem u (f x)) as [[[y w] fs]|]; reflexivity.
Qed.

Lemma run_trace {A} mem s (m : M A) x t es :
  run mem s m = Some (x, t, es) ->
  iTrace_match m (es, inl x) /\ pure_iTrace_aux es.
Proof.
  revert s es. induction m as [y | T e k IH]; intros s es; cbn [run].
  - intro H. inversion H; subst. split; [apply TMSuccess | exact I].
  - destruct (answer mem s e) as [[v u]|] eqn:E; [|discriminate].
    destruct (run mem u (k v)) as [[[z w] fs]|] eqn:K; [|discriminate].
    cbn [prepend]. intro H. inversion H; subst.
    destruct (IH v u _ K) as [Ht Hp]. split.
    + apply TMNext. exact Ht.
    + destruct e; try discriminate; exact Hp.
Qed.

(* The local machine supplies a reply and a successor register file.
   Read the addressed RAM in little-endian order. Every other request,
   including a choice, failure or exception, lacks a reply. *)
Definition permitted_reply {T} (mem : ram) (s : regstate)
    (e : outcome (fun _ => exception) T) : T -> regstate -> Prop :=
  match e in outcome _ U return U -> regstate -> Prop with
  | RegRead r _ => fun v u => v = register_lookup r s /\ u = s
  | RegWrite r _ w => fun v u => v = tt /\ u = register_set r w s
  | MemRead q => fun v u =>
      let a := bv_unsigned q.(MemReq.address) in
      let byte := fun i => bv_unsigned (mem i) in
      (q = fetch_request 0x80000000 \/ q = fetch_request 0x80001000) /\
      v = inl (Z_to_bv (8 * q.(MemReq.size))
                  (byte a + 256 * (byte (a+1) + 256 * (byte (a+2) + 256 * byte (a+3)))),
               Z_to_bv q.(MemReq.num_tag) 0) /\ u = s
  | _ => fun _ _ => False
  end.

Fixpoint permitted_events mem s (es : list k05_event) t : Prop :=
  match es with
  | [] => s = t
  | IEvent e v :: fs =>
      exists u, permitted_reply mem s e v u /\ permitted_events mem u fs t
  end.

(* Check progress and uniqueness at every reachable node, even when no
   complete trace has been supplied. Each Next consumes exactly one k05_event.
   In particular neither an invisible Choose nor an early failure can pass. *)
Fixpoint forced_path {A} mem s (m : M A) x t (es : list k05_event) : Prop :=
  match m with
  | Ret y => y = x /\ s = t /\ es = []
  | Next e k =>
      exists v u fs, permitted_reply mem s e v u /\ es = IEvent e v :: fs /\
      forall w z, permitted_reply mem s e w z ->
        w = v /\ z = u /\ forced_path mem z (k w) x t fs
  end.

(* A prefix may stop at any node. An infinite path would have a prefix
   longer than the exact k05_event count. *)
Fixpoint has_prefix {A} mem s (m : M A) (n : nat) : Prop :=
  match n with
  | O => True
  | S j =>
      match m with
      | Ret _ => False
      | Next e k => exists v u, permitted_reply mem s e v u /\ has_prefix mem u (k v) j
      end
  end.

Definition Maximal {A} mem s (m : M A) x t es : Prop :=
  forced_path mem s m x t es /\
  ~ has_prefix mem s m (S (List.length es)) /\
  (iTrace_match m (es, inl x) /\ permitted_events mem s es t) /\
  forall tr u, iTrace_match m tr -> permitted_events mem s (fst tr) u ->
               tr = (es, inl x) /\ u = t.

Lemma reply_exact {T} mem s (e : outcome (fun _ => exception) T) v u :
  answer mem s e = Some (v, u) ->
  permitted_reply mem s e v u /\
  forall w z, permitted_reply mem s e w z -> w = v /\ z = u.
Proof.
  destruct e; cbn [answer permitted_reply]; try discriminate.
  - intro H. inversion H; subst. split; [split; reflexivity | auto].
  - intro H. inversion H; subst. split; [split; reflexivity | auto].
  - destruct (is_fetch mr) eqn:E; [|discriminate].
    apply is_fetch_exact in E.
    intro H. inversion H; subst. unfold read_le32.
    match goal with
    | |- context[Z_to_bv _ (?a + 256 * (?b + 256 * (?c + 256 * ?d)))] =>
        replace (a + 256 * (b + 256 * (c + 256 * d))) with
                (a + 256 * b + 65536 * c + 16777216 * d) by ring
    end.
    split; [split; [exact E | split; reflexivity] | intros w z [_ W]; exact W].
Qed.

Lemma run_forces {A} mem s (m : M A) x t es :
  run mem s m = Some (x, t, es) ->
  forced_path mem s m x t es /\ permitted_events mem s es t.
Proof.
  revert s es. induction m as [y | T e k IH]; intros s es; cbn [run forced_path].
  - intro H. inversion H; subst. repeat split.
  - destruct (answer mem s e) as [[v u]|] eqn:E; [|discriminate].
    destruct (run mem u (k v)) as [[[a b] fs]|] eqn:K; [|discriminate].
    cbn [prepend]. intro H. inversion H; subst.
    destruct (reply_exact _ _ _ _ _ E) as [R U].
    destruct (IH v u _ K) as [F P]. split.
    + exists v, u, fs. split; [exact R |]. split; [reflexivity |].
      intros w z W. destruct (U w z W) as [-> ->]. repeat split; exact F.
    + exists u. split; assumption.
Qed.

Lemma forced_bound {A} mem s (m : M A) x t es :
  forced_path mem s m x t es -> ~ has_prefix mem s m (S (List.length es)).
Proof.
  revert s es. induction m as [y | T e k IH]; intros s es F L.
  - exact L.
  - destruct F as (v & u & fs & _ & -> & all).
    destruct L as (w & z & W & L).
    exact (IH w z fs (proj2 (proj2 (all w z W))) L).
Qed.

Lemma forced_unique {A} mem s (m : M A) tr x t es u :
  iTrace_match m tr -> forced_path mem s m x t es ->
  permitted_events mem s (fst tr) u -> tr = (es, inl x) /\ u = t.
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

Theorem run_maximal {A} mem s (m : M A) x t es :
  run mem s m = Some (x, t, es) -> Maximal mem s m x t es.
Proof.
  intro H. destruct (run_forces _ _ _ _ _ _ H) as [F P].
  split. exact F. split. exact (forced_bound _ _ _ _ _ _ F).
  split. split. exact (proj1 (run_trace _ _ _ _ _ _ H)). exact P.
  intros tr u Mtr. exact (forced_unique _ _ _ _ _ _ _ _ Mtr F).
Qed.

Print Assumptions read_le32_exact.
Print Assumptions is_fetch_exact.
Print Assumptions run_read.
Print Assumptions run_write.
Print Assumptions read_le32_bytes.
Print Assumptions run_bind.
Print Assumptions run_trace.
Print Assumptions reply_exact.
Print Assumptions run_forces.
Print Assumptions forced_bound.
Print Assumptions forced_unique.
Print Assumptions run_maximal.
