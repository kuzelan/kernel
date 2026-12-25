(* K0.3 external responses for the generated Sail instruction monad. *)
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
      Z.eqb (bv_unsigned q.(MemReq.address)) 0x80000000 &&
      N.eqb q.(MemReq.size) 4 && N.eqb q.(MemReq.num_tag) 0
  | _ => false
  end.

Definition fetch_request :=
  MemReq.make (AK_Read (Read_plain, InstructionFetch tt))
    (Z_to_bv 64 0x80000000) tt 4 0.

Lemma is_fetch_exact q : is_fetch q = true <-> q = fetch_request.
Proof.
  split; [|intros ->; reflexivity].
  destruct q as [[[wk payload] | [rk payload]] addr [] size tags];
    cbn [is_fetch MemReq.access_kind MemReq.address MemReq.size MemReq.num_tag];
    [discriminate|].
  destruct rk; try discriminate.
  destruct payload as [| | | | | |[]|]; try discriminate.
  rewrite !Bool.andb_true_iff, Z.eqb_eq, !N.eqb_eq.
  intros [[Ha ->] ->]. unfold fetch_request. f_equal.
  apply bv_eq. exact Ha.
Qed.

Definition event := iEvent (fun _ => exception).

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

Definition execution (A : Type) := option (A * regstate * list event).
Definition prepend {A} (ev : event) (res : execution A) : execution A :=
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

Lemma run_fetch mem s :
  let q := Build_Mem_request 4 0 64 unit access_kind_typ
    (AK_Read (Read_plain, InstructionFetch tt)) (Z_to_bv 64 0x80000000) tt 4 0 in
  let w := Z_to_bv 32 (read_le32 mem 0x80000000) in
  let tags := Z_to_bv 0 0 in
  run mem s (Defs.sail_mem_read q) =
  Some (Ok (Defs.bytes_of_bv (n := 4) w, Defs.bools_of_bv (n := 0) tags), s,
        [IEvent (MemRead fetch_request) (inl (w, tags))]).
Proof. reflexivity. Qed.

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

Print Assumptions read_le32_exact.
Print Assumptions is_fetch_exact.
Print Assumptions answer.
Print Assumptions run.
Print Assumptions run_read.
Print Assumptions run_write.
Print Assumptions read_le32_bytes.
Print Assumptions run_fetch.
Print Assumptions run_bind.
Print Assumptions run_trace.
