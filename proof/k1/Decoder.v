(* K1.7. What the values in the two registers of one entry mean. This file imports no encoder. *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d.
From K11 Require Import Shared.
From K1 Require Import Address Region Napot Representable Rights Blocks.
Import ListNotations.
Local Open Scope N_scope.

(* The table of the ISA for the mode NAPOT: with n ones at its low end and a zero above them, a value stands for 2^(n+3)
   bytes. The bits above this zero are the number of the block of this size. Without a zero there is no region. *)
Fixpoint ones_below (p : positive) : N :=
  match p with xI rest => N.succ (ones_below rest) | xH => 1 | xO _ => 0 end.
Definition low_ones (w : N) : N := match w with 0 => 0 | N.pos p => ones_below p end.
Definition decode_region (v : mword 64) : option Extent :=
  let w := Z.to_N (bv_unsigned v) in
  let n := low_ones w in
  let e := extent (w / 2 ^ (n + 1) * 2 ^ (n + 3)) (2 ^ (n + 3)) in
  if is_region e then Some e else None.

(* An entry is off, or it opens a region for some kinds of access. *)
Inductive Setting := Inactive | Opens (e : Extent) (read write execute : bool).
(* None is a refusal: a lock, bit 5 or 6, TOR or NA4. With NAPOT also rights that K1.5 refuses, or a value without a
   region. *)
Definition decode_entry (c : mword 8) (v : mword 64) : option Setting :=
  let has i := Z.testbit (bv_unsigned c) i in
  if has 7%Z || has 6%Z || has 5%Z then None else
  match has 4%Z, has 3%Z with
  | false, false => Some Inactive
  | true, true =>
      if has 0%Z && negb (has 1%Z && has 2%Z) then
        option_map (fun e => Opens e (has 0%Z) (has 1%Z) (has 2%Z)) (decode_region v)
      else None
  | _, _ => None
  end.

(* The cases of the specification. A region: 8 bytes, 4 KiB, 4 KiB at the end, everything, and 16 bytes. Off: with
   zeros, with an address, and with an address and rights. Refused: TOR, NA4, RWX, write without read, execute only, a
   lock, a lock on an entry that is off, bit 5 on one that is off, and bit 6. Then 2^57 bytes, a bit that no write
   keeps, and all ones. Two controls of K1.7 have to fail here. *)
Theorem decoder_answers :
  map (fun '(c, v) => decode_entry (Z_to_bv 8 c) (Z_to_bv 64 v))
    [(0x19, 0x20000000); (0x1b, 0x200001ff); (0x1d, 2 ^ 54 - 513); (0x1b, 2 ^ 53 - 1); (0x1b, 0x20000001);
     (0x00, 0); (0x00, 0x200001ff); (0x03, 0x200001ff);
     (0x0b, 0x200001ff); (0x13, 0x200001ff); (0x1f, 0x200001ff); (0x1a, 0x200001ff); (0x1c, 0x200001ff);
     (0x9b, 0x200001ff); (0x80, 0); (0x20, 0); (0x5b, 0x200001ff);
     (0x1b, 2 ^ 54 - 1); (0x1b, 2 ^ 54 + 0x200001ff); (0x1b, 2 ^ 64 - 1)]%Z =
  [Some (Opens (extent 0x80000000 8) true false false); Some (Opens (extent 0x80000000 4096) true true false);
   Some (Opens (extent (2 ^ 56 - 4096) 4096) true false true); Some (Opens (extent 0 (2 ^ 56)) true true false);
   Some (Opens (extent 0x80000000 16) true true false); Some Inactive; Some Inactive; Some Inactive;
   None; None; None; None; None; None; None; None; None; None; None; None].
Proof. vm_compute. reflexivity. Qed.

Lemma ones_block q k : low_ones (block_value q k) = k.
Proof.
  unfold block_value. induction k as [| k IH] using N.peano_ind.
  - replace (q * 2 ^ (0 + 1) + 2 ^ 0 - 1) with (2 * q) by (cbn; lia). destruct q; reflexivity.
  - assert (P : 0 < 2 ^ k) by (apply N.neq_0_lt_0, N.pow_nonzero; discriminate).
    replace (q * 2 ^ (N.succ k + 1) + 2 ^ N.succ k - 1) with (2 * (q * 2 ^ (k + 1) + 2 ^ k - 1) + 1)
      by (rewrite !N.pow_add_r, N.pow_succ_r'; lia).
    destruct (q * 2 ^ (k + 1) + 2 ^ k - 1) as [| p]; rewrite <- IH; reflexivity.
Qed.
Theorem decode_region_exact v e : decode_region v = Some e <-> is_region e = true /\ Describes v e.
Proof.
  assert (G : forall q k, Z.to_N (bv_unsigned v) = block_value q k ->
    decode_region v = if is_region (napot_block q k) then Some (napot_block q k) else None).
  { intros q k W. unfold decode_region. cbv zeta. rewrite W, ones_block. unfold napot_block.
    replace (block_value q k / 2 ^ (k + 1)) with q; [reflexivity |].
    assert (P : 0 < 2 ^ k) by (apply N.neq_0_lt_0, N.pow_nonzero; discriminate).
    apply (N.div_unique _ _ _ (2 ^ k - 1)); [| unfold block_value]; rewrite N.pow_add_r; lia. }
  split.
  - destruct (block_exists (Z.to_N (bv_unsigned v))) as (q & k & W). rewrite (G q k W).
    destruct (is_region (napot_block q k)) eqn:R; [intros [= <-] | discriminate].
    split; [exact R | apply described_block; eauto].
  - intros [R D]. apply described_block in D as (q & k & W & ->); [| exact R]. rewrite (G q k W), R. reflexivity.
Qed.

(* What a setting means. The mode, the lock, the match and the rights are the model's own functions. *)
Definition mode_of (c : mword 8) : PmpAddrMatchType := pmpAddrMatchType_encdec_backwards (_get_Pmpcfg_ent_A c).
Definition Means (c : mword 8) (v : mword 64) (s : Setting) : Prop :=
  match s with
  | Inactive => pmpLocked c = false /\ Z.land (bv_unsigned c) 0x60 = 0%Z /\ mode_of c = OFF
  | Opens e read write execute =>
      legal_config c = true /\ napot_mode c /\ is_region e = true /\ Describes v e /\
      forall op, pmpCheckRWX c (access_of op) =
        Interface.Ret (match op with ReadOp => read | WriteOp => write | ExecuteOp => execute end)
  end.
Lemma config_bits c :
  let has i := Z.testbit (bv_unsigned c) i in
  pmpLocked c = has 7%Z /\ (Z.land (bv_unsigned c) 0x60 =? 0)%Z = negb (has 6%Z || has 5%Z) /\
  mode_of c = (if has 4%Z then if has 3%Z then NAPOT else NA4 else if has 3%Z then TOR else OFF) /\
  forall op, pmpCheckRWX c (access_of op) =
    Interface.Ret (has (match op with ReadOp => 0 | WriteOp => 1 | ExecuteOp => 2 end)%Z).
Proof.
  cbv zeta. pose proof (every_config (fun c => let has i := Z.testbit (bv_unsigned c) i in
    Bool.eqb (pmpLocked c) (has 7%Z) && Bool.eqb (Z.land (bv_unsigned c) 0x60 =? 0)%Z (negb (has 6%Z || has 5%Z)) &&
    match mode_of c, has 4%Z, has 3%Z with
    | OFF, false, false | TOR, false, true | NA4, true, false | NAPOT, true, true => true | _, _, _ => false end &&
    Bool.eqb (eq_vec (_get_Pmpcfg_ent_R c) (Z_to_bv 1 1)) (has 0%Z) &&
    Bool.eqb (eq_vec (_get_Pmpcfg_ent_W c) (Z_to_bv 1 1)) (has 1%Z) &&
    Bool.eqb (eq_vec (_get_Pmpcfg_ent_X c) (Z_to_bv 1 1)) (has 2%Z)) eq_refl c) as G.
  cbv beta zeta in G. rewrite !andb_true_iff, !eqb_true_iff in G. destruct G as [[[[[L Z] M] R] W] X].
  repeat split; [exact L | exact Z | |].
  - destruct (mode_of c), (Z.testbit (bv_unsigned c) 4), (Z.testbit (bv_unsigned c) 3); reflexivity || discriminate M.
  - intros []; [rewrite <- R | rewrite <- W | rewrite <- X]; reflexivity.
Qed.
Theorem decode_exact c v s : decode_entry c v = Some s <-> Means c v s.
Proof.
  destruct (config_bits c) as (L & Z & M & A). unfold decode_entry, Means, legal_config, napot_mode.
  fold (mode_of c). cbv zeta. destruct s as [| e r w x]; rewrite ?L, M.
  - rewrite <- Z.eqb_eq, Z.
    destruct (Z.testbit _ 7), (Z.testbit _ 6), (Z.testbit _ 5), (Z.testbit _ 4), (Z.testbit _ 3);
      cbn [orb negb]; try (split; [discriminate | intros (? & ? & ?); discriminate]); [| split; auto].
    destruct (_ && _), (decode_region v); (split; [discriminate | intros (? & ? & ?); discriminate]).
  - assert (I : (forall op, pmpCheckRWX c (access_of op) =
        Interface.Ret (match op with ReadOp => r | WriteOp => w | ExecuteOp => x end)) <->
      Z.testbit (bv_unsigned c) 0 = r /\ Z.testbit (bv_unsigned c) 1 = w /\ Z.testbit (bv_unsigned c) 2 = x).
    { split.
      - intros H. pose proof (H ReadOp) as R. pose proof (H WriteOp) as W. pose proof (H ExecuteOp) as X.
        rewrite A in R, W, X. injection R. injection W. injection X. auto.
      - intros (R & W & X) []; rewrite A; congruence. }
    rewrite I, (and_assoc (is_region e = true)), <- decode_region_exact.
    destruct (Z.testbit _ 7), (Z.testbit _ 6), (Z.testbit _ 5), (Z.testbit _ 4), (Z.testbit _ 3); cbn [orb negb andb];
      try (split; [discriminate | intros (? & ? & ?); discriminate]).
    destruct (Z.testbit _ 0), (Z.testbit _ 1), (Z.testbit _ 2), (decode_region v) as [e' |]; cbn; split;
      try discriminate; try (intros (? & ? & ? & ? & ? & ?); congruence); intros [= -> <- <- <-]; auto 7.
Qed.

Print Assumptions decoder_answers.
Print Assumptions ones_block.
Print Assumptions decode_region_exact.
Print Assumptions config_bits.
Print Assumptions decode_exact.
