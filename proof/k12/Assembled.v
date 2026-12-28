(* K0.12. The value of n bytes, as the model joins it from smaller parts. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K12 Require Import Supply Split.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Lemma read_le_range mem a n : 0 <= read_le mem a n < 2^(8 * Z.of_nat n).
Proof.
  revert a. induction n as [|n IH]; intro a; [cbn; lia |]. cbn [read_le]. specialize (IH (a + 1)).
  pose proof (bv_unsigned_in_range 8 (mem a)) as B. change (bv_modulus 8) with 256 in B.
  replace (8 * Z.of_nat (S n)) with (8 + 8 * Z.of_nat n) by lia. rewrite Z.pow_add_r by lia. change (2^8) with 256. lia.
Qed.
Lemma read_le_join mem n m : forall a, read_le mem a (n + m) = read_le mem a n + 2^(8 * Z.of_nat n)
  * read_le mem (a + Z.of_nat n) m.
Proof.
  induction n as [|n IH]; intro a; [cbn [read_le Nat.add]; rewrite Z.add_0_r; change (2^(8 * Z.of_nat 0)) with 1;
    lia |].
  cbn [read_le Nat.add]. rewrite IH. replace (a + 1 + Z.of_nat n) with (a + Z.of_nat (S n)) by lia.
  replace (8 * Z.of_nat (S n)) with (8 + 8 * Z.of_nat n) by lia. rewrite Z.pow_add_r by lia. change (2^8) with 256. lia.
Qed.
Lemma placed {m n : N} (w : bv m) (v : bv n) (i : N) : (i + n <= m)%N -> bv_unsigned w < 2^Z.of_N i ->
  bv_unsigned (MachineWord.MachineWord.update_slice w i v) = bv_unsigned w + 2^Z.of_N i * bv_unsigned v.
Proof.
  intros L S. unfold MachineWord.MachineWord.update_slice, MachineWord.MachineWord.slice.
  pose proof (bv_unsigned_in_range _ w) as [W _]. pose proof (bv_unsigned_in_range _ v) as [V V'].
  rewrite !concat_sum by lia. rewrite !bv_extract_unsigned. change (Z.of_N 0) with 0. rewrite Z.shiftr_0_r.
  rewrite (Z.shiftr_div_pow2 _ (Z.of_N (i + n))), Z.div_small by first [lia | split; [exact W |];
    eapply Z.lt_le_trans; [exact S | apply Z.pow_le_mono_r; lia]].
  rewrite bv_wrap_0. rewrite (bv_wrap_small i) by (unfold bv_modulus; lia). lia.
Qed.
Lemma byte_of mem a n i : (i < n)%nat ->
  bv_extract (8 * N.of_nat i) 8 (Z_to_bv (8 * N.of_nat n) (read_le mem a n)) = mem (a + Z.of_nat i).
Proof.
  intro L. apply bv_eq. rewrite bv_extract_unsigned, Z_to_bv_small by
    (pose proof (read_le_range mem a n) as R; unfold bv_modulus; replace (Z.of_N (8 * N.of_nat n))
      with (8 * Z.of_nat n) by lia; exact R).
  replace n with (i + S (n - i - 1))%nat by lia. rewrite read_le_join. cbn [read_le].
  rewrite Z.shiftr_div_pow2 by lia. replace (Z.of_N (8 * N.of_nat i)) with (8 * Z.of_nat i) by lia.
  rewrite (Z.mul_comm (2^_)), Z.div_add, Z.div_small, Z.add_0_l by (first [apply read_le_range | apply Z.pow_nonzero;
    lia]).
  unfold bv_wrap. change (bv_modulus 8) with 256. rewrite (Z.mul_comm 256), Z.mod_add by lia. apply Z.mod_small.
  exact (bv_unsigned_in_range 8 _).
Qed.
Definition splittings := [(1, 1); (1, 2); (2, 1); (1, 4); (2, 2); (4, 1); (1, 8); (2, 4); (4, 2); (8, 1)].
Definition read_value mem a n := Z_to_bv (Z.to_N (8 * n)) (read_le mem a (Z.to_nat n)).
(* Part i lands above the parts below it. *)
Lemma joined mem a N g i : In (N, g) splittings -> 0 <= i < N ->
  update_subrange_vec_dec (n := 8 * N * g) (Z_to_bv (Z.to_N (8 * N * g)) (read_le mem a (Z.to_nat (i * g))))
    (8 * (i + 1) * g - 1) (8 * i * g) (autocast (T := mword) (m := 8 * g) (read_value mem (a + i * g) g)) =
  Z_to_bv (Z.to_N (8 * N * g)) (read_le mem a (Z.to_nat ((i + 1) * g))).
Proof.
  intros C I. assert (exists k, (k < 8)%nat /\ i = Z.of_nat k) as (k & K & ->) by
    (exists (Z.to_nat i); cbn [splittings In] in C; repeat destruct C as [[= <- <-] | C]; [.. | contradiction]; lia).
  apply bv_eq. transitivity (read_le mem a (Z.to_nat (Z.of_nat k * g)) + 2^(8 * Z.of_nat k * g)
    * read_le mem (a + Z.of_nat k * g) (Z.to_nat g)).
  2: { rewrite Z_to_bv_small.
    - assert (0 <= g) as G by (cbn [splittings In] in C; repeat destruct C as [[= <- <-] | C]; [.. | contradiction];
        lia).
      replace (Z.to_nat ((Z.of_nat k + 1) * g)) with (Z.to_nat (Z.of_nat k * g) + Z.to_nat g)%nat by lia.
      rewrite read_le_join, Z2Nat.id by lia. f_equal; f_equal; f_equal; lia.
    - pose proof (read_le_range mem a (Z.to_nat ((Z.of_nat k + 1) * g))) as R. split; [apply R |].
      eapply Z.lt_le_trans; [apply R |]. unfold bv_modulus. apply Z.pow_le_mono_r; [lia |].
      cbn [splittings In] in C; repeat destruct C as [[= <- <-] | C]; [.. | contradiction]; lia. }
  pose proof (read_le_range mem a (Z.to_nat (Z.of_nat k * g))) as R1.
  pose proof (read_le_range mem (a + Z.of_nat k * g) (Z.to_nat g)) as R2.
  cbn [splittings In] in C; repeat destruct C as [[= <- <-] | C]; [.. | contradiction];
    (destruct k as [|[|[|[|[|[|[|[|k]]]]]]]]; try (exfalso; lia)).
  all: lazymatch goal with |- bv_unsigned (@update_subrange_vec_dec ?m ?x ?h ?l (autocast ?v)) = ?r =>
    let i := eval vm_compute in (Z.to_N l) in let m := eval vm_compute in (Z.to_N m) in let n :=
      eval vm_compute in (Z.to_N (h - (l - 1))) in
    change (bv_unsigned (@MachineWord.MachineWord.update_slice m n x i v) = r); rewrite (@placed m n x v i) end.
  all: lazymatch goal with
    | |- (_ <= _)%N => vm_compute; discriminate
    | |- _ < _ => idtac
    | |- _ => idtac end.
  all: rewrite ?Z_to_bv_small by
    (split; [apply R1 || apply R2 | eapply Z.lt_le_trans; [apply R1 || apply R2 | clear; vm_compute; discriminate]]).
  all: unfold read_value; rewrite ?Z_to_bv_small by
    (split; [apply R1 || apply R2 | eapply Z.lt_le_trans; [apply R1 || apply R2 | clear; vm_compute; discriminate]]).
  all: first [exact (proj2 R1) | reflexivity].
Qed.
(* The bus carries the bytes in the order that the model reads them. *)
Lemma one_byte mem a n i : (i < n)%nat ->
  bv_extract (8 * N.of_nat i) 8 (Z_to_bv (8 * N.of_nat n) (read_le mem a n)) = read_value mem (a + Z.of_nat i * 1) 1.
Proof.
  intro L. rewrite byte_of, Z.mul_1_r by exact L. apply bv_eq. unfold read_value.
  change (Z.to_nat 1) with 1%nat. cbn [read_le]. rewrite Z.mul_0_r, Z.add_0_r, Z_to_bv_bv_unsigned. reflexivity.
Qed.
Local Ltac add_byte mem a n i :=
  match goal with |- context [@update_subrange_vec_dec ?m ?x ?h ?l (bv_extract ?j 8 ?y)] =>
    lazymatch x with context [@update_subrange_vec_dec] => fail | _ => idtac end;
    replace (@update_subrange_vec_dec m x h l (bv_extract j 8 y)) with (Z_to_bv (Z.to_N m) (read_le mem a (S i))) by
      (symmetry; transitivity (@update_subrange_vec_dec m x h l (read_value mem (a + Z.of_nat i * 1) 1));
        [f_equal; exact (one_byte mem a (Z.to_nat n) i ltac:(cbn; lia)) |
         exact (joined mem a n 1 (Z.of_nat i) ltac:(in_list) ltac:(lia))]) end.
Lemma assembled mem a n : In n sizes ->
  from_bytes_le n (Defs.bytes_of_bv (n := n) (Z_to_bv (8 * Z.to_N n) (read_le mem a (Z.to_nat n))))
    = read_value mem a n.
Proof.
  intro I. cbn [sizes In] in I. destruct I as [<- | [<- | [<- | [<- | []]]]];
    lazy -[update_subrange_vec_dec bv_extract Z_to_bv read_le].
  - add_byte mem a 1 0%nat. reflexivity.
  - add_byte mem a 2 0%nat. add_byte mem a 2 1%nat. reflexivity.
  - add_byte mem a 4 0%nat. add_byte mem a 4 1%nat. add_byte mem a 4 2%nat. add_byte mem a 4 3%nat. reflexivity.
  - add_byte mem a 8 0%nat. add_byte mem a 8 1%nat. add_byte mem a 8 2%nat. add_byte mem a 8 3%nat.
    add_byte mem a 8 4%nat. add_byte mem a 8 5%nat. add_byte mem a 8 6%nat. add_byte mem a 8 7%nat. reflexivity.
Qed.

Print Assumptions read_le_range.
Print Assumptions read_le_join.
Print Assumptions placed.
Print Assumptions byte_of.
Print Assumptions joined.
Print Assumptions one_byte.
Print Assumptions assembled.
