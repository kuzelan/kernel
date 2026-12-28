(* K0.12. The generated memory read under the window. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps.
From K09 Require Import Loads Access Fault.
From K12 Require Import Supply Split Guard Assembled.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* What a load of n bytes at a does before it completes or is refused. *)
Definition starts b a := (b + 4096 <=? a) && (a <? b + 8192).
Definition whole b a n := (b + 4096 <=? a) && (a + n <=? b + 8192).
Definition pieces b a n := if starts b a then Z.min n (b + 8192 - a) / part n a else 0.
Definition blamed b a := if starts b a then b + 8192 else a.
Definition readings mem a g k := map (fun i => data_event mem (a + Z.of_nat i * g) g) (seq 0 k).
Definition memory_answer mem b a n : result (mword (8 * n) * unit) (physaddr * ExceptionType) :=
  if whole b a n then Ok (read_value mem a n, tt) else Err (Physaddr (Z_to_bv 64 (blamed b a)), refusal).
Lemma plain_memory mem s b a n : Allowed b -> In n sizes -> Hart s -> Open b a n ->
  Does mem s (within_mmio_readable (Physaddr (Z_to_bv 64 a)) n) false [] [] 2.
Proof.
  intros (D & L & T) I H [O O']. assert (0 < n <= 8) as N by (cbn [sizes In] in I; lia). destruct H.
  asks mhartid. head_does to_range.
  lazymatch goal with |- context [if ?c then false else ?e] =>
    replace (if c then false else e) with false end.
  2: { symmetry. etransitivity; [|exact (Bool.andb_false_r (33554432 <=? uint (a := 64) (Z_to_bv 64 a)))].
    transitivity ((uint plat_clint_base <=? uint (a := 64) (Z_to_bv 64 a)) &&
      (uint (a := 64) (Z_to_bv 64 a) + n <=? uint plat_clint_base + uint plat_clint_size)); [reflexivity |].
    rewrite uint_word by (unfold Word; lia). change (uint plat_clint_base) with 0x2000000.
    change (uint plat_clint_size) with 0xc000. rewrite (proj2 (Z.leb_gt (a + n) _)) by lia. reflexivity. }
  asks htif_tohost_base. apply does_done. reflexivity.
Qed.
Lemma add_offset a o : add_vec_int (a := 64) (Z_to_bv 64 a) o = Z_to_bv 64 (a + o).
Proof. change (add_vec (n := 64) (Z_to_bv 64 a) (mword_of_int o) = Z_to_bv 64 (a + o)). rewrite <- add_word. f_equal.
Qed.

Lemma part_read mem s b a n : Allowed b -> In n sizes -> Open b a n -> a mod n = 0 ->
  Does mem s (read_ram Read_plain (Load Data) (Physaddr (Z_to_bv 64 a)) n false) (read_value mem a n, tt) []
    [data_event mem a n] 1.
Proof.
  intros (D & L & T) I [O O'] M. assert (Aligned a n) as R by (split; [exact I | lia]).
  assert (ram_bytes mem (data_request a n) = inl (Z_to_bv (8 * Z.to_N n) (read_le mem a (Z.to_nat n)), Z_to_bv 0 0))
    as B.
  { unfold ram_bytes, data_request. cbn [MemReq.size MemReq.address MemReq.num_tag].
    rewrite word_value by (unfold Word; cbn [sizes In] in I; lia). rewrite Z_N_nat. reflexivity. }
  pose proof (assembled mem a n I) as E.
  cbn [sizes In] in I. destruct I as [<- | [<- | [<- | [<- | []]]]].
  all: eapply does_as; [
    lazymatch goal with |- Does _ _ (read_ram ?k ?c ?p ?n ?m) _ _ _ _ =>
      let t := eval lazy head beta iota zeta delta in (read_ram k c p n m) in lazymatch t with Next (MemRead ?q) ?f =>
        change (read_ram k c p n m) with (Next (MemRead (data_request a n)) f) end end;
    eapply does_load; [exact R | rewrite B] |..].
  all: try reflexivity; lazymatch goal with |- context [__id ?x] => change (__id x) with x end; rewrite E;
         apply does_done; reflexivity.
Qed.

Ltac to_loop t := eval lazy head beta iota zeta delta -[check_pma_with_pmp_priority split_misaligned can_load
  pmpCheck add_vec_int bits_of_physaddr update_subrange_vec_dec within_mmio_readable read_ram read_le Z_to_bv
  read_value autocast Defs.untilMT Defs.untilMT' zeros' Z.eqb Z.sub Z.add Z.mul Z.opp] in t.
Local Ltac here a i g := change (add_vec_int (bits_of_physaddr (Physaddr (Z_to_bv 64 a))) (i * g)) with
    (add_vec_int (a := 64) (Z_to_bv 64 a) (i * g)); rewrite (add_offset a (i * g)).
Lemma parts_read mem s b a n N g : Allowed b -> Word a -> In (N, g) splittings -> n = N * g ->
  Guarded 0x1d (slot0 b) s -> Hart s ->
  split_misaligned (Physaddr (Z_to_bv 64 a)) n (Phys_Mem_Access_Info_granule_size_exp (can_load a n))
    (Phys_Mem_Access_Info_splittable (can_load a n)) = Ret (N, g) -> a mod g = 0 ->
      Does mem s
        (check_pma_with_pmp_priority (Load Data) PBMT_PMA User
           (Physaddr (Z_to_bv 64 a)) n false)
        (Ok (can_load a n)) [] [] 1 ->
  forall k, Z.of_nat k <= N -> (forall i, (i < k)%nat -> Open b (a + Z.of_nat i * g) g) ->
  (Z.of_nat k = N \/ Z.of_nat k < N /\ Word (a + Z.of_nat k * g) /\ Closed b (a + Z.of_nat k * g) g) ->
  Does mem s (checked_mem_read (Load Data) PBMT_PMA User (Physaddr (Z_to_bv 64 a)) n false false false false)
    (if Z.of_nat k =? N then Ok (read_value mem a n, tt) else Err (Physaddr (Z_to_bv 64 (a + Z.of_nat k * g)), refusal))
    [] (readings mem a g k) (1 + (6 * k + if Z.of_nat k =? N then 0 else 78)).
Proof.
  intros A V I E G H Sp D M k K Op Last.
  assert (In g sizes) as Ig by (cbn [splittings In] in I; repeat destruct I as [[= <- <-] | I]; [in_list ..
  | contradiction]).
  assert (0 < g) as G0 by (cbn [sizes In] in Ig; lia).
  assert (1 <= N) as N1 by (clear - I; cbn [splittings In] in I; repeat destruct I as [[= <- <-] | I]; [lia ..
  | contradiction]).
  eapply does_as; [head_does to_loop; runs_part M; head_does to_loop; rewrite Sp; head_does to_loop|..].
  lazymatch goal with |- context [@Defs.untilMT ?E ?V ?vars ?measure ?cond ?body] =>
     set (round := body); set (done := cond);
     change (@Defs.untilMT E V vars measure done round) with (@Defs.untilMT' E V N vars done round (Zwf_guarded N)) end.
  set (held := fun i => Z_to_bv (Z.to_N (8 * N * g)) (read_le mem a (Z.to_nat (i * g))) : mword (8 * N * g)).
  replace (zeros' (8 * N * g)) with (held 0) by (clear - I; unfold held; cbn [splittings In] in I;
    repeat destruct I as [[= <- <-] | I]; [apply bv_eq; reflexivity .. | contradiction]).
  lazymatch goal with |- Does _ _ ?t _ _ _ _ => lazymatch t with context [Defs.untilMT' ?l ?v ?c ?r ?w] =>
    lazymatch eval pattern (Defs.untilMT' l v c r w) in t with ?C _ => set (rest := C);
      change t with (rest (Defs.untilMT' l v c r w)) end end end.
  assert (forall lim w i x bs c, lim >= 0 -> 0 <= i < N -> Open b (a + i * g) g ->
    (forall v, Does mem s (rest (if i =? N - 1 then Defs.returnm (held (i + 1), true, i)
      else Defs.untilMT' (lim - 1) (held (i + 1), false, i + 1) done round v)) x [] bs c) ->
    Does mem s (rest (Defs.untilMT' lim (held i, false, i) done round w)) x [] (data_event mem (a + i * g) g :: bs)
      (6 + c)) as Good.
  { intros lim [w] i x bs c L R O T. cbn [Defs.untilMT']. destruct (Z_ge_dec lim 0); [|contradiction].
    assert (Word (a + i * g)) as W by (destruct O, A as (? & ? & ?); unfold Word; lia).
    pose proof (performs_does _ _ _ _ _ _ _ (guard_opens mem s b (a + i * g) g A W Ig G O)) as K1.
    pose proof (plain_memory mem s b (a + i * g) g A Ig H O) as K2.
    pose proof (part_read mem s b (a + i * g) g A Ig O ltac:(rewrite Z.mod_add by lia; exact D)) as K3.
    pose proof (joined mem a N g i I R) as K4. fold (held i) in K4. fold (held (i + 1)) in K4.
    eapply does_as; [
      unfold rest at 1; unfold round at 1; head_does to_loop; here a i g; runs_part K1; head_does to_loop; runs_part K2;
      head_does to_loop; runs_part K3; head_does to_loop; rewrite K4; revert T; destruct (i =? N - 1); intro T
      |..].
    - exact (T (Zwf_guarded _)).
    - apply T.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity. }
  assert (forall lim w i, lim >= 0 -> 0 <= i < N -> Word (a + i * g) -> Closed b (a + i * g) g ->
    Does mem s (rest (Defs.untilMT' lim (held i, false, i) done round w)) (Err (Physaddr (Z_to_bv 64 (a + i * g)),
      refusal)) [] [] 78) as Bad.
  { intros lim [w] i L R W O. cbn [Defs.untilMT']. destruct (Z_ge_dec lim 0); [|contradiction].
    pose proof (performs_does _ _ _ _ _ _ _ (guard_closes mem s b (a + i * g) g A W Ig G O)) as K1.
    eapply does_as; [unfold rest at 1; unfold round at 1; head_does to_loop; here a i g; runs_part K1;
      head_does to_loop; apply does_done; reflexivity
      |reflexivity ..]. }
  assert (forall j m x c, Z.of_nat (m + j) <= N -> (forall i, (m <= i < m + j)%nat -> Open b (a + Z.of_nat i * g) g) ->
    Z.of_nat (m + j) < N /\ (forall w, Does mem s (rest (Defs.untilMT' (N - Z.of_nat (m + j))
      (held (Z.of_nat (m + j)), false, Z.of_nat (m + j)) done round w)) x [] [] c)
    \/ Z.of_nat (m + j) = N /\ (0 < j)%nat /\ x = Ok (autocast (held N), tt) /\ c = 0%nat ->
    forall w, Does mem s (rest (Defs.untilMT' (N - Z.of_nat m) (held (Z.of_nat m), false, Z.of_nat m) done round w))
      x []
      (map (fun i => data_event mem (a + Z.of_nat i * g) g) (seq m j)) (6 * j + c)) as Runs.
  { induction j as [|j IH]; intros m x c L O F w.
    - rewrite Nat.add_0_r in F. destruct F as [[_ F] | (_ & Z & _)]; [apply F | lia].
    - replace (6 * S j + c)%nat with (6 + (6 * j + c))%nat by lia. cbn [seq map]. apply Good; [lia | lia | apply O;
        lia |]. intro v.
      destruct (Z.eqb_spec (Z.of_nat m) (N - 1)) as [Q | Q].
      + destruct F as [[F _] | (F & _ & -> & ->)]; [lia |]. assert (j = 0%nat) as -> by lia.
        replace (Z.of_nat m + 1) with N by lia. unfold rest. head_does to_loop. apply does_done. reflexivity.
      + revert v. replace (Z.of_nat m + 1) with (Z.of_nat (S m)) by lia.
        replace (N - Z.of_nat m - 1) with (N - Z.of_nat (S m)) by lia.
        apply IH; [lia | intros i B; apply O; lia |]. rewrite <- Nat.add_succ_comm in F.
        destruct F as [F | (F1 & F2 & F3)]; [left; exact F | right; split; [exact F1 | split; [lia | exact F3]]]. }
  - replace (Defs.untilMT' N (held 0, false, 0) done round (Zwf_guarded N)) with
      (Defs.untilMT' (N - Z.of_nat 0) (held (Z.of_nat 0), false, Z.of_nat 0)
        done round (Zwf_guarded (N - Z.of_nat 0))) by
      (change (Z.of_nat 0) with 0; rewrite Z.sub_0_r; reflexivity).
    apply (Runs k 0%nat (if Z.of_nat k =? N then Ok (autocast (held N), tt)
      else Err (Physaddr (Z_to_bv 64 (a + Z.of_nat k * g)), refusal))
      (if Z.of_nat k =? N then 0%nat else 78%nat)); [exact K | intros i B; apply Op; lia |].
    cbn [Nat.add]. destruct (Z.eqb_spec (Z.of_nat k) N) as [Q | Q]; [right | left].
    + split; [exact Q | split; [lia | split; reflexivity]].
    + destruct Last as [F | (F & W & C)]; [lia |]. split; [exact F |]. intro w. apply Bad;
        [lia | lia | exact W | exact C].
  - destruct (Z.of_nat k =? N); [|reflexivity]. do 2 f_equal. subst n. clear - I. unfold read_value.
    cbn [splittings In] in I; repeat destruct I as [[= <- <-] | I]; [.. | contradiction]; reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.
Lemma below_edge a g hi : 0 < g -> a mod g = 0 -> hi mod g = 0 -> a < hi -> a + g <= hi.
Proof.
  intros G D E L. rewrite (Z.div_mod a g), (Z.div_mod hi g), D, E in L |- * by lia.
  assert (a / g < hi / g) by nia. nia.
Qed.
Lemma edge_cases a g hi N : 0 < g -> 0 < N -> a mod g = 0 -> hi mod g = 0 -> a < hi ->
  a + N * g <= hi \/ exists k, 0 < k < N /\ a + k * g = hi.
Proof.
  intros G N8 D E L. destruct (Z.le_gt_cases (a + N * g) hi); [left; assumption | right].
  exists ((hi - a) / g). assert (hi - a = (hi - a) / g * g) as Q.
  { rewrite Z.mul_comm. apply Z_div_exact_full_2; [lia |]. rewrite Zminus_mod, D, E. apply Z.mod_0_l. lia. }
  revert Q. generalize ((hi - a) / g). intros q Q. split; [nia | lia].
Qed.
Lemma reads_memory mem s b a n : Allowed b -> Word a -> In n sizes -> Guarded 0x1d (slot0 b) s -> Hart s ->
  Does mem s (checked_mem_read (Load Data) PBMT_PMA User (Physaddr (Z_to_bv 64 a)) n false false false false)
    (memory_answer mem b a n) [] (readings mem a (part n a) (Z.to_nat (pieces b a n)))
    (1 + (6 * Z.to_nat (pieces b a n) + if whole b a n then 0 else 78)).
Proof.
  intros A V I G H. pose proof (part_cases n a I) as [D C]. pose proof A as (AD & AL & AT).
  assert (In (n / part n a, part n a) splittings /\ n = n / part n a * part n a) as [J E].
  { destruct C as [-> | [C _]]; [cbn [sizes In] in I; destruct I as [<- | [<- | [<- | [<- | []]]]] |
      cbn [In] in C; repeat destruct C as [[= <- <-] | C]; [.. | contradiction]];
      cbn [splittings In]; (split; [in_list | reflexivity]). }
  pose proof (mapped mem s b a n A V I G (hart_map _ H)) as M. pose proof (splits a n V I) as Sp.
  assert (0 < part n a /\ 0 < n / part n a /\ (b + 4096) mod part n a = 0 /\
    (b + 8192) mod part n a = 0) as (P0 & N0 & B1 & B2).
  { clear - J AD. cbn [splittings In] in J. repeat destruct J as [[= <- <-] | J]; [.. | contradiction]; repeat split;
      Z.to_euclidean_division_equations; lia. }
  revert D E J Sp P0 N0 B1 B2. clear C. unfold pieces. generalize (part n a) as g, (n / part n a) as N. intros.
  assert (N * g <= 8) as Small by (cbn [sizes In] in I; lia).
  destruct (starts b a) eqn:S.
  - assert (b + 4096 <= a < b + 8192) as [L T] by (unfold starts in S; lia).
    destruct M as [M | [O _]]; [|unfold Closed in O; cbn [sizes In] in I; lia].
    unfold memory_answer, blamed, whole. rewrite S.
    destruct (edge_cases a g (b + 8192) N P0 N0 D B2 T) as [F | (k & K & F)].
    + replace (Z.min n (b + 8192 - a) / g) with N by (rewrite Z.min_l, E by lia; symmetry; apply Z.div_mul; lia).
      replace ((b + 4096 <=? a) && (a + n <=? b + 8192)) with true by lia.
      pose proof (parts_read mem s b a n N g A V J E G H Sp D M (Z.to_nat N)) as R.
      rewrite Z2Nat.id, Z.eqb_refl in R by lia.
      apply R; [lia | intros i B; unfold Open; nia | left; reflexivity].
    + replace (Z.min n (b + 8192 - a) / g) with k by (rewrite Z.min_r by nia; rewrite <- F;
        replace (a + k * g - a) with (k * g) by lia; symmetry; apply Z.div_mul; lia).
      replace ((b + 4096 <=? a) && (a + n <=? b + 8192)) with false by nia. rewrite <- F.
      pose proof (parts_read mem s b a n N g A V J E G H Sp D M (Z.to_nat k)) as R. rewrite Z2Nat.id in R by lia.
      replace (k =? N) with false in R by lia.
      apply R; [lia | intros i B; unfold Open; nia | right; unfold Closed, Word; split; [lia | split; lia]].
  - assert (Closed b a g) as O.
    { unfold Closed. unfold starts in S. destruct (Z.le_gt_cases (b + 4096) a) as [L | L]; [right; lia | left].
      apply below_edge; assumption. }
    unfold memory_answer, blamed, whole. rewrite S. replace ((b + 4096 <=? a) && (a + n <=? b + 8192)) with false
      by (unfold starts in S; nia).
    change (Z.to_nat 0) with 0%nat. destruct M as [M | [_ M]].
    + pose proof (parts_read mem s b a n N g A V J E G H Sp D M 0%nat) as R. change (Z.of_nat 0) with 0 in R.
      rewrite Z.mul_0_l, Z.add_0_r in R. replace (0 =? N) with false in R by lia.
      apply R; [lia | intros i B; lia | right; split; [lia | split; [exact V | exact O]]].
    + eapply does_as; [head_does to_loop; runs_part M; head_does to_loop; apply does_done;
        reflexivity | reflexivity ..].
Qed.

Print Assumptions plain_memory.
Print Assumptions add_offset.
Print Assumptions part_read.
Print Assumptions parts_read.
Print Assumptions below_edge.
Print Assumptions edge_cases.
Print Assumptions reads_memory.
