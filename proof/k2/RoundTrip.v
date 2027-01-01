(* K2.2. The accepted strings and the candidates that give them. *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base bitvector.definitions.
From K11 Require Import Shared Sample Facts.
From K2 Require Import Outline Writer Parser.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope list_scope.

(* The fold in manifest_word, here over any number of bytes. *)
Definition block_number (l : ByteString) : N :=
  fold_right (fun b n => Z.to_N (bv_unsigned b) + 256 * n) 0 l.

Lemma number_of_low k n : n < 256 ^ N.of_nat k -> block_number (low_bytes k n) = n.
Proof.
  revert n. induction k as [|k IH]; intros n H.
  - change (n < 1) in H. change (0 = n). lia.
  - rewrite Nat2N.inj_succ, N.pow_succ_r' in H.
    change (Z.to_N (bv_unsigned (number_byte n)) + 256 * block_number (low_bytes k (n / 256)) = n).
    rewrite IH by (apply N.Div0.div_lt_upper_bound; exact H).
    unfold number_byte. rewrite Z_to_bv_unsigned. unfold bv_wrap.
    change (bv_modulus 8) with (Z.of_N 256). rewrite <- N2Z.inj_mod, N2Z.id, N.add_comm. symmetry. apply N.div_mod'.
Qed.

Lemma low_of_number l : low_bytes (length l) (block_number l) = l.
Proof.
  induction l as [|b l IH]; [reflexivity |].
  pose proof (bv_unsigned_in_range _ b) as R. change (bv_modulus 8) with 256%Z in R.
  assert (B : Z.to_N (bv_unsigned b) < 256) by lia.
  set (n := block_number (b :: l)).
  assert (E : n = 256 * block_number l + Z.to_N (bv_unsigned b)) by apply N.add_comm.
  cbn [length low_bytes]. rewrite <- (N.div_unique _ _ _ _ B E), IH. f_equal.
  unfold number_byte. apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap.
  change (bv_modulus 8) with (Z.of_N 256). rewrite <- N2Z.inj_mod, <- (N.mod_unique _ _ _ _ B E).
  apply Z2N.id. lia.
Qed.

(* Read each complete word at its offset. *)
Definition read_values (l : ByteString) : list N :=
  map (manifest_word l) (map N.of_nat (seq 0 (length l / 8))).

Lemma read_block bs l : length bs = 8%nat -> read_values (bs ++ l) = block_number bs :: read_values l.
Proof.
  intros L. unfold read_values. rewrite length_app, L.
  change ((8 + length l) / 8)%nat with ((1 * 8 + length l) / 8)%nat.
  rewrite Nat.div_add_l by discriminate. cbn [Nat.add seq map]. rewrite <- seq_shift, !map_map.
  f_equal.
  - change (block_number (firstn 8 (bs ++ l)) = block_number bs).
    rewrite firstn_app, firstn_all2 by lia. rewrite L. cbn [firstn Nat.sub]. rewrite app_nil_r. reflexivity.
  - apply map_ext. intros i. unfold manifest_word.
    replace (N.to_nat (8 * N.of_nat (S i))) with (length bs + N.to_nat (8 * N.of_nat i))%nat by lia.
    rewrite skipn_app, skipn_all2 by lia. rewrite Nat.add_sub_swap by lia. rewrite Nat.sub_diag. reflexivity.
Qed.

Lemma written_values xs : write_words xs <> [] -> read_values (write_words xs) = xs.
Proof.
  unfold write_words. destruct (forallb _ xs) eqn:W; [intros _ |contradiction].
  induction xs as [|n xs IH]; [reflexivity |]. cbn [forallb] in W. apply andb_true_iff in W as [B W].
  cbn [flat_map]. rewrite read_block by reflexivity. rewrite (IH W), number_of_low; [reflexivity |].
  apply N.ltb_lt in B. exact B.
Qed.

Lemma values_written n l : length l = (n * 8)%nat -> flat_map (low_bytes 8) (read_values l) = l.
Proof.
  revert l. induction n as [|n IH]; intros l L.
  - destruct l; [reflexivity |discriminate].
  - assert (E : length (firstn 8 l) = 8%nat) by (rewrite length_firstn; lia).
    rewrite <- (firstn_skipn 8 l) at 1. rewrite read_block by exact E. cbn [flat_map].
    rewrite IH by (rewrite length_skipn; lia).
    pose proof (low_of_number (firstn 8 l)) as H. rewrite E in H. rewrite H. apply firstn_skipn.
Qed.

(* The fixed comparisons give the prefix. Each other word occurs in its own field. *)
Lemma parsed_values l m : parse_manifest l = Some m -> read_values l = writer_prefix ++ outline_fields m.
Proof.
  intros H. destruct (parsed_bounds _ _ H) as [L _].
  unfold read_values. rewrite L. revert H. unfold parse_manifest. generalize (manifest_word l) as w.
  intros w. cbv zeta. destruct (_ && _) eqn:C; [|discriminate].
  destruct (manifest_slot _) as [s|] eqn:S; [|discriminate]. intros [= <-].
  apply andb_true_iff in C as [_ C]. cbn [manifest_constants forallb] in C.
  rewrite !andb_true_iff, !N.eqb_eq in C. decompose [and] C.
  change (448 / 8)%nat with 56%nat. cbv [seq map N.of_nat Pos.of_succ_nat Pos.succ].
  repeat match goal with H : w _ = _ |- _ => rewrite H; clear H end.
  destruct (w 45) as [|[[p|p|]|[p|p|]|]]; try discriminate; injection S as <-; reflexivity.
Qed.

Lemma outline_returned m : length (outline_bytes m) = 448%nat -> parse_manifest (outline_bytes m) = Some m.
Proof.
  intros L.
  assert (H : read_values (outline_bytes m) = writer_prefix ++ outline_fields m).
  { apply written_values. intros E. change (outline_bytes m = []) in E. rewrite E in L. discriminate. }
  unfold read_values in H. unfold parse_manifest. rewrite L in H |- *. revert H.
  generalize (manifest_word (outline_bytes m)) as w. intros w. cbv zeta.
  change (448 / 8)%nat with 56%nat. cbv [seq map N.of_nat Pos.of_succ_nat Pos.succ].
  cbn [writer_prefix outline_fields flat_map app all_parts map manifest_constants forallb].
  intros E. injection E. clear E L. repeat intros ->.
  destruct m as [r [[] [] [] [] [] [] [] [] [] [] [] [] [] [] []] [] [] [[] []]]; reflexivity.
Qed.

Theorem manifest_parsed l m : parse_manifest l = Some m <-> Fitting m /\ l = outline_bytes m.
Proof.
  split.
  - intros H. destruct (parsed_bounds _ _ H) as [L F]. split; [exact F |].
    rewrite (outline_written m F), <- (parsed_values l m H). symmetry. apply (values_written 56 l L).
  - intros [F ->]. apply outline_returned. rewrite (outline_written _ F). reflexivity.
Qed.

(* Equal access words agree on the three bits of each part. *)
Lemma access_word_unique f g : access_word f = access_word g -> forall op p, f op p = g op p.
Proof.
  assert (D : forall a b n m, N.b2n a + 2 * n = N.b2n b + 2 * m -> a = b /\ n = m).
  { intros [] [] n m; cbn [N.b2n]; intros E; split; try reflexivity; lia. }
  assert (A : forall x y z n, x + 2 * y + 4 * z + 8 * n = x + 2 * (y + 2 * (z + 2 * n))) by (intros; ring).
  intros E op p. pose proof (every_part p) as P. unfold access_word in E.
  revert E P. generalize all_parts. induction l as [|q l IH]; [intros _ [] |].
  cbn [fold_right]. rewrite !A. intros E. apply D in E as [R E]. apply D in E as [W E]. apply D in E as [X E].
  intros [<-|P]; [destruct op; assumption |exact (IH E P)].
Qed.

(* The counts fix where the subjects and routes end. *)
Lemma prefix_shape C xs : manifest_words C = writer_prefix ++ xs -> Shape C.
Proof.
  unfold manifest_words, shape_words, writer_prefix, Shape. cbn [app map].
  intros E. injection E as _ S E. apply (Nat2N.inj _ 3) in S.
  destruct (subjects C) as [|a [|b [|c [|d ds]]]]; try discriminate.
  cbn [app] in E. injection E as -> -> -> R E. apply (Nat2N.inj _ 2) in R.
  destruct (routes C) as [|[i j] [|[k u] [|t ts]]]; try discriminate.
  cbn [app flat_map] in E. injection E as -> -> -> -> A B V _.
  split; [reflexivity |]. split; [reflexivity |]. intros r.
  apply (access_word_unique _ (fun op p => authorised r op (object_of p))). destruct r; assumption.
Qed.

Theorem candidate_parsed C m :
  parse_manifest (write_manifest C) = Some m <-> Shape C /\ Fitting (outline_of C) /\ m = outline_of C.
Proof.
  split.
  - intros H. destruct (parsed_bounds _ _ H) as [L F].
    assert (V : write_manifest C <> [] -> read_values (write_manifest C) = manifest_words C)
      by (unfold write_manifest; apply written_values).
    pose proof (parsed_values _ _ H) as E. rewrite V in E by (intros Z; rewrite Z in L; discriminate).
    pose proof (prefix_shape _ _ E) as S. rewrite (shaped_manifest _ S) in L, H.
    rewrite (outline_returned _ L) in H. injection H as <-. auto.
  - intros [S [F ->]]. rewrite (shaped_manifest _ S). apply manifest_parsed. exact (conj F eq_refl).
Qed.

Theorem supported_parsed T d : profile_revision T < 2 ^ 64 -> Supported T d ->
  parse_manifest (write_manifest (manifest_for T d)) = Some (outline_of (manifest_for T d)).
Proof.
  intros R D. destruct (manifest_valid _ _ D) as [K _]. apply candidate_parsed.
  exact (conj (proj1 K) (conj (checked_fitting _ _ R K) eq_refl)).
Qed.

Print Assumptions number_of_low.
Print Assumptions low_of_number.
Print Assumptions read_block.
Print Assumptions written_values.
Print Assumptions values_written.
Print Assumptions parsed_values.
Print Assumptions outline_returned.
Print Assumptions manifest_parsed.
Print Assumptions access_word_unique.
Print Assumptions prefix_shape.
Print Assumptions candidate_parsed.
Print Assumptions supported_parsed.
