(* K0.12. Each alternative of the generated decoder answers as the table does. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects.
From K06 Require Import Replies.
From K12 Require Import Alternatives Table.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Notation uns w := (bv_unsigned (n := 32) w).
Lemma same_bits n (x y : bv n) : MachineWord.MachineWord.eqb x y = (bv_unsigned x =? bv_unsigned y).
Proof.
  unfold MachineWord.MachineWord.eqb. destruct (Z.eqb_spec (bv_unsigned x) (bv_unsigned y)) as [E | E].
  - apply bv_eq in E. subst. apply bool_decide_eq_true. reflexivity.
  - apply bool_decide_eq_false. intros ->. contradiction.
Qed.
Lemma field_bits (w : mword 32) l n : bv_unsigned (bv_extract (n := 32) l n w) = field (uns w)
  (Z.of_N l + Z.of_N n - 1) (Z.of_N l).
Proof.
  rewrite bv_extract_unsigned. unfold bv_wrap, field, bv_modulus. rewrite Z.shiftr_div_pow2 by lia.
  do 2 f_equal. lia.
Qed.
Ltac to_field w x := lazymatch x with
  | w => constr:(uns w)
  | subrange_vec_dec w ?hi ?lo => constr:(field (uns w) hi lo) end.
Ltac test w n x c :=
  let f := to_field w x in let v := eval vm_compute in (bv_unsigned c) in
  replace (@eq_vec n x c) with (f =? v) by (symmetry; etransitivity; [exact (same_bits _ x c) |];
    first [ reflexivity | f_equal; lazymatch x with subrange_vec_dec _ ?hi ?lo =>
      exact (field_bits w (Z.to_N lo) (Z.to_N (hi - lo + 1))) end]).

Definition class_of (i : instruction) : option class :=
  match i with
  | UTYPE _ => Some Is_UTYPE | JAL _ => Some Is_JAL | JALR _ => Some Is_JALR | BTYPE _ => Some Is_BTYPE
  | STORE _ => Some Is_STORE | ITYPE _ => Some Is_ITYPE | SHIFTIOP _ => Some Is_SHIFTIOP | RTYPE _ => Some Is_RTYPE
  | ADDIW _ => Some Is_ADDIW | SHIFTIWOP _ => Some Is_SHIFTIWOP | RTYPEW _ => Some Is_RTYPEW
  | FENCE _ | FENCE_TSO _ => Some Is_FENCE | ECALL _ => Some Is_ECALL | EBREAK _ => Some Is_EBREAK
  | MRET _ => Some Is_MRET | WFI _ => Some Is_WFI | CSRReg _ => Some Is_CSRReg | CSRImm _ => Some Is_CSRImm
  | FENCEI _ => Some Is_FENCEI | _ => None end.
Definition load_of (w : mword 32) n u := LOAD (subrange_vec_dec w 31 20, Regidx (subrange_vec_dec w 19 15),
  Regidx (subrange_vec_dec w 11 7), u, n).
Definition agrees (w : mword 32) (i : instruction) (k : sort) : Prop :=
  match k with
  | Loads n u => i = load_of w n u
  | Others c => class_of i = Some c
  | Illegal => i = ILLEGAL w \/ uns w = 0x10200073 /\ i = SRET tt end.
Definition named names := filter (fun '(name, _, _) => existsb (String.eqb name) names) table.
Definition vsha (w : Z) := (field w 6 0 =? 0x77) && (field w 14 12 =? 2) && existsb (Z.eqb (field w 31 25)) [91; 93;
  95].
Definition sew_legal s : Prop := field (bv_unsigned (register_lookup vtype s)) 5 3 < 4.
Definition Judged (w : mword 32) (a : M (option instruction)) (names : list string) : Prop :=
  (exists o, a = returnM o /\
  match o with
  | None => forallb (fun '(_, row, _) => negb (fits (uns w) row)) (named names) = true
  | Some i => (exists x, find (fun '(_, row, _) => fits (uns w) row) (named names) = Some x /\ agrees w i (snd x)) \/
      (uns w = 0x10200073 /\ i = SRET tt)
  end) \/
  vsha (uns w) = true /\ names = [] /\ forall mem s, sew_legal s -> Performs mem s a None [] [] 1.
Lemma reg_matches r : encdec_reg_backwards_matches r = true. Proof. reflexivity. Qed.
Lemma reg_named r : encdec_reg_backwards r = returnM (Regidx r).
Proof.
  transitivity (returnM (Regidx (subrange_vec_dec (n := 5) r 4 0)) : M regidx); [reflexivity |]. do 2 f_equal.
  change (bv_extract 0 5 r = r). apply bv_eq. rewrite bv_extract_unsigned. change (Z.of_N 0) with 0.
  rewrite Z.shiftr_0_r. apply bv_wrap_small, bv_unsigned_in_range.
Qed.
Lemma funct3_low w : field w 13 12 = field w 14 12 mod 4.
Proof. unfold field. change (2^(13 - 12 + 1)) with 4. change (2^(14 - 12 + 1)) with 8. change (2^12) with 4096.
  Z.to_euclidean_division_equations; lia. Qed.
Lemma funct3_high w : field w 14 14 = field w 14 12 / 4.
Proof. unfold field. change (2^(14 - 14 + 1)) with 2. change (2^(14 - 12 + 1)) with 8. change (2^12) with 4096.
  change (2^14) with 16384. Z.to_euclidean_division_equations; lia. Qed.
Lemma funct3_range w : In (field w 14 12) [0; 1; 2; 3; 4; 5; 6; 7].
Proof. unfold field. change (2^(14 - 12 + 1)) with 8. pose proof (Z.mod_pos_bound (w / 2^12) 8 eq_refl). cbn. lia. Qed.
Ltac to_fields w := repeat lazymatch goal with |- context [@eq_vec ?n ?x ?c] => test w n x c end.
Ltac open_rows := lazymatch goal with |- context [named ?n] => let t :=
  eval vm_compute in (named n) in change (named n) with t end.
Ltac decide_field w hi lo := repeat match goal with |- context [field (uns w) hi lo =? ?v] =>
  let E := fresh "E" in destruct (Z.eqb_spec (field (uns w) hi lo) v) as [E|]; [rewrite ?E|] end.
Ltac row_answered := eexists; split; [reflexivity | first [reflexivity | left; eexists; split; reflexivity | right;
  split; [reflexivity | vm_compute; reflexivity]]].
Ltac judge w :=
  unfold Judged; left; open_rows;
  cbv beta zeta delta [encdec_uop_backwards_matches encdec_uop_backwards encdec_bop_backwards_matches
    encdec_bop_backwards encdec_iop_backwards_matches encdec_iop_backwards width_enc_backwards_matches
    width_enc_backwards
    bool_bit_backwards_matches bool_bit_backwards encdec_csrop_backwards_matches encdec_csrop_backwards];
  rewrite ?reg_matches; to_fields w; rewrite ?funct3_low, ?funct3_high; cbn [fits forallb find];
  decide_field w 6 0; [ .. | rewrite ?Bool.andb_false_r; cbn [andb negb]; row_answered];
  let R := fresh in pose proof (funct3_range (uns w)) as R; revert R; generalize (field (uns w) 14 12);
  let f := fresh in intros f R; cbn [In] in R; repeat destruct R as [<- | R]; try contradiction; cbn;
  decide_field w 31 25; decide_field w 31 26; cbn; row_answered.

Lemma guarded (c : bool) (a : M (option instruction)) : (c = true -> a = returnM None) ->
  (if c then a else returnM None) = returnM None.
Proof. destruct c; [intro H; exact (H eq_refl) | reflexivity]. Qed.
Lemma amo_off width op rs2 rd : amo_encoding_valid width op rs2 rd = returnM false.
Proof. destruct rs2, rd, op; reflexivity. Qed.
Lemma float_off width : float_load_store_width_supported width = returnM false.
Proof. unfold float_load_store_width_supported. destruct (width =? 1); [reflexivity|]. destruct (width =? 2);
  [reflexivity|]. destruct (width =? 4); reflexivity. Qed.
Lemma swap (g : bool) (m : M bool) (f : bool -> M (option instruction)) v : m = returnM v -> (g = true ->
  f v = returnM None) -> g = true -> Defs.bind m f = returnM None.
Proof. intros ->. exact id. Qed.
Lemma through {A} (g h : bool) (m : M A) (f : A -> M (option instruction)) :
  (h = true -> exists v, m = returnM v) -> (g = true -> h = true) -> (forall v, g = true -> f v = returnM None) ->
    g = true -> Defs.bind m f = returnM None.
Proof. intros P I F G. destruct (P (I G)) as [v ->]. apply F, G. Qed.

Ltac split_tests := cbv zeta; repeat match goal with |- context [@eq_vec ?n ?a ?b] => generalize (@eq_vec n a b);
  let c := fresh in intro c; destruct c end.
Ltac operand_known := let r := fresh in
  match goal with |- ?h ?r = true -> exists v, ?x ?r = _ => generalize r; intro; unfold h, x; split_tests;
    (discriminate || (intros _; eexists; reflexivity)) end.
Ltac test_assumed := let H := fresh in intro H; repeat match goal with H : andb _ _ = true |- _ => apply andb_prop in
  H; destruct H end; assumption.
Ltac find_test g r k := match g with context [?h r] => lazymatch type of (h r) with bool => k (h r) end end.
Ltac to_none :=
  lazymatch goal with
  | |- _ = true -> returnM None = _ => intros _; reflexivity
  | |- _ = true -> Defs.bind (amo_encoding_valid _ _ _ _) _ = _ => apply (swap _ _ _ _ (amo_off _ _ _ _)); cbv beta;
    to_none
  | |- _ = true -> Defs.bind (float_load_store_width_supported _) _ = _ => apply (swap _ _ _ _ (float_off _));
    cbv beta; to_none
  | |- _ = true -> Defs.bind (Defs.and_boolM (returnM ?b) _) _ = _ => generalize b; let b := fresh in intro b;
    destruct b; [ | intros _; reflexivity ]; to_next
  | |- _ => to_next
  end
with to_next :=
  lazymatch goal with
  | |- ?g = true -> Defs.bind ?m ?f = _ =>
      let m' := eval hnf in m in
      lazymatch m' with
      | Ret ?v => change (g = true -> f v = returnM None); cbv beta; to_none
      | _ => lazymatch m with ?x ?r => find_test g r ltac:(fun h => apply (through g h m f);
        [ operand_known | test_assumed | let v := fresh in intro v; to_none ]) end
      end
  | |- _ = true -> returnM (if false then _ else None) = _ => intros _; reflexivity
  | |- _ = true -> returnM _ = _ => intros _; reflexivity
  end.
Ltac refused := lazymatch goal with |- (if ?c then ?a else _) = _ => apply guarded;
  to_none | |- Defs.bind _ _ = _ => cut (true = true); [to_none | reflexivity] end.

Definition load_names := ["LB"; "LH"; "LW"; "LD"; "LBU"; "LHU"; "LWU"]%string.
Definition plan (k : nat) : list string := match k with
  | 2 => ["LUI"; "AUIPC"] | 3 => ["JAL"] | 4 => ["JALR"] | 5 => ["BEQ"; "BNE"; "BLT"; "BGE"; "BLTU"; "BGEU"]
  | 6 => ["ADDI"; "SLTI"; "SLTIU"; "XORI"; "ORI"; "ANDI"] | 7 => ["SLLI"] | 8 => ["SRLI"] | 9 => ["SRAI"]
  | 10 => ["ADD"] | 11 => ["SLT"] | 12 => ["SLTU"] | 13 => ["AND"] | 14 => ["OR"] | 15 => ["XOR"] | 16 => ["SLL"]
  | 17 => ["SRL"] | 18 => ["SUB"] | 19 => ["SRA"] | 20 => load_names
  | 21 => ["SB"; "SH"; "SW"; "SD"] | 22 => ["ADDIW"] | 23 => ["ADDW"] | 24 => ["SUBW"] | 25 => ["SLLW"] | 26 => ["SRLW"]
  | 27 => ["SRAW"] | 28 => ["SLLIW"] | 29 => ["SRLIW"] | 30 => ["SRAIW"] | 31 => ["FENCE"]
  | 32 => ["ECALL"; "MRET"; "EBREAK"; "WFI"] | 370 => ["CSRRW"; "CSRRS"; "CSRRC"] | 371 => ["CSRRWI"; "CSRRSI";
    "CSRRCI"]
  | 384 => ["FENCE.I"] | _ => [] end%string%nat.

Lemma pads_off b : Defs.and_boolM (currentlyEnabled Ext_Zicfilp) (returnM b) = returnM false. Proof. reflexivity. Qed.
Lemma svinval_off m : Defs.and_boolM (currentlyEnabled Ext_Svinval) m = returnM false. Proof. reflexivity. Qed.
Lemma no_translation : Defs.or_boolM (virtual_memory_supported tt) (returnM (not true)) = returnM false. Proof.
reflexivity. Qed.
Lemma refused_judged w a : a = returnM None -> Judged w a [].
Proof. intros ->. left. exists None. split; reflexivity. Qed.
(* A row that fixes all 32 bits fits one word. *)
Definition fixes_all (row : list (Z * Z * Z)) v := forallb (fun i => existsb (fun '(hi, lo, u) =>
  (0 <=? lo) && (lo <=? i) && (i <=? hi) && Bool.eqb (Z.testbit u (i - lo)) (Z.testbit v i)) row)
    (map Z.of_nat (seq 0 32)).
Lemma one_word_row w row v : 0 <= w < 2^32 -> 0 <= v < 2^32 -> fixes_all row v = true -> fits v row = true ->
  fits w row = (w =? v).
Proof.
  intros W V H F. destruct (Z.eqb_spec w v) as [-> | N]; [exact F |].
  apply Bool.not_true_is_false. intro G. apply N. apply Z.bits_inj'. intros i I. destruct (Z.ltb_spec i 32).
  - unfold fixes_all, fits in *. rewrite forallb_forall in H, G.
    specialize (H i ltac:(apply in_map_iff; exists (Z.to_nat i); split; [lia | apply in_seq; lia])).
    apply existsb_exists in H as ([[hi lo] u] & R & H). specialize (G _ R). cbv beta iota in G. apply Z.eqb_eq in G.
    rewrite !Bool.andb_true_iff, !Z.leb_le in H. destruct H as [[[L1 L2] L3] E]. apply Bool.eqb_prop in E.
    rewrite <- E, <- G. symmetry. apply field_bit; lia.
  - rewrite <- (Z.mod_small w (2^32)), <- (Z.mod_small v (2^32)), !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.
Ltac word_row w :=
  match goal with |- context [@eq_vec ?n w ?c] => let v := eval vm_compute in (bv_unsigned (n := 32) c) in
    replace (@eq_vec n w c) with (uns w =? v) by (symmetry; etransitivity; [exact (same_bits _ w c) | reflexivity]) end.
(* The eight words of the load opcode on which the decoder and the table disagree
   about being a load, its width or its sign. *)
Definition load_opcodes := map (fun f => f * 4096 + 3) [0; 1; 2; 3; 4; 5; 6; 7].
Definition same_load (m : M instruction) (k : sort) : bool :=
  match m, k with
  | Ret (LOAD (_, _, _, u, n)), Loads m v => (n =? m) && Bool.eqb u v
  | Ret (LOAD _), _ => false
  | Ret _, Loads _ _ => false
  | Ret _, _ => true
  | _, _ => false end.
Definition uncovered : list Z := filter (fun v => negb (same_load (ext_decode (Z_to_bv 32 v)) (classify v)))
  load_opcodes.
Definition Covered w := uncovered = [] \/ exists n u, classify (uns w) = Loads n u.
Definition none_fits w names := forallb (fun '(_, row, _) => negb (fits (uns w) row)) (named names) = true.
Lemma loads_named : forallb (fun '(name, _, k) => match k with Loads _ _ => existsb (String.eqb name)
  load_names | _ => true end) table = true.
Proof. vm_compute. reflexivity. Qed.
Lemma load_fits w n u : classify (uns w) = Loads n u -> none_fits w load_names -> False.
Proof.
  unfold classify. destruct (find _ table) as [[[name row] k] |] eqn:F; [intros -> | discriminate]. intro N.
  apply find_some in F as [I F]. pose proof loads_named as L. rewrite forallb_forall in L. specialize (L _ I).
  cbv beta iota in L.
  unfold none_fits in N. rewrite forallb_forall in N. specialize (N (name, row, Loads n u)). cbv beta iota in N, F.
  rewrite F in N.
  enough (false = true) by discriminate. apply N, filter_In. split; assumption.
Qed.
Lemma live20 w : Covered w -> Judged w (nth 20 (alternatives w) (returnM None)) load_names.
Proof.
  intro C. cbv beta delta [alternatives nth] iota. rewrite !reg_named. unfold Judged. left.
  cbv beta zeta delta [width_enc_backwards_matches width_enc_backwards bool_bit_backwards_matches bool_bit_backwards].
  rewrite ?reg_matches. to_fields w. rewrite ?funct3_low, ?funct3_high.
  destruct (Z.eqb_spec (field (uns w) 6 0) 3) as [E | E].
  - pose proof (funct3_range (uns w)) as R. cbn [In] in R.
    repeat destruct R as [R | R]; try contradiction; symmetry in R; rewrite R in *; open_rows;
      cbn [fits forallb find]; rewrite ?E, ?R; cbn.
    all: first [ row_answered | exfalso; destruct C as [C | (n & u & C)]; [vm_compute in C; discriminate C |
      apply (load_fits w n u C); unfold none_fits; open_rows; cbn [forallb fits]; rewrite ?E, ?R; reflexivity] ].
  - apply Z.eqb_neq in E. open_rows. cbn [fits forallb find]. rewrite ?E, ?Bool.andb_false_r. cbn [andb negb].
    row_answered.
Qed.
Lemma live31 w : Judged w (nth 31 (alternatives w) (returnM None)) ["FENCE"]%string.
Proof.
  cbv beta delta [alternatives nth] iota. word_row w. destruct (Z.eqb_spec (uns w) 0x8330000F) as [E |]; [|judge w].
  left. exists (Some (FENCE_TSO tt)). split; [reflexivity |]. left. eexists. unfold fits. rewrite E. split;
    vm_compute; reflexivity.
Qed.
Lemma live32 w : Judged w (nth 32 (alternatives w) (returnM None)) ["ECALL"; "MRET"; "EBREAK"; "WFI"]%string.
Proof.
  cbv beta delta [alternatives nth] iota. pose proof (bv_unsigned_in_range 32 w) as R.
  change (bv_modulus 32) with (2^32) in R.
  left. open_rows. cbn [forallb find].
  repeat match goal with |- context [fits (uns w) ?row] => first
    [ rewrite (one_word_row (uns w) row 0x73 R) by (vm_compute; split; congruence || reflexivity)
    | rewrite (one_word_row (uns w) row 0x100073 R) by (vm_compute; split; congruence || reflexivity)
    | rewrite (one_word_row (uns w) row 0x30200073 R) by (vm_compute; split; congruence || reflexivity)
    | rewrite (one_word_row (uns w) row 0x10500073 R) by (vm_compute; split; congruence || reflexivity) ] end.
  do 5 (word_row w; match goal with |- context [if uns w =? ?v then _ else _] => destruct (Z.eqb_spec (uns w) v)
    as [E |] end;
    [rewrite ?E; eexists; split; [reflexivity |]; first [left; eexists; split; reflexivity | right; split;
      reflexivity] |]).
  exists None. split; [|reflexivity]. rewrite !reg_named.
  destruct (_ && _); [|reflexivity].
  transitivity (Defs.bind (Defs.or_boolM (virtual_memory_supported tt) (returnM (not true))) (fun b : bool =>
    returnM (if b then Some (SFENCE_VMA (Regidx (subrange_vec_dec w 19 15), Regidx (subrange_vec_dec w 24 20)))
      else None)));
    [reflexivity | rewrite no_translation; reflexivity].
Qed.

Lemma live245 w : Judged w (nth 245 (alternatives w) (returnM None)) [].
Proof.
  apply refused_judged. cbv beta delta [alternatives nth] iota. apply guarded.
  match goal with |- ?g = true ->
    Defs.bind ?m ?f = _ => match m with ?x ?r => find_test g r ltac:(fun h => apply (through g h m f)) end end.
  - operand_known. - test_assumed. - intros v _. destruct v; reflexivity.
Qed.
Lemma live246 w : Judged w (nth 246 (alternatives w) (returnM None)) [].
Proof.
  apply refused_judged. cbv beta delta [alternatives nth] iota. apply guarded.
  match goal with |- ?g = true ->
    Defs.bind ?m ?f = _ => match m with ?x ?r => find_test g r ltac:(fun h => apply (through g h m f)) end end.
  - operand_known. - test_assumed. - intros v _. destruct v; reflexivity.
Qed.
Lemma live373 w : Judged w (nth 373 (alternatives w) (returnM None)) [].
Proof.
  apply refused_judged. cbv beta delta [alternatives nth] iota. rewrite svinval_off.
  change (Defs.bind (returnM false) ?f) with (f false). cbv beta iota. refused.
Qed.
Lemma field_split w : field w 31 25 = 2 * field w 31 26 + field w 25 25.
Proof.
  unfold field. change (2^(31 - 25 + 1)) with 128. change (2^(31 - 26 + 1)) with 64. change (2^(25 - 25 + 1)) with 2.
  change (2^26) with 67108864. change (2^25) with 33554432. Z.to_euclidean_division_equations; lia.
Qed.
Lemma reads_sew mem s (f : Z -> M (option instruction)) : sew_legal s -> (forall v, f v = returnM None) ->
  Performs mem s (Defs.bind (get_sew tt) f) None [] [] 1.
Proof.
  intros L F. unfold sew_legal in L. eapply performs_read; [reflexivity |].
  set (v := register_lookup vtype s) in *.
  assert (uint (_get_Vtype_vsew v) = field (bv_unsigned v) 5 3) as U.
  { transitivity (Z.of_N (Z.to_N (bv_unsigned (bv_extract (n := 64) 3 3 v)))); [reflexivity |].
    rewrite Z2N.id, bv_extract_unsigned by apply bv_unsigned_in_range. unfold bv_wrap, field.
    rewrite Z.shiftr_div_pow2 by lia. reflexivity. }
  match goal with |- Performs _ _ ?t _ _ _ _ => change t with (Defs.bind (Defs.bind
    (Defs.bind (Defs.assert_exp' (uint (_get_Vtype_vsew v) <? 4)
      "Reserved SEW stored in vtype register. This should be impossible.")
      (fun _ => returnM (uint (_get_Vtype_vsew v) + 3))) (fun p => returnM (pow2 p))) f) end.
  rewrite U. apply Z.ltb_lt in L. revert L. generalize (field (bv_unsigned v) 5 3 <? 4).
  intros [] L; [|discriminate].
  match goal with |- Performs _ _ ?t _ _ _ _ => change t with (f (pow2 (field (bv_unsigned v) 5 3 + 3))) end.
  rewrite F. apply performs_done. reflexivity.
Qed.
Lemma live362 w : Judged w (nth 362 (alternatives w) (returnM None)) [].
Proof.
  cbv beta delta [alternatives nth] iota.
  match goal with |- Judged w (if ?c then _ else _) _ => destruct c eqn:G end; [right | left; exists None; split;
    reflexivity].
  rewrite ?reg_matches in G. cbv beta zeta delta [encdec_vreg_backwards_matches] in G. revert G. to_fields w. intro G.
  rewrite !Bool.andb_true_iff in G. destruct G as [_ (A & B & C)].
  split; [unfold vsha; apply Z.eqb_eq in A; rewrite A, B, C; reflexivity |]. split; [reflexivity |].
  intros mem s L. apply reads_sew; [exact L | reflexivity].
Qed.
Lemma live363 w : Judged w (nth 363 (alternatives w) (returnM None)) [].
Proof.
  cbv beta delta [alternatives nth] iota.
  match goal with |- Judged w (if ?c then _ else _) _ => destruct c eqn:G end; [right | left; exists None; split;
    reflexivity].
  rewrite ?reg_matches in G. cbv beta zeta delta [encdec_vsha2_backwards_matches encdec_vreg_backwards_matches] in G.
  revert G. to_fields w. intro G.
  rewrite !Bool.andb_true_iff in G. destruct G as [[H _] (A & B & C)]. apply Z.eqb_eq in A.
  assert (field (uns w) 31 26 = 46 \/ field (uns w) 31 26 = 47) as D
    by (destruct (Z.eqb_spec (field (uns w) 31 26) 46), (Z.eqb_spec (field (uns w) 31 26) 47); first [left;
      assumption | right; assumption | discriminate]).
  split; [unfold vsha; rewrite field_split, A, B, C; destruct D as [-> | ->]; reflexivity |]. split; [reflexivity |].
  intros mem s L. unfold encdec_vsha2_backwards. cbv zeta. to_fields w.
  destruct D as [-> | ->]; exact (reads_sew mem s _ L (fun v => eq_refl)).
Qed.
Fixpoint Judges w k (l : list (M (option instruction))) : Prop := match l with
  | [] => True | a :: rest => Judged w a (plan k) /\ Judges w (S k) rest end.
Lemma judges_app w l m k : Judges w k l -> Judges w (List.length l + k) m -> Judges w k (l ++ m).
Proof.
  revert k. induction l as [|a l IH]; intros k; [exact (fun _ H => H) |]. intros [H R] M. split; [exact H |].
  apply IH; [exact R |]. rewrite <- plus_n_Sm. exact M.
Qed.
Ltac live w := first [ judge w | rewrite pads_off; change (Defs.bind (returnM false) ?f) with (f false);
  cbv beta iota; judge w
  | rewrite !reg_named; judge w ].
Ltac sweep w k := lazymatch goal with
    | |- Judges _ _ [] => exact Logic.I
    | |- Judges _ _ _ => split; [ let p := eval compute in (plan k) in change (plan k) with p; cbv beta;
        lazymatch k with
        | 20%nat => apply (live20 w); assumption | 31%nat => exact (live31 w) | 32%nat => exact (live32 w)
          | 245%nat => exact (live245 w) | 246%nat => exact (live246 w)
        | 362%nat => exact (live362 w) | 363%nat => exact (live363 w) | 373%nat => exact (live373 w)
        | _ => lazymatch p with [] => apply refused_judged; refused | _ => live w end end | sweep w (S k) ] end.
Ltac chunk k := let w := fresh "w" in intro w; try (intro); cbv beta delta [alternatives skipn firstn] iota; sweep w k.
Lemma judged_0 w : Covered w -> Judges w 0 (firstn 34 (skipn 0 (alternatives w))).
Proof. revert w. chunk 0%nat. Qed.
Lemma judged_34 w : Judges w 34 (firstn 60 (skipn 34 (alternatives w))).
Proof. revert w. chunk 34%nat. Qed.
Lemma judged_94 w : Judges w 94 (firstn 60 (skipn 94 (alternatives w))).
Proof. revert w. chunk 94%nat. Qed.
Lemma judged_154 w : Judges w 154 (firstn 60 (skipn 154 (alternatives w))).
Proof. revert w. chunk 154%nat. Qed.
Lemma judged_214 w : Judges w 214 (firstn 60 (skipn 214 (alternatives w))).
Proof. revert w. chunk 214%nat. Qed.
Lemma judged_274 w : Judges w 274 (firstn 60 (skipn 274 (alternatives w))).
Proof. revert w. chunk 274%nat. Qed.
Lemma judged_334 w : Judges w 334 (firstn 60 (skipn 334 (alternatives w))).
Proof. revert w. chunk 334%nat. Qed.

Print Assumptions same_bits.
Print Assumptions field_bits.
Print Assumptions reg_matches.
Print Assumptions reg_named.
Print Assumptions funct3_low.
Print Assumptions funct3_high.
Print Assumptions funct3_range.
Print Assumptions guarded.
Print Assumptions amo_off.
Print Assumptions float_off.
Print Assumptions swap.
Print Assumptions through.
Print Assumptions pads_off.
Print Assumptions svinval_off.
Print Assumptions no_translation.
Print Assumptions refused_judged.
Print Assumptions one_word_row.
Print Assumptions loads_named.
Print Assumptions load_fits.
Print Assumptions live20.
Print Assumptions live31.
Print Assumptions live32.
Print Assumptions live245.
Print Assumptions live246.
Print Assumptions live373.
Print Assumptions field_split.
Print Assumptions reads_sew.
Print Assumptions live362.
Print Assumptions live363.
Print Assumptions judges_app.
Print Assumptions judged_0.
Print Assumptions judged_34.
Print Assumptions judged_94.
Print Assumptions judged_154.
Print Assumptions judged_214.
Print Assumptions judged_274.
Print Assumptions judged_334.
