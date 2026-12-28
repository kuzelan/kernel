(* K0.12. The loads and the other enabled instructions of the K0.2 profile, as
   the ISA text lists them: Volume I 20191213 chapter 24, Volume II 20211203
   chapter 9. No line here comes from the generated decoder. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
Import ListNotations Ascii.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* Bits hi to lo of a word. *)
Definition field (w hi lo : Z) := (w / 2^lo) mod 2^(hi - lo + 1).
(* A row of the listing, from bit 31 down. 0 and 1 are fixed bits, a dot is an
   operand bit and a blank ends a field. *)
Fixpoint parse_row (text : string) (at_bit : Z) (open : option (Z * Z)) : list (Z * Z * Z) :=
  let close := fun rest => match open with Some (hi, v) => (hi, at_bit, v) :: rest | None => rest end in
  match text with
  | EmptyString => close []
  | String "0"%char more => parse_row more (at_bit - 1) (match open with Some (hi, v) => Some (hi, 2 * v)
    | None => Some (at_bit - 1, 0) end)
  | String "1"%char more => parse_row more (at_bit - 1) (match open with Some (hi, v) => Some (hi, 2 * v + 1)
    | None => Some (at_bit - 1, 1) end)
  | String " "%char more => close (parse_row more at_bit None)
  | String _ more => close (parse_row more (at_bit - 1) None)
  end.
Definition fits (w : Z) (row : list (Z * Z * Z)) := forallb (fun '(hi, lo, v) => field w hi lo =? v) row.
(* The constructors that the decoder returns for the other enabled instructions. *)
Inductive class := Is_UTYPE | Is_JAL | Is_JALR | Is_BTYPE | Is_STORE | Is_ITYPE | Is_SHIFTIOP | Is_RTYPE
  | Is_ADDIW | Is_SHIFTIWOP | Is_RTYPEW | Is_FENCE | Is_ECALL
  | Is_EBREAK | Is_MRET | Is_WFI | Is_CSRReg | Is_CSRImm | Is_FENCEI.
Inductive sort := Loads (bytes : Z) (unsigned : bool) | Others (c : class) | Illegal.
Local Open Scope string_scope.
Definition loads := [
  ("LB",  "............ ..... 000 ..... 0000011", (1, false));
  ("LH",  "............ ..... 001 ..... 0000011", (2, false));
  ("LW",  "............ ..... 010 ..... 0000011", (4, false));
  ("LD",  "............ ..... 011 ..... 0000011", (8, false));
  ("LBU", "............ ..... 100 ..... 0000011", (1, true));
  ("LHU", "............ ..... 101 ..... 0000011", (2, true));
  ("LWU", "............ ..... 110 ..... 0000011", (4, true))].
Definition others := [
  ("LUI",    ".................... ..... 0110111", Is_UTYPE);
  ("AUIPC",  ".................... ..... 0010111", Is_UTYPE);
  ("JAL",    ".................... ..... 1101111", Is_JAL);
  ("JALR",   "............ ..... 000 ..... 1100111", Is_JALR);
  ("BEQ",    "....... ..... ..... 000 ..... 1100011", Is_BTYPE);
  ("BNE",    "....... ..... ..... 001 ..... 1100011", Is_BTYPE);
  ("BLT",    "....... ..... ..... 100 ..... 1100011", Is_BTYPE);
  ("BGE",    "....... ..... ..... 101 ..... 1100011", Is_BTYPE);
  ("BLTU",   "....... ..... ..... 110 ..... 1100011", Is_BTYPE);
  ("BGEU",   "....... ..... ..... 111 ..... 1100011", Is_BTYPE);
  ("SB",     "....... ..... ..... 000 ..... 0100011", Is_STORE);
  ("SH",     "....... ..... ..... 001 ..... 0100011", Is_STORE);
  ("SW",     "....... ..... ..... 010 ..... 0100011", Is_STORE);
  ("SD",     "....... ..... ..... 011 ..... 0100011", Is_STORE);
  ("ADDI",   "............ ..... 000 ..... 0010011", Is_ITYPE);
  ("SLTI",   "............ ..... 010 ..... 0010011", Is_ITYPE);
  ("SLTIU",  "............ ..... 011 ..... 0010011", Is_ITYPE);
  ("XORI",   "............ ..... 100 ..... 0010011", Is_ITYPE);
  ("ORI",    "............ ..... 110 ..... 0010011", Is_ITYPE);
  ("ANDI",   "............ ..... 111 ..... 0010011", Is_ITYPE);
  ("SLLI",   "000000 ...... ..... 001 ..... 0010011", Is_SHIFTIOP);
  ("SRLI",   "000000 ...... ..... 101 ..... 0010011", Is_SHIFTIOP);
  ("SRAI",   "010000 ...... ..... 101 ..... 0010011", Is_SHIFTIOP);
  ("ADD",    "0000000 ..... ..... 000 ..... 0110011", Is_RTYPE);
  ("SUB",    "0100000 ..... ..... 000 ..... 0110011", Is_RTYPE);
  ("SLL",    "0000000 ..... ..... 001 ..... 0110011", Is_RTYPE);
  ("SLT",    "0000000 ..... ..... 010 ..... 0110011", Is_RTYPE);
  ("SLTU",   "0000000 ..... ..... 011 ..... 0110011", Is_RTYPE);
  ("XOR",    "0000000 ..... ..... 100 ..... 0110011", Is_RTYPE);
  ("SRL",    "0000000 ..... ..... 101 ..... 0110011", Is_RTYPE);
  ("SRA",    "0100000 ..... ..... 101 ..... 0110011", Is_RTYPE);
  ("OR",     "0000000 ..... ..... 110 ..... 0110011", Is_RTYPE);
  ("AND",    "0000000 ..... ..... 111 ..... 0110011", Is_RTYPE);
  ("FENCE",  ".... .... .... ..... 000 ..... 0001111", Is_FENCE);
  ("ECALL",  "000000000000 00000 000 00000 1110011", Is_ECALL);
  ("EBREAK", "000000000001 00000 000 00000 1110011", Is_EBREAK);
  ("ADDIW",  "............ ..... 000 ..... 0011011", Is_ADDIW);
  ("SLLIW",  "0000000 ..... ..... 001 ..... 0011011", Is_SHIFTIWOP);
  ("SRLIW",  "0000000 ..... ..... 101 ..... 0011011", Is_SHIFTIWOP);
  ("SRAIW",  "0100000 ..... ..... 101 ..... 0011011", Is_SHIFTIWOP);
  ("ADDW",   "0000000 ..... ..... 000 ..... 0111011", Is_RTYPEW);
  ("SUBW",   "0100000 ..... ..... 000 ..... 0111011", Is_RTYPEW);
  ("SLLW",   "0000000 ..... ..... 001 ..... 0111011", Is_RTYPEW);
  ("SRLW",   "0000000 ..... ..... 101 ..... 0111011", Is_RTYPEW);
  ("SRAW",   "0100000 ..... ..... 101 ..... 0111011", Is_RTYPEW);
  ("FENCE.I", "............ ..... 001 ..... 0001111", Is_FENCEI);
  ("CSRRW",  "............ ..... 001 ..... 1110011", Is_CSRReg);
  ("CSRRS",  "............ ..... 010 ..... 1110011", Is_CSRReg);
  ("CSRRC",  "............ ..... 011 ..... 1110011", Is_CSRReg);
  ("CSRRWI", "............ ..... 101 ..... 1110011", Is_CSRImm);
  ("CSRRSI", "............ ..... 110 ..... 1110011", Is_CSRImm);
  ("CSRRCI", "............ ..... 111 ..... 1110011", Is_CSRImm);
  ("MRET",   "0011000 00010 00000 000 00000 1110011", Is_MRET);
  ("WFI",    "0001000 00101 00000 000 00000 1110011", Is_WFI)].
Local Close Scope string_scope.
Definition table : list (string * list (Z * Z * Z) * sort) :=
  map (fun '(name, text, (n, u)) => (name, parse_row text 32 None, Loads n u)) loads ++
  map (fun '(name, text, c) => (name, parse_row text 32 None, Others c)) others.
(* The row that a word fits decides its sort. No word fits two of them. *)
Definition classify (w : Z) : sort :=
  match find (fun '(_, row, _) => fits w row) table with Some (_, _, k) => k | None => Illegal end.
(* Two rows clash if they fix some common bit differently. *)
Definition clash (r q : list (Z * Z * Z)) := existsb (fun '(hi, lo, v) => existsb (fun '(top, low, u) =>
  existsb (fun i => (0 <=? lo) && (0 <=? low) && (lo <=? i) && (i <=? hi) && (low <=? i) && (i <=? top) &&
    xorb (Z.testbit v (i - lo)) (Z.testbit u (i - low))) (map Z.of_nat (seq 0 32))) q) r.
Fixpoint apart (rows : list (string * list (Z * Z * Z) * sort)) := match rows with
  | [] => true | (_, r, _) :: rest => forallb (fun '(_, q, _) => clash r q) rest && apart rest end.
Lemma table_apart : apart table = true.
Proof. vm_compute. reflexivity. Qed.
Lemma field_bit w hi lo i : 0 <= lo <= i -> i <= hi -> Z.testbit (field w hi lo) (i - lo) = Z.testbit w i.
Proof.
  intros L H. unfold field. rewrite Z.mod_pow2_bits_low by lia. rewrite Z.div_pow2_bits by lia. f_equal. lia.
Qed.
Lemma clash_apart w r q : clash r q = true -> fits w r = true -> fits w q = true -> False.
Proof.
  unfold clash, fits. rewrite existsb_exists, !forallb_forall. intros ([[hi lo] v] & R & C) F G.
  apply existsb_exists in C as ([[top low] u] & Q & C). apply existsb_exists in C as (i & I & C).
  specialize (F _ R). specialize (G _ Q). cbv beta iota in F, G. apply Z.eqb_eq in F, G. subst.
  rewrite !Bool.andb_true_iff, !Z.leb_le in C. destruct C as [[[[[[Z0 Z1] A] B] C] D] X].
  rewrite !field_bit, Bool.xorb_nilpotent in X by lia. discriminate.
Qed.
Lemma found_once rows w name row k : apart rows = true -> In (name, row, k) rows -> fits w row = true ->
  find (fun '(_, row, _) => fits w row) rows = Some (name, row, k).
Proof.
  induction rows as [|[[m r] j] rest IH]; cbn [apart In find]; [contradiction |].
  intros [H A]%Bool.andb_true_iff [E | I] F; [injection E as -> -> ->; rewrite F; reflexivity |].
  destruct (fits w r) eqn:G; [|exact (IH A I F)]. rewrite forallb_forall in H. specialize (H _ I). cbn in H.
  destruct (clash_apart w r row H G F).
Qed.

Print Assumptions table_apart.
Print Assumptions field_bit.
Print Assumptions clash_apart.
Print Assumptions found_once.
