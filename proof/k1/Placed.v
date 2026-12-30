(* K1.8. The two linked files of the routine for slot 1. SlotFiles.v has the bytes that K0.4's extractor found. *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps.
From K09 Require Import Loads Program.
From K1 Require Import Representable Rights Masked Unlocked Packed Code Routine SlotFiles.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* The base and the bytes of each file, and a memory that has these bytes from its base on. *)
Definition linked_slots : list (Z * list Z) :=
  [(slot_linked_entry, slot_linked_bytes); (slot_high_entry, slot_high_bytes)].
Definition file_placed (mem : ram) (b : Z) (bytes : list Z) : Prop :=
  forall k x, nth_error bytes k = Some x -> mem (b + Z.of_nat k) = Z_to_bv 8 x.
Definition file_alone (b : Z) (bytes : list Z) : ram :=
  fun a => Z_to_bv 8 (if b <=? a then nth (Z.to_nat (a - b)) bytes 0 else 0).

(* The state at the start of a run: some slots with a byte and an address, zeros in the others, the arguments, and the
   enabled interrupts. The timer is due. *)
Definition slots_with (l : list (Z * Z * Z)) : vec (mword 8) 64 * vec (mword 64) 64 :=
  fold_right (fun '(i, c, v) '(cs, vs) => (vec_update_dec cs i (Z_to_bv 8 c), vec_update_dec vs i (Z_to_bv 64 v)))
    (vector_init 64 (Z_to_bv 8 0), vector_init 64 (Z_to_bv 64 0)) l.
Definition run_start (b : Z) (l : list (Z * Z * Z)) (byte value enabled : Z) : regstate :=
  updated [put_reg PC (Z_to_bv 64 b); put_reg x10 (Z_to_bv 64 value); put_reg x11 (Z_to_bv 64 byte);
    put_reg x1 (Z_to_bv 64 (b + 256)); put_reg pmpcfg_n (fst (slots_with l)); put_reg pmpaddr_n (snd (slots_with l));
    put_reg mie (Z_to_bv 64 enabled)] (witness_regs false false).
Definition slot_contents (s : regstate) (i : Z) : Z * Z := (bv_unsigned (slot_byte s i), bv_unsigned (slot_value s i)).
(* The PC after the calls as an offset, the byte and the address of slots 0 to 2, and those of slot 1 in order, each
   time a call has changed them. *)
Fixpoint slot_run (mem : ram) (b index : Z) (s : regstate) (count : nat) (trail : list (Z * Z)) :=
  match count with
  | O => Some (bv_unsigned (register_lookup PC s) - b, map (slot_contents s) [0; 1; 2], rev trail)
  | S rest => match serve_run mem s (try_step index false), trail with
    | Some (_, t, _), last :: _ => let now := slot_contents t 1 in
        slot_run mem b (index + 1) t rest
          (if (fst now =? fst last) && (snd now =? snd last) then trail else now :: trail)
    | _, _ => None end
  end.
Definition file_run '(b, bytes) '(l, byte, value, enabled) :=
  let s := run_start b l byte value enabled in slot_run (file_alone b bytes) b 0 s 12 [slot_contents s 1].

(* The eight runs of the specification. *)
Definition busy_slots := [(0, 0x1d, 0x200005ff); (1, 0x19, 0x20000000); (2, 0x19, 0x20000bff)].
Definition asked_page := 0x200001ff.
Definition run_cases := [
  (busy_slots, 0x1b, asked_page, 0); (busy_slots, 0, 0, 0); ([], 0x1d, asked_page, 0x80); ([(1, 0x80, 0)], 0x1b, 0, 0);
  ([], 0x1b, 2 ^ 54, 0); ([(1, 0, 5); (2, 0x89, 7)], 0x1b, asked_page, 0); (busy_slots, 0x1b1b, asked_page, 0);
  ([(0, 0x20, 0); (2, 0x5b, 0)], 0x1b, asked_page, 0)].
Definition run_answers := [
  Some (256, [(0x1d, 0x200005ff); (0x1b, asked_page); (0x19, 0x20000bff)],
    [(0x19, 0x20000000); (0, 0x20000000); (0, asked_page); (0x1b, asked_page)]);
  Some (256, [(0x1d, 0x200005ff); (0, 0); (0x19, 0x20000bff)], [(0x19, 0x20000000); (0, 0x20000000); (0, 0)]);
  Some (256, [(0, 0); (0x1d, asked_page); (0, 0)], [(0, 0); (0, asked_page); (0x1d, asked_page)]);
  Some (48, [(0, 0); (0x80, 0); (0, 0)], [(0x80, 0)]);
  Some (48, [(0, 0); (0x1b, 0); (0, 0)], [(0, 0); (0x1b, 0)]);
  Some (48, [(0, 0); (0x1b, 5); (0x89, 7)], [(0, 5); (0x1b, 5)]);
  Some (48, [(0x1d, 0x200005ff); (0x1b, asked_page); (0x1b, 0x20000bff)],
    [(0x19, 0x20000000); (0, 0x20000000); (0, asked_page); (0x1b, asked_page)]);
  Some (256, [(0, 0); (0x1b, asked_page); (0x1b, 0)], [(0, 0); (0, asked_page); (0x1b, asked_page)])].
Theorem runs_answers : map (fun f => map (file_run f) run_cases) linked_slots = [run_answers; run_answers].
Proof. vm_compute. reflexivity. Qed.

(* Both files hold the routine for slot 1, whatever else the memory holds. *)
Theorem linked_words : slot_linked_bytes = slot_high_bytes /\
  forall b bytes mem, In (b, bytes) linked_slots -> file_placed mem b bytes -> Code_at mem b 1.
Proof.
  split; [reflexivity |]. intros b bytes mem F P.
  assert (slot_base b /\ bytes = slot_linked_bytes) as [B ->].
  { destruct F as [F | [F | []]]; injection F as <- <-; repeat split; discriminate. }
  split; [exact B |]. intros k w inst N.
  (* Each of the 13 words is made of four bytes of the file. *)
  assert (E : forall o, (o < 52)%nat -> mem (b + Z.of_nat o) = Z_to_bv 8 (nth o slot_linked_bytes 0))
    by (intros o O; apply P, nth_error_nth'; exact O).
  assert (k < 13)%nat as K by (change 13%nat with (length (slot_code 1)); apply nth_error_Some; congruence).
  unfold read_le32. replace (b + 4 * Z.of_nat k) with (b + Z.of_nat (4 * k)) by lia.
  replace (b + Z.of_nat (4 * k) + 1) with (b + Z.of_nat (4 * k + 1)) by lia.
  replace (b + Z.of_nat (4 * k) + 2) with (b + Z.of_nat (4 * k + 2)) by lia.
  replace (b + Z.of_nat (4 * k) + 3) with (b + Z.of_nat (4 * k + 3)) by lia.
  rewrite !E by lia. clear - N K.
  repeat (destruct k as [| k]; [injection N as <- _; vm_compute; reflexivity |]). exfalso. revert K. clear. lia.
Qed.
Lemma alone_placed b bytes : file_placed (file_alone b bytes) b bytes.
Proof.
  intros k x N. unfold file_alone. rewrite (proj2 (Z.leb_le _ _)) by lia.
  replace (Z.to_nat (b + Z.of_nat k - b)) with k by lia. rewrite (nth_error_nth _ _ 0 N). reflexivity.
Qed.

(* The first run meets the entry conditions, at both bases. *)
Theorem change_asked b bytes : In (b, bytes) linked_slots ->
  Asked (file_alone b bytes) (run_start b busy_slots 0x1b asked_page 0) b 1 (Z_to_bv 8 0x1b) (Z_to_bv 64 asked_page)
    (b + 256).
Proof.
  intros F. pose proof (proj2 linked_words b bytes _ F (alone_placed b bytes)) as C.
  constructor; [split; [discriminate | reflexivity] | exact C | | split; [reflexivity |] | split; reflexivity | | |
    discriminate |].
  - constructor; first [reflexivity | apply bv_eq; reflexivity].
  - vm_compute. reflexivity.
  - clear C. destruct F as [F | [F | []]]; injection F as <- <-; repeat split; discriminate.
  - intros i I. change sys_pmp_count with 16 in I. each_slot i I; reflexivity.
  - intros j J N. assert (E : j = 0 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7)
      by (change (1 mod 8) with 1 in N; lia).
    repeat destruct E as [-> | E]; [.. | subst j]; vm_compute; f_equal; apply bv_eq; reflexivity.
Qed.

Print Assumptions runs_answers.
Print Assumptions linked_words.
Print Assumptions alone_placed.
Print Assumptions change_asked.
