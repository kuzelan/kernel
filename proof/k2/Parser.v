(* K2.2. Read the manifest at fixed offsets. *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base bitvector.definitions.
From K11 Require Import Shared.
From K2 Require Import Outline.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope list_scope.

(* Eight bytes, lowest first. *)
Definition manifest_word (l : ByteString) (i : N) : N :=
  fold_right (fun b n => Z.to_N (bv_unsigned b) + 256 * n) 0 (firstn 8 (skipn (N.to_nat (8 * i)) l)).

Definition manifest_constants : list (N * N) :=
  [(0, 0x014e414c455a554b); (1, 448); (2, 3); (3, 0); (4, 1); (5, 2); (6, 2);
   (7, 0); (8, 2); (9, 1); (10, 2); (11, 0x3028000000); (12, 0x18140000000); (13, 0xc0a01200000)].

Definition manifest_slot (n : N) : option ScheduleSlot :=
  match n with 0 => Some SlotA | 1 => Some ServeA | 2 => Some SlotB | 3 => Some ServeB | _ => None end.

Definition parse_manifest (l : ByteString) : option Outline :=
  let w := manifest_word l in
  if Nat.eqb (length l) 448 && forallb (fun '(i, v) => w i =? v) manifest_constants then
    match manifest_slot (w 45) with
    | None => None
    | Some s => Some
        {| outline_revision := w 14;
           outline_layout :=
             {| boot_at := extent (w 15) (w 16); text_at := extent (w 17) (w 18);
                fixed_at := extent (w 19) (w 20); state_at := extent (w 21) (w 22);
                stack_at := extent (w 23) (w 24); scratch_at := extent (w 25) (w 26);
                input_at := extent (w 27) (w 28); store_at := extent (w 29) (w 30);
                grants_at := extent (w 31) (w 32);
                code_a_at := extent (w 33) (w 34); code_b_at := extent (w 35) (w 36);
                code_s_at := extent (w 37) (w 38); data_a_at := extent (w 39) (w 40);
                data_b_at := extent (w 41) (w 42); data_s_at := extent (w 43) (w 44) |};
           outline_first := s;
           outline_slots := {| ticks_a := w 46; ticks_serve_a := w 47; ticks_b := w 48; ticks_serve_b := w 49 |};
           outline_clients := per_client (client_outline (w 50) (w 51) (w 52)) (client_outline (w 53) (w 54) (w 55)) |}
    end
  else None.

(* The test strings use the words in the table, lowest byte first. *)
Definition parser_bytes (xs : list N) : ByteString :=
  flat_map (fun x =>
    map (fun k => Z_to_bv 8 (Z.of_N (N.shiftr x k))) [0; 8; 16; 24; 32; 40; 48; 56]) xs.

Definition least_string : ByteString :=
  parser_bytes
    [0x014e414c455a554b; 448; 3; 0; 1; 2; 2; 0; 2; 1; 2; 0x3028000000; 0x18140000000; 0xc0a01200000;
     1; 0x80000000; 0x1000; 0x80002000; 0x1000; 0x80004000; 0x1000; 0x80006000; 0x1000;
     0x80008000; 0x1000; 0x8000a000; 0x1000; 0x8000c000; 0x1000; 0x8000e000; 0x1000; 0x80010000; 0x1000;
     0x80012000; 8; 0x80014000; 8; 0x80016000; 0x1000;
     0x80018000; 0x1000; 0x8001a000; 0x1000; 0x8001c000; 0x1000;
     0; 64; 25; 64; 25; 4; 0; 0x80012000; 4; 0; 0x80014000].

(* The least example, two wrong lengths in word 1, two short strings and two long ones. Then a repeated subject,
   a fourth subject, a third route, two wrong routes, two wrong requests for access and an unknown first slot. *)
Theorem parser_answers :
  let l := least_string in
  let change_word i v := let j := N.to_nat (8 * i) in firstn j l ++ parser_bytes [v] ++ skipn (j + 8) l in
  map (fun b => match parse_manifest b with Some _ => true | None => false end)
    [l; change_word 1 440; change_word 1 456;
     firstn 440 l; firstn 447 l; l ++ [Z_to_bv 8 0]; l ++ parser_bytes [0];
     change_word 5 1;
     parser_bytes [0x014e414c455a554b; 456; 4; 0; 1; 2; 3] ++ skipn (6 * 8) l;
     parser_bytes [0x014e414c455a554b; 464; 3; 0; 1; 2; 3; 0; 2; 1; 2; 0; 1] ++ skipn (11 * 8) l;
     change_word 9 0; change_word 10 0;
     change_word 11 (0x3028000000 + 2 ^ 21); change_word 11 (0x3028000000 + 2 ^ 63); change_word 45 4] =
  [true; false; false; false; false; false; false; false; false; false; false; false; false; false; false].
Proof. vm_compute. reflexivity. Qed.

Theorem least_parsed :
  parse_manifest least_string = Some
    {| outline_revision := 1;
       outline_layout :=
         {| boot_at := extent 0x80000000 0x1000; text_at := extent 0x80002000 0x1000;
            fixed_at := extent 0x80004000 0x1000; state_at := extent 0x80006000 0x1000;
            stack_at := extent 0x80008000 0x1000; scratch_at := extent 0x8000a000 0x1000;
            input_at := extent 0x8000c000 0x1000; store_at := extent 0x8000e000 0x1000;
            grants_at := extent 0x80010000 0x1000;
            code_a_at := extent 0x80012000 8; code_b_at := extent 0x80014000 8;
            code_s_at := extent 0x80016000 0x1000; data_a_at := extent 0x80018000 0x1000;
            data_b_at := extent 0x8001a000 0x1000; data_s_at := extent 0x8001c000 0x1000 |};
       outline_first := SlotA;
       outline_slots := {| ticks_a := 64; ticks_serve_a := 25; ticks_b := 64; ticks_serve_b := 25 |};
       outline_clients := per_client (client_outline 4 0 0x80012000) (client_outline 4 0 0x80014000) |}.
Proof. reflexivity. Qed.

(* Word 45, the first slot, takes its four values. Each other word after the constants holds its own number. So every
   field shows which word it comes from, also where the examples have equal numbers. *)
Theorem numbered_parsed :
  map (fun n => parse_manifest (firstn 112 least_string ++ parser_bytes
    [14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31; 32; 33; 34; 35; 36; 37; 38; 39; 40;
     41; 42; 43; 44; n; 46; 47; 48; 49; 50; 51; 52; 53; 54; 55])) [0; 1; 2; 3] =
  map (fun s => Some
    {| outline_revision := 14;
       outline_layout :=
         {| boot_at := extent 15 16; text_at := extent 17 18; fixed_at := extent 19 20; state_at := extent 21 22;
            stack_at := extent 23 24; scratch_at := extent 25 26; input_at := extent 27 28; store_at := extent 29 30;
            grants_at := extent 31 32; code_a_at := extent 33 34; code_b_at := extent 35 36;
            code_s_at := extent 37 38; data_a_at := extent 39 40; data_b_at := extent 41 42;
            data_s_at := extent 43 44 |};
       outline_first := s;
       outline_slots := {| ticks_a := 46; ticks_serve_a := 47; ticks_b := 48; ticks_serve_b := 49 |};
       outline_clients := per_client (client_outline 50 51 52) (client_outline 53 54 55) |})
    [SlotA; ServeA; SlotB; ServeB].
Proof. reflexivity. Qed.

(* Every word that is read is below 2^64, also one that reaches past the end. *)
Lemma manifest_word_bound l i : manifest_word l i < 2 ^ 64.
Proof.
  unfold manifest_word. change (2 ^ 64) with (256 ^ N.of_nat 8).
  generalize (skipn (N.to_nat (8 * i)) l). generalize 8%nat.
  induction n as [|n IH]; intros bs; [reflexivity |].
  rewrite Nat2N.inj_succ, N.pow_succ_r'. destruct bs as [|b bs]; cbn [firstn fold_right].
  - specialize (IH []). lia.
  - specialize (IH bs). pose proof (bv_unsigned_in_range _ b) as R. change (bv_modulus 8) with 256%Z in R. lia.
Qed.

Lemma parsed_bounds l m : parse_manifest l = Some m -> length l = 448%nat /\ Fitting m.
Proof.
  unfold parse_manifest. cbv zeta. destruct (_ && _) eqn:H; [|discriminate].
  destruct (manifest_slot _) as [s|]; [|discriminate]. intros [= <-].
  apply andb_true_iff in H as [L _]. split; [apply Nat.eqb_eq; exact L |].
  unfold Fitting. split; [apply manifest_word_bound |]. split; [|split].
  - intros [| | | | | | | | |[]|[]]; split; apply manifest_word_bound.
  - intros []; apply manifest_word_bound.
  - intros []; repeat split; apply manifest_word_bound.
Qed.

Print Assumptions parser_answers.
Print Assumptions least_parsed.
Print Assumptions numbered_parsed.
Print Assumptions manifest_word_bound.
Print Assumptions parsed_bounds.
