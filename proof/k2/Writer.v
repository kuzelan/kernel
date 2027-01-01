(* K2.1. Write the candidate's own subjects, routes and requests, even when Shape fails. If a word does not fit in
   64 bits, write nothing. *)
From Stdlib Require Import NArith ZArith List.
From stdpp Require Import base decidable list bitvector.definitions.
From K11 Require Import Shared Sample Instances.
From K2 Require Import Outline.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope list_scope.

(* Three bits per part. The first part gets the low three. *)
Definition access_word (ask : AccessKind -> Part -> bool) : N :=
  fold_right (fun p n => N.b2n (ask ReadOp p) + 2 * N.b2n (ask WriteOp p) + 4 * N.b2n (ask ExecuteOp p) + 8 * n)
    0 all_parts.
Definition shape_words (C : Candidate) : list N :=
  [N.of_nat (length (subjects C))] ++ subjects C ++
  [N.of_nat (length (routes C))] ++ flat_map (fun '(x, y) => [x; y]) (routes C) ++
  map (fun r => access_word (requested_access C r)) [RoleA; RoleB; RoleS].

Definition outline_fields (m : Outline) : list N :=
  let L := outline_layout m in
  let first := match outline_first m with SlotA => 0 | ServeA => 1 | SlotB => 2 | ServeB => 3 end in
  let client x := let a := outline_clients m x in [code_length a; data_length a; entry_address a] in
  [outline_revision m] ++ flat_map (fun p => [part_start L p; part_size L p]) all_parts ++
  [first] ++ map (slot_ticks (outline_slots m)) [SlotA; ServeA; SlotB; ServeB] ++ client ClientA ++ client ClientB.

(* KUZELAN, version 1. The length counts both initial words too. *)
Definition manifest_words (C : Candidate) : list N :=
  let fields := shape_words C ++ outline_fields (outline_of C) in
  0x014e414c455a554b :: (8 * (2 + N.of_nat (length fields))) :: fields.

Fixpoint low_bytes (k : nat) (n : N) : ByteString :=
  match k with O => [] | S j => number_byte n :: low_bytes j (n / 256) end.
(* Check every word before taking its eight bytes. *)
Definition write_words (l : list N) : ByteString :=
  if forallb (fun n => n <? 2 ^ 64) l then flat_map (low_bytes 8) l else [].
Definition write_manifest (C : Candidate) : ByteString := write_words (manifest_words C).

(* The fixed prefix for an outline. *)
Definition writer_prefix : list N :=
  [0x014e414c455a554b; 448; 3; 0; 1; 2; 2; 0; 2; 1; 2; 0x3028000000; 0x18140000000; 0xc0a01200000].
Definition outline_bytes (m : Outline) : ByteString := write_words (writer_prefix ++ outline_fields m).

(* Expected prefixes, written out independently of the candidate. The last subject has no encoding. *)
Definition writer_cases : list (Candidate * list N) :=
  let S := subjects production in let R := routes production in let A := requested_access production in
  let change s r a := candidate_with (candidate_revision production) s r a (candidate_layout production)
    (slot_lengths production) (client_programs production) (candidate_grants production) in
  [(production, writer_prefix);
   (change [0; 1; 1] R A,
    [0x014e414c455a554b; 448; 3; 0; 1; 1; 2; 0; 2; 1; 2; 0x3028000000; 0x18140000000; 0xc0a01200000]);
   (change [0; 1; 2; 3] R A,
    [0x014e414c455a554b; 456; 4; 0; 1; 2; 3; 2; 0; 2; 1; 2; 0x3028000000; 0x18140000000; 0xc0a01200000]);
   (change S (R ++ [(0, 1)]) A,
    [0x014e414c455a554b; 464; 3; 0; 1; 2; 3; 0; 2; 1; 2; 0; 1; 0x3028000000; 0x18140000000; 0xc0a01200000]);
   (change S R snooping,
    [0x014e414c455a554b; 448; 3; 0; 1; 2; 2; 0; 2; 1; 2; 0x3028200000; 0x18140000000; 0xc0a01200000]);
   (change [0; 1; 2 ^ 64 + 2] R A, [])].

(* The bytes of the words in the table, by position, lowest byte first. *)
Definition listed_bytes (ns : list N) : ByteString :=
  flat_map (fun n => map (fun i => number_byte (n / 256 ^ i)) [0; 1; 2; 3; 4; 5; 6; 7]) ns.

(* Shape, length in bytes, the fixed prefix and the candidate's own prefix. *)
Definition writer_results :=
  let starts (l : ByteString) (ns : list N) :=
    let bytes := listed_bytes ns in
    bool_decide (bytes <> [] /\ firstn (length bytes) l = bytes) in
  map (fun '(C, ns) => let l := write_manifest C in
    (bool_decide (Shape C), N.of_nat (length l), starts l writer_prefix, starts l ns)) writer_cases.

Theorem writer_answers : writer_results =
  [(true, 448, true, true); (false, 448, false, true); (false, 456, false, true);
   (false, 464, false, true); (false, 448, false, true); (false, 0, false, false)].
Proof. vm_compute. reflexivity. Qed.

(* With Shape, writing the candidate and writing its outline give the same string. *)
Lemma shaped_manifest C : Shape C -> write_manifest C = outline_bytes (outline_of C).
Proof.
  intros [S [R A]].
  assert (W : forall r, access_word (requested_access C r) = access_word (fun op p => authorised r op (object_of p))).
  { intros r. unfold access_word. generalize all_parts. intros l. induction l as [|p l IH]; [reflexivity |].
    cbn [fold_right]. rewrite !A, IH. reflexivity. }
  unfold write_manifest, manifest_words, shape_words. rewrite S, R. cbn [map]. rewrite !W. reflexivity.
Qed.

(* Every word of a fitting outline is written. *)
Lemma outline_written m : Fitting m ->
  outline_bytes m = flat_map (low_bytes 8) (writer_prefix ++ outline_fields m).
Proof.
  intros (R & L & S & P). unfold outline_bytes, write_words.
  assert (H : forallb (fun n => n <? 2 ^ 64) (writer_prefix ++ outline_fields m) = true).
  { rewrite forallb_app. apply andb_true_intro. split; [reflexivity |].
    cbn [outline_fields map flat_map all_parts app forallb].
    repeat (apply andb_true_intro; split); try reflexivity; apply N.ltb_lt;
      first [exact R | apply L | apply S | apply P | destruct (outline_first m); reflexivity]. }
  rewrite H. reflexivity.
Qed.

(* The manifest of a checked candidate has 448 bytes if the profile revision fits. *)
Theorem manifest_length T C : profile_revision T < 2 ^ 64 -> Checked T C -> length (write_manifest C) = 448%nat.
Proof.
  intros R K. rewrite (shaped_manifest C (proj1 K)), (outline_written _ (checked_fitting T C R K)). reflexivity.
Qed.

(* The size bound in Sized for Input, with this encoder. *)
Theorem input_clause T C v : profile_revision T < 2 ^ 64 -> Checked T C -> manifest_bytes T C = write_manifest C ->
  (N.of_nat (length (own_content T v C Input)) <= needed_size (kernel_footprint T) Input <->
   448 <= needed_size (kernel_footprint T) Input).
Proof.
  intros R K E. unfold own_content. cbn [content]. rewrite E, (manifest_length T C R K). reflexivity.
Qed.

(* With Shape, the string depends only on the outline. *)
Theorem contents_unseen C D : Shape C -> Shape D -> outline_of C = outline_of D ->
  write_manifest C = write_manifest D.
Proof. intros A B E. rewrite (shaped_manifest C A), (shaped_manifest D B), E. reflexivity. Qed.

Print Assumptions writer_answers.
Print Assumptions shaped_manifest.
Print Assumptions outline_written.
Print Assumptions manifest_length.
Print Assumptions input_clause.
Print Assumptions contents_unseen.
