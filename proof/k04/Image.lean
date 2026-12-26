import Init

/-! K0.4. Host-side load view of a finite byte string. All positions, lengths
and sums are natural numbers. The function outside [0, size) is arbitrary.
There is no loader, memory state or instruction semantics here. -/

namespace K04

structure File where
  size : Nat
  byte : Nat → Fin 256

structure Segment where
  flags : Nat
  offset : Nat
  addr : Nat
  filesz : Nat
  memsz : Nat
  align : Nat
  deriving DecidableEq, Repr

structure Image where
  entry : Nat
  segments : List Segment
  deriving DecidableEq, Repr

structure Cell where
  value : Nat
  flags : Nat
  source : Option Nat
  deriving DecidableEq, Repr

/-! Specification. The sum adds the term at index n last. The header and
table bounds below require complete records before any field has authority. -/

def field (f : File) (p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => field f p n + (f.byte (p + n)).val * 256 ^ n

def count (f : File) := field f 56 2

def declaration (f : File) (i : Nat) : Segment :=
  let p := 64 + 56 * i
  { flags := field f (p + 4) 4
    offset := field f (p + 8) 8
    addr := field f (p + 16) 8
    filesz := field f (p + 32) 8
    memsz := field f (p + 40) 8
    align := field f (p + 48) 8 }

def Header (f : File) : Prop :=
  64 + 56 * count f ≤ f.size ∧
  (f.byte 0).val = 0x7f ∧ (f.byte 1).val = 0x45 ∧
  (f.byte 2).val = 0x4c ∧ (f.byte 3).val = 0x46 ∧
  (f.byte 4).val = 2 ∧ (f.byte 5).val = 1 ∧ (f.byte 6).val = 1 ∧
  (∀ j < 9, (f.byte (7 + j)).val = 0) ∧
  field f 16 2 = 2 ∧ field f 18 2 = 243 ∧ field f 20 4 = 1 ∧
  field f 32 8 = 64 ∧ field f 48 4 = 0 ∧
  field f 52 2 = 64 ∧ field f 54 2 = 56 ∧
  1 ≤ count f ∧ count f ≤ 64

def Record (f : File) (i : Nat) : Prop :=
  let p := 64 + 56 * i
  let s := declaration f i
  s.offset + s.filesz ≤ f.size ∧
  field f p 4 = 1 ∧
  (s.flags = 4 ∨ s.flags = 5 ∨ s.flags = 6) ∧
  field f (p + 24) 8 = s.addr ∧
  (s.align = 0 ∨ ∃ k < 64, s.align = 2 ^ k) ∧
  (1 < s.align → s.offset % s.align = s.addr % s.align) ∧
  s.offset % 4096 = s.addr % 4096 ∧
  s.filesz ≤ s.memsz ∧ 0 < s.memsz ∧
  0x80000000 ≤ s.addr ∧ s.addr + s.memsz ≤ 0x87e00000

def Ordered (f : File) : Prop :=
  ∀ j < count f, ∀ i < j,
    (declaration f i).addr + (declaration f i).memsz ≤ (declaration f j).addr

def Entry (f : File) : Prop :=
  let e := field f 24 8
  e % 4 = 0 ∧ ∃ i < count f,
    let s := declaration f i
    s.flags = 5 ∧ s.addr ≤ e ∧ e + 4 ≤ s.addr + s.filesz

def Valid (f : File) : Prop :=
  (64 ≤ f.size ∧ f.size ≤ 2 ^ 27) ∧ Header f ∧
  (∀ i < count f, Record f i) ∧ Ordered f ∧ Entry f

def Covers (f : File) (i a : Nat) : Prop :=
  i < count f ∧ ∃ d, a = (declaration f i).addr + d ∧ d < (declaration f i).memsz

def Describes (f : File) (s : Segment) (d : Nat) (c : Cell) : Prop :=
  (d < s.filesz ∧ s.offset + d < f.size ∧
    c = ⟨(f.byte (s.offset + d)).val, s.flags, some (s.offset + d)⟩) ∨
  (s.filesz ≤ d ∧ c = ⟨0, s.flags, none⟩)

/-! Executable traversal. Check the envelope before reading header fields,
then the whole table before following any index. Decode low byte first. -/

def readLE (f : File) (p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (f.byte p).val + 256 * readLE f (p + 1) n

def parse (f : File) (i : Nat) : Segment :=
  let p := 64 + i * 56
  ⟨readLE f (p + 4) 4, readLE f (p + 8) 8, readLE f (p + 16) 8,
   readLE f (p + 32) 8, readLE f (p + 40) 8, readLE f (p + 48) 8⟩

def checkHeader (f : File) : Bool :=
  let n := readLE f 56 2
  decide (64 + 56 * n ≤ f.size) &&
  decide ((f.byte 0).val = 127 ∧ (f.byte 1).val = 69 ∧
    (f.byte 2).val = 76 ∧ (f.byte 3).val = 70 ∧
    (f.byte 4).val = 2 ∧ (f.byte 5).val = 1 ∧ (f.byte 6).val = 1) &&
  (List.range 9).all (fun j => (f.byte (7 + j)).val == 0) &&
  decide (readLE f 16 2 = 2 ∧ readLE f 18 2 = 0xf3 ∧ readLE f 20 4 = 1 ∧
    readLE f 32 8 = 64 ∧ readLE f 48 4 = 0 ∧ readLE f 52 2 = 64 ∧
    readLE f 54 2 = 56 ∧ 1 ≤ n ∧ n ≤ 64)

def checkRecord (f : File) (i : Nat) : Bool :=
  let p := 64 + i * 56
  let s := parse f i
  decide (s.offset + s.filesz ≤ f.size ∧ readLE f p 4 = 1 ∧ 4 ≤ s.flags ∧ s.flags ≤ 6 ∧
    readLE f (p + 24) 8 = s.addr) &&
  (s.align == 0 || (List.range 64).any (fun k => s.align == 2 ^ k)) &&
  decide ((1 < s.align → s.offset % s.align = s.addr % s.align) ∧
    s.offset % 4096 = s.addr % 4096 ∧
    s.filesz ≤ s.memsz ∧ 0 < s.memsz ∧
    0x80000000 ≤ s.addr ∧ s.addr + s.memsz ≤ 0x87e00000)

def checkTable (f : File) : Bool :=
  let indices := List.range (readLE f 56 2)
  let e := readLE f 24 8
  indices.all (checkRecord f) &&
  indices.all (fun j => (List.range j).all (fun i =>
    let s := parse f i
    decide (s.addr + s.memsz ≤ (parse f j).addr))) &&
  decide (e % 4 = 0) &&
  indices.any (fun i =>
    let s := parse f i
    decide (s.flags = 5 ∧ s.addr ≤ e ∧ e + 4 ≤ s.addr + s.filesz))

def extract (f : File) : Option Image :=
  if decide (64 ≤ f.size ∧ f.size ≤ 134217728) && checkHeader f && checkTable f then
    some ⟨readLE f 24 8, (List.range (readLE f 56 2)).map (parse f)⟩
  else none

def contains (a : Nat) (s : Segment) : Bool :=
  decide (s.addr ≤ a ∧ a < s.addr + s.memsz)

def readCell (f : File) (a : Nat) (s : Segment) : Option Cell :=
  let d := a - s.addr
  if d < s.filesz then
    let p := s.offset + d
    if p < f.size then some ⟨(f.byte p).val, s.flags, some p⟩ else none
  else some ⟨0, s.flags, none⟩

def lookup (f : File) (img : Image) (a : Nat) : Option Cell :=
  (img.segments.find? (contains a)).bind (readCell f a)

/-! Refinement of the decoder and checks. -/

theorem field_step (f : File) (p n : Nat) :
    field f p (n + 1) = (f.byte p).val + 256 * field f (p + 1) n := by
  induction n with
  | zero => simp [field]
  | succ n ih =>
    rw [field, ih, show field f (p + 1) (n + 1) = _ by rw [field], Nat.mul_add, Nat.add_assoc,
      show p + 1 + n = p + (n + 1) by omega, Nat.pow_succ]
    rw [Nat.mul_comm 256 (_ * _), Nat.mul_assoc]

theorem readLE_exact (f : File) (p n : Nat) : readLE f p n = field f p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [readLE, ih, field_step]

theorem parse_exact (f : File) (i : Nat) : parse f i = declaration f i := by
  simp only [parse, declaration, readLE_exact, Nat.mul_comm i 56]

theorem header_exact (f : File) : checkHeader f = true ↔ Header f := by
  simp only [checkHeader, Header, count, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, beq_iff_eq, readLE_exact, and_assoc]

theorem flags_exact (p : Nat) : (4 ≤ p ∧ p ≤ 6) ↔ (p = 4 ∨ p = 5 ∨ p = 6) := by
  constructor
  · rintro ⟨lo, hi⟩
    by_cases four : p = 4
    · exact Or.inl four
    by_cases five : p = 5
    · exact Or.inr (Or.inl five)
    exact Or.inr (Or.inr (by omega))
  · rintro (rfl | rfl | rfl) <;> decide

theorem record_exact (f : File) (i : Nat) : checkRecord f i = true ↔ Record f i := by
  simp only [checkRecord, Record, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true, List.mem_range, beq_iff_eq, readLE_exact, parse_exact,
    Nat.mul_comm i 56, ← flags_exact, and_assoc]

theorem table_exact (f : File) :
    checkTable f = true ↔ (∀ i < count f, Record f i) ∧ Ordered f ∧ Entry f := by
  simp only [checkTable, Ordered, Entry, count, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, List.mem_range, record_exact, readLE_exact,
    parse_exact, and_assoc]

theorem extract_some_iff (f : File) (img : Image) :
    extract f = some img ↔ Valid f ∧
      (⟨field f 24 8, (List.range (count f)).map (declaration f)⟩ : Image) = img := by
  unfold extract
  have h : (decide (64 ≤ f.size ∧ f.size ≤ 134217728) && checkHeader f &&
      checkTable f) = true ↔ Valid f := by
    simp only [Valid, Bool.and_eq_true, decide_eq_true_eq, header_exact, table_exact,
      and_assoc]
  split
  · rename_i ok
    simp only [h.mp ok, true_and, Option.some.injEq, readLE_exact, count,
      show parse f = declaration f from funext (parse_exact f)]
  · rename_i bad
    simp [mt h.mpr bad]

theorem accept_exact (f : File) : (∃ img, extract f = some img) ↔ Valid f := by
  simp only [extract_some_iff, exists_and_left, exists_eq', and_true]

theorem reject_exact (f : File) : extract f = none ↔ ¬ Valid f := by
  rw [← accept_exact]
  cases extract f <;> simp

theorem header_truncated (f : File) (h : f.size < 64) : extract f = none :=
  (reject_exact f).mpr fun v => Nat.not_le_of_gt h v.1.1

theorem table_truncated (f : File) (h : f.size < 64 + 56 * count f) : extract f = none :=
  (reject_exact f).mpr fun v => Nat.not_le_of_gt h v.2.1.1

theorem source_bound {f : File} (v : Valid f) {i : Nat} (hi : i < count f) :
    (declaration f i).offset + (declaration f i).filesz ≤ f.size :=
  (v.2.2.1 i hi).1

theorem offset_rejected (f : File) (i : Nat) (hi : i < count f)
    (h : f.size < (declaration f i).offset + (declaration f i).filesz) :
    extract f = none :=
  (reject_exact f).mpr fun v => Nat.not_le_of_gt h (source_bound v hi)

theorem unique_index {f : File} (v : Valid f) {i j a : Nat}
    (hi : Covers f i a) (hj : Covers f j a) : i = j := by
  obtain ⟨iBound, d, da, dd⟩ := hi
  obtain ⟨jBound, e, ea, ee⟩ := hj
  have order := v.2.2.2.1
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · have := order j jBound i lt
    omega
  · exact eq
  · have := order i iBound j gt
    omega

theorem overlap_rejected (f : File) (i j a : Nat) (ne : i ≠ j)
    (hi : Covers f i a) (hj : Covers f j a) : extract f = none :=
  (reject_exact f).mpr fun v => ne (unique_index v hi hj)

/-! From indexed declarations to sparse cells. A first-match search is
unambiguous because distinct declarations cannot cover the same address. -/

theorem found_cover {f : File} {img : Image} (ok : extract f = some img)
    {s : Segment} {a : Nat} (found : img.segments.find? (contains a) = some s) :
    ∃ i, Covers f i a ∧ declaration f i = s := by
  obtain ⟨_, rfl⟩ := (extract_some_iff f img).mp ok
  have member := List.mem_of_find?_eq_some found
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
  have hit := List.find?_some found
  simp only [contains, decide_eq_true_eq] at hit
  refine ⟨i, ⟨List.mem_range.mp hi, a - (declaration f i).addr, ?_, ?_⟩, rfl⟩ <;> omega

theorem find_cover {f : File} {img : Image} (ok : extract f = some img)
    {i a : Nat} (hi : Covers f i a) :
    img.segments.find? (contains a) = some (declaration f i) := by
  cases found : img.segments.find? (contains a) with
  | none =>
    have member : declaration f i ∈ img.segments := by
      rw [← ((extract_some_iff f img).mp ok).2]
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi.1, rfl⟩
    apply False.elim
    apply List.find?_eq_none.mp found _ member
    obtain ⟨_, d, da, dd⟩ := hi
    unfold contains
    exact decide_eq_true ⟨by omega, by omega⟩
  | some s =>
    obtain ⟨j, hj, rfl⟩ := found_cover ok found
    rw [unique_index ((extract_some_iff f img).mp ok).1 hj hi]

theorem cell_exact {f : File} (v : Valid f) {i : Nat} (hi : i < count f)
    (d : Nat) (c : Cell) :
    readCell f ((declaration f i).addr + d) (declaration f i) = some c ↔
      Describes f (declaration f i) d c := by
  have bound := source_bound v hi
  by_cases file : d < (declaration f i).filesz
  · have inside : (declaration f i).offset + d < f.size := by omega
    simp [readCell, Describes, file, inside, Nat.not_le.mpr file, eq_comm]
  · simp [readCell, Describes, file, Nat.le_of_not_gt file, eq_comm]

theorem lookup_exact {f : File} {img : Image} (ok : extract f = some img)
    (a : Nat) (c : Cell) :
    lookup f img a = some c ↔
      ∃ i d, i < count f ∧ a = (declaration f i).addr + d ∧ d < (declaration f i).memsz ∧
        Describes f (declaration f i) d c := by
  have v := ((extract_some_iff f img).mp ok).1
  unfold lookup
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨s, found, read⟩
    obtain ⟨i, ⟨hi, d, rfl, dd⟩, rfl⟩ := found_cover ok found
    exact ⟨i, d, hi, rfl, dd, (cell_exact v hi d c).mp read⟩
  · rintro ⟨i, d, hi, rfl, dd, desc⟩
    exact ⟨declaration f i, find_cover ok (i := i) ⟨hi, d, rfl, dd⟩,
      (cell_exact v hi d c).mpr desc⟩

theorem lookup_present {f : File} {img : Image} (ok : extract f = some img)
    (a : Nat) : (∃ c, lookup f img a = some c) ↔ ∃ i, Covers f i a := by
  constructor
  · rintro ⟨c, h⟩
    obtain ⟨i, d, hi, da, dd, _⟩ := (lookup_exact ok a c).mp h
    exact ⟨i, hi, d, da, dd⟩
  · rintro ⟨i, hi, d, rfl, dd⟩
    have witness : ∃ c, Describes f (declaration f i) d c := by
      have bound := source_bound ((extract_some_iff f img).mp ok).1 hi
      by_cases file : d < (declaration f i).filesz
      · exact ⟨_, Or.inl ⟨file, by omega, rfl⟩⟩
      · exact ⟨_, Or.inr ⟨Nat.le_of_not_gt file, rfl⟩⟩
    obtain ⟨c, desc⟩ := witness
    exact ⟨c, (lookup_exact ok _ c).mpr ⟨i, d, hi, rfl, dd, desc⟩⟩

theorem lookup_absent {f : File} {img : Image} (ok : extract f = some img)
    (a : Nat) : lookup f img a = none ↔ ¬ ∃ i, Covers f i a := by
  rw [← lookup_present ok]
  cases lookup f img a <;> simp

theorem image_exact (f : File) (img : Image) (ok : extract f = some img) :
    Valid f ∧ img.entry = field f 24 8 ∧ img.segments.length = count f ∧
    (∀ i < count f, img.segments[i]? = some (declaration f i)) ∧
    ∀ a, (∀ c, lookup f img a = some c ↔
      ∃ i d, i < count f ∧ a = (declaration f i).addr + d ∧ d < (declaration f i).memsz ∧
        Describes f (declaration f i) d c) ∧
      ((∃ c, lookup f img a = some c) ↔ ∃ i, Covers f i a) ∧
      (lookup f img a = none ↔ ¬ ∃ i, Covers f i a) ∧
      (∀ i j, Covers f i a → Covers f j a → i = j) := by
  obtain ⟨v, rfl⟩ := (extract_some_iff f img).mp ok
  refine ⟨v, rfl, by simp, ?_, fun a =>
    ⟨lookup_exact ok a, lookup_present ok a, lookup_absent ok a, fun _ _ => unique_index v⟩⟩
  intro i hi
  simp [hi]

/-! The arbitrary tail of File.byte has no effect, even for malformed files. -/

theorem field_congr {f g : File} (same : ∀ p < f.size, f.byte p = g.byte p)
    (p n : Nat) (bound : p + n ≤ f.size) : field f p n = field g p n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [field, ih (by omega), same (p + n) (by omega)]

theorem declaration_congr {f g : File} (same : ∀ p < f.size, f.byte p = g.byte p)
    (i : Nat) (bound : 64 + 56 * (i + 1) ≤ f.size) :
    declaration f i = declaration g i := by
  simp (disch := omega) only [declaration, field_congr same]

theorem transfer {f g : File} (size : f.size = g.size)
    (same : ∀ p < f.size, f.byte p = g.byte p)
    {img : Image} (ok : extract f = some img) : extract g = some img := by
  obtain ⟨⟨len, hdr, records, order, entry⟩, rfl⟩ := (extract_some_iff f img).mp ok
  have header := len.1
  have table := hdr.1
  have cnt : count f = count g := field_congr same 56 2 (by omega)
  have pc := field_congr same 24 8 (by omega)
  have decl (i : Nat) (hi : i < count f) : declaration f i = declaration g i :=
    declaration_congr same i (by omega)
  apply (extract_some_iff g _).mpr
  refine ⟨⟨size ▸ len, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp +contextual (disch := omega) only [Header, same, size, field_congr same, cnt] at hdr
    exact hdr
  · intro i hi
    have old := records i (cnt.symm ▸ hi)
    simp (disch := omega) only [Record, size, field_congr same, decl] at old
    exact old
  · intro j hj i hi
    rw [← decl j (cnt.symm ▸ hj), ← decl i (by omega)]
    exact order j (cnt.symm ▸ hj) i hi
  · obtain ⟨aligned, i, hi, valid⟩ := entry
    refine ⟨pc ▸ aligned, i, cnt ▸ hi, ?_⟩
    rw [decl i hi, pc] at valid
    exact valid
  · rw [← cnt, ← pc, List.map_congr_left (l := List.range (count f))
      (f := declaration f) (g := declaration g) (fun i hi => decl i (List.mem_range.mp hi))]

theorem extract_congr {f g : File} (size : f.size = g.size)
    (same : ∀ p < f.size, f.byte p = g.byte p) : extract f = extract g := by
  cases hf : extract f with
  | some img => exact (transfer size same hf).symm
  | none =>
    cases hg : extract g with
    | none => rfl
    | some img =>
      have back := transfer size.symm (fun p hp => (same p (size.symm ▸ hp)).symm) hg
      rw [hf] at back
      contradiction

theorem lookup_congr {f g : File} (size : f.size = g.size)
    (same : ∀ p < f.size, f.byte p = g.byte p) (img : Image) (a : Nat) :
    lookup f img a = lookup g img a := by
  unfold lookup
  cases img.segments.find? (contains a) with
  | none => rfl
  | some s =>
    simp only [Option.bind_some, readCell, ← size]
    split
    · split
      · rename_i h
        rw [same _ h]
      · rfl
    · rfl

/-! Assumption report for every theorem above. -/

#print axioms field_step
#print axioms readLE_exact
#print axioms parse_exact
#print axioms header_exact
#print axioms flags_exact
#print axioms record_exact
#print axioms table_exact
#print axioms extract_some_iff
#print axioms accept_exact
#print axioms reject_exact
#print axioms header_truncated
#print axioms table_truncated
#print axioms source_bound
#print axioms offset_rejected
#print axioms unique_index
#print axioms overlap_rejected
#print axioms found_cover
#print axioms find_cover
#print axioms cell_exact
#print axioms lookup_exact
#print axioms lookup_present
#print axioms lookup_absent
#print axioms image_exact
#print axioms field_congr
#print axioms declaration_congr
#print axioms transfer
#print axioms extract_congr
#print axioms lookup_congr

end K04
