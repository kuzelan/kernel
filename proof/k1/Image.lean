-- K1.8. Checked after the unchanged K0.4 Image.lean and Main.lean and K0.9's Pages.lean.
namespace K1
open K04 Pages

-- INPUTS

-- One segment that a processor may read and execute, with all of its bytes in the file.
def layout (b offset : Nat) (code : List Nat) : Image := ⟨b, [⟨5, offset, b, code.length, code.length, 4096⟩]⟩
def expected (b offset : Nat) (code : List Nat) (a : Nat) : Option Cell :=
  if b ≤ a ∧ a < b + code.length then some ⟨code.getD (a-b) 0, 5, some (offset + (a-b))⟩ else none

theorem lookup_layout (b offset : Nat) (code : List Nat) (f : File)
    (shape : extract f = some (layout b offset code)) (same : payload f offset code = true) (a : Nat) :
    (extract f).bind (fun i => lookup f i a) = expected b offset code a := by
  have size : offset + code.length ≤ f.size := by
    have h := image_exact f (layout b offset code) shape
    have count : 0 < K04.count f := by rw [← h.2.2.1]; exact Nat.lt_succ_self 0
    have bound := source_bound h.1 count
    rw [← Option.some.inj (h.2.2.2.1 0 count)] at bound
    exact bound
  simp only [payload, List.all_eq_true, List.mem_range, beq_iff_eq] at same
  rw [shape, Option.bind_some]
  simp only [lookup, layout, List.find?_cons, List.find?_nil, contains]
  by_cases inside : b ≤ a ∧ a < b + code.length
  · have d : a-b < code.length := by omega
    have p : offset + (a-b) < f.size := by omega
    simp [expected, inside, readCell, d, p, same _ d]
  · simp [expected, inside]

-- The 52 bytes at the offset of the segment. Rocq says which instructions they are.
def code (f : File) (offset : Nat) : List Nat := (List.range 52).map fun d => (f.byte (offset + d)).val

-- Both files hold the same bytes, each at its own base, and nothing else.
theorem linked_exact :
    code linked 4096 = code high 4044 ∧
    Valid linked ∧ extract linked = some (layout 0x80000000 4096 (code linked 4096)) ∧
    (∀ a, (extract linked).bind (fun i => lookup linked i a) = expected 0x80000000 4096 (code linked 4096) a) ∧
    Valid high ∧ extract high = some (layout 0x87dfffcc 4044 (code high 4044)) ∧
    (∀ a, (extract high).bind (fun i => lookup high i a) = expected 0x87dfffcc 4044 (code high 4044) a) := by
  have s1 : extract linked = some (layout 0x80000000 4096 (code linked 4096)) := by decide +kernel
  have s2 : extract high = some (layout 0x87dfffcc 4044 (code high 4044)) := by decide +kernel
  exact ⟨by decide +kernel,
    (image_exact linked _ s1).1, s1, lookup_layout _ _ _ linked s1 (by decide +kernel),
    (image_exact high _ s2).1, s2, lookup_layout _ _ _ high s2 (by decide +kernel)⟩

#print axioms lookup_layout
#print axioms linked_exact

-- Diagnostic renderings only. The proof above uses neither evaluator.
#eval IO.println ("transcription linked " ++ transcription linked)
#eval IO.println ("transcription high " ++ transcription high)
#eval IO.println ("probe linked " ++ report linked ((List.range 54).map (0x7fffffff + ·)))
#eval IO.println ("probe high " ++ report high ((List.range 54).map (0x87dfffcb + ·)))

end K1
