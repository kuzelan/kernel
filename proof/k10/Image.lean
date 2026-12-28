-- Checked after the unchanged K0.4 Image.lean and Main.lean and the shared Pages.lean.
namespace K10
open K04 Pages

-- INPUTS

-- The write to mepc at b+24 and the jump at b+32 select the case.
def normal := (bytes 0x34129073, bytes 0x00c0006f)
def drop := (bytes 0x00000013, bytes 0x00c0006f)
def early := (bytes 0x34129073, bytes 0x0040006f)
def machine (c : List Nat × List Nat) : List Nat :=
  bytes 0x30200073 ++ bytes 0x340292f3 ++ bytes 0x342022f3 ++ bytes 0x0002cc63 ++ bytes 0x341022f3 ++
  bytes 0x00428293 ++ c.1 ++ bytes 0x12300513 ++ c.2 ++ bytes 0x020042b7 ++ bytes 0x0052b023 ++
  bytes 0x340022f3 ++ bytes 0x30200073
def user : List Nat := bytes 0x02a00293 ++ bytes 0x00000073 ++ bytes 0x00000597 ++ bytes 0x0000006f
-- The two words as the linked file has them.
def word (f : File) (p : Nat) : List Nat := (List.range 4).map fun d => (f.byte (p + d)).val
def words (f : File) := (word f 4120, word f 4128)

-- Both files hold the same bytes, each at its own base.
theorem linked_exact :
    ∃ c, (c = normal ∨ c = drop ∨ c = early) ∧ words linked = c ∧ words high = c ∧
    Valid linked ∧ extract linked = some (layout first (machine c) user) ∧
    (∀ a, (extract linked).bind (fun i => lookup linked i a) = expected first (machine c) user a) ∧
    Valid high ∧ extract high = some (layout second (machine c) user) ∧
    (∀ a, (extract high).bind (fun i => lookup high i a) = expected second (machine c) user a) := by
  have s1 : extract linked = some (layout first (machine (words linked)) user) := by decide +kernel
  have s2 : extract high = some (layout second (machine (words linked)) user) := by decide +kernel
  have fits : (machine (words linked)).length ≤ 4096 ∧ 0 < user.length ∧ user.length ≤ 4096 := by decide +kernel
  exact ⟨words linked, by decide +kernel, rfl, by decide +kernel,
    (image_exact linked _ s1).1, s1, lookup_layout first _ _ linked fits s1 (by decide +kernel) (by decide +kernel),
    (image_exact high _ s2).1, s2, lookup_layout second _ _ high fits s2 (by decide +kernel) (by decide +kernel)⟩

#print axioms linked_exact

-- Diagnostic renderings only. The proof above uses neither evaluator.
#eval IO.println ("transcription linked " ++ transcription linked)
#eval IO.println ("transcription high " ++ transcription high)
#eval IO.println ("probe linked " ++ probe linked first)
#eval IO.println ("probe high " ++ probe high second)

end K10
