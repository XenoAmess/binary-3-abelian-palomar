module
public import Binary3.ClassCount

@[expose] public section

/-! The two words in the introductory example. -/

namespace B3

def word000100 : List Bool := [false, false, false, true,  false, false]
def word001000 : List Bool := [false, false, true,  false, false, false]

private theorem example_candidates :
    ∀ a b c d e f : Bool,
      occ [true] [a,b,c,d,e,f] = 1 →
      occ [false,false,false] [a,b,c,d,e,f] = 1 →
      [a,b,c,d,e,f] = word000100 ∨ [a,b,c,d,e,f] = word001000 := by
  decide

theorem example_class : cls word000100 = {word000100, word001000} := by
  ext z
  change z.length = 6 ∧ Same word000100 z ↔ z = word000100 ∨ z = word001000
  constructor
  · rintro ⟨hl, hs⟩
    have ho : occ [true] z = 1 := (hs [true] (by decide) (by decide)).symm
    have hz : occ [false,false,false] z = 1 :=
      (hs [false,false,false] (by decide) (by decide)).symm
    obtain ⟨a, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl
    obtain ⟨b, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
    obtain ⟨c, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
    obtain ⟨d, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
    obtain ⟨e, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
    obtain ⟨f, t, rfl, hl6⟩ := List.length_eq_succ_iff.mp hl5
    obtain rfl := List.length_eq_zero_iff.mp hl6
    exact example_candidates a b c d e f ho hz
  · rintro (rfl | rfl)
    · exact ⟨rfl, fun _ _ _ => rfl⟩
    · exact ⟨rfl, (same_iff ⟨false, true, 2, 1, [], [0], rfl⟩
          ⟨false, true, 1, 2, [], [0], rfl⟩).mpr rfl⟩

theorem example_card : Nat.card (cls word000100) = 2 := by
  rw [example_class, Nat.card_coe_set_eq]
  exact Set.ncard_pair (by decide)

theorem example_lengths : word000100.length = 6 ∧ word001000.length = 6 :=
  ⟨rfl, rfl⟩

end B3
