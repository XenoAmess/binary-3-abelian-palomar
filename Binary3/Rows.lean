module
public import Binary3.Formula

@[expose] public section

namespace B3

def Row (r s : ℕ) (z : ℤ) (p x q y : ℕ) : Prop :=
  slope r = s ∧ intercept r = z ∧ classes r (4*r+5) = p ∧ classes r (4*r+6) = x ∧
  classes r (4*r+5+6) = q ∧ classes r (4*r+6+6) = y

private theorem row_of_anchor {r s p x q y : ℕ} {z : ℤ} (hr : 2 ≤ r) (hs : slope r = s)
    (ha : classes r (4*r+6) = x)
    (hb : (x : ℤ) - ((4*r+6 : ℕ) : ℤ) * s - wave r (4*r+6) = z)
    (hp : x + wave r (4*r+5) + 4 = p + s + wave r (4*r+6))
    (hq : p + 6*s = q + 4) (hy : x + 6*s = y) : Row r s z p x q y := by
  have h := first_difference hr (4*r+5) le_rfl
  rw [show 4*r+5+1=4*r+6 by omega, ite_eq_left rfl,ha,hs] at h
  have g := sharp hr
  rw [hs] at g
  refine ⟨hs, ?_, by omega, ha, by omega, ?_⟩
  · unfold intercept
    rwa [ha,hs]
  · rwa [increment hr le_rfl,hs,ha]

private theorem small_slopes :
    slope 2 = 10 ∧ slope 3 = 8 ∧ slope 4 = 10 ∧ slope 5 = 8 ∧ slope 6 = 10 := by
  have e₂ : exceptional 2 := ⟨1, .inr rfl⟩
  have e₃ : ¬ exceptional 3 := by
    rintro ⟨j,h|h⟩ <;> by_cases b : j ≤ 1 <;> nlinarith
  have e₄ : exceptional 4 := ⟨2, .inl rfl⟩
  have e₅ : ¬ exceptional 5 := by
    rintro ⟨j,h|h⟩
    · by_cases b : j ≤ 2 <;> nlinarith
    · by_cases b : j ≤ 1 <;> nlinarith
  have e₆ : exceptional 6 := ⟨2, .inr rfl⟩
  simp [slope,e₂,e₃,e₄,e₅,e₆]

def PrintedRows : Prop :=
  Row 2 10 (-14) 122 128 178 188 ∧
  Row 3 8 8 152 152 196 200 ∧
  Row 4 10 (-4) 212 218 268 278 ∧
  Row 5 8 (-24) 184 184 228 232 ∧
  Row 6 10 14 310 316 366 376

theorem rows_of_anchors
    (h : classes 2 14 = 128 ∧ classes 3 18 = 152 ∧ classes 4 22 = 218 ∧
      classes 5 26 = 184 ∧ classes 6 30 = 316) : PrintedRows := by
  obtain ⟨h₂,h₃,h₄,h₅,h₆⟩ := h
  obtain ⟨s₂,s₃,s₄,s₅,s₆⟩ := small_slopes
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact row_of_anchor (by decide) s₂ h₂ (by decide) (by decide) (by decide) (by decide)
  · exact row_of_anchor (by decide) s₃ h₃ (by decide) (by decide) (by decide) (by decide)
  · exact row_of_anchor (by decide) s₄ h₄ (by decide) (by decide) (by decide) (by decide)
  · exact row_of_anchor (by decide) s₅ h₅ (by decide) (by decide) (by decide) (by decide)
  · exact row_of_anchor (by decide) s₆ h₆ (by decide) (by decide) (by decide) (by decide)
end B3
