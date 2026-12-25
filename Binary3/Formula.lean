module
public import Binary3.Law

@[expose] public section

namespace B3

noncomputable def intercept (r : ℕ) : ℤ :=
  (classes r (4*r+6) : ℤ) - ((4*r+6 : ℕ) : ℤ) * slope r - wave r (4*r+6)

/-- The complete affine law, including the last exceptional coefficient. -/
theorem formula {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+5 ≤ n) :
    (classes r n : ℤ) = (n : ℤ) * slope r + intercept r + wave r n +
      (if n = 4*r+5 then 4 else 0) := by
  unfold intercept
  by_cases eq : n = 4*r+5
  · subst n
    have h := first_difference hr (4*r+5) le_rfl
    rw [ite_eq_left rfl, show 4*r+5+1=4*r+6 by omega] at h
    rw [ite_eq_left rfl]
    have a : (classes r (4*r+6) : ℤ) + wave r (4*r+5) + 4 =
        (classes r (4*r+5) : ℤ) + slope r + wave r (4*r+6) := by omega
    push_cast
    linarith only [a]
  · have h : 4*r+6 ≤ n := by omega
    have a := affine hr (n:=4*r+6) le_rfl (n-(4*r+6))
    rw [Nat.add_sub_of_le h] at a
    have b : (classes r n : ℤ) + wave r (4*r+6) =
        (classes r (4*r+6) : ℤ) + ((n-(4*r+6) : ℕ) : ℤ) * slope r + wave r n := by
      exact_mod_cast a
    rw [Int.ofNat_sub h] at b
    rw [ite_eq_right eq]
    linarith only [b]

theorem constant_iff {r k c : ℕ} (hr : 2 ≤ r) :
    (∃ N, ∀ n, N ≤ n → classes r (n+k) = classes r n + c) ↔
    6 ∣ k ∧ c = k * slope r := by
  constructor
  · rintro ⟨_,h⟩
    exact exact_step hr h
  · rintro ⟨⟨j,rfl⟩,rfl⟩
    refine ⟨4*r+6, ?_⟩
    intro n hn
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, increment hr (by omega), ih]
      ring
end B3
