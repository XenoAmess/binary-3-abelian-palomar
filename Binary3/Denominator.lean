module
public import Binary3.Order

@[expose] public section

namespace B3

/-- Coefficient of degree n in (a + bz + cz² + dz³ + ez⁴ + fz⁵) times
the counting series. Trailing zero coefficients allow lower degrees. -/
noncomputable def coeff (r : ℕ) (a b c d e f : ℤ) (n : ℕ) :=
  let t (k : ℕ) : ℤ := if k ≤ n then classes r (n-k) else 0
  a*t 0 + b*t 1 + c*t 2 + d*t 3 + e*t 4 + f*t 5

theorem numerator_coeff (r n : ℕ) :
    coeff r 1 0 (-1) (-1) 0 1 n = numerator r n := by
  unfold coeff numerator
  dsimp only
  ring

/-- The only denominators of degree at most five are integer multiples
of the indicated polynomial. A rational relation can be cleared of denominators. -/
theorem denominator {r : ℕ} (hr : 2 ≤ r) (a b c d e f : ℤ) :
    (∃ M, ∀ n, M ≤ n → coeff r a b c d e f n = 0) ↔
      b = 0 ∧ c = -a ∧ d = -a ∧ e = 0 ∧ f = a := by
  constructor
  · rintro ⟨M, h⟩
    have h' : ∀ n, M+4*r+6 ≤ n →
        (f-a)*classes r n + e*classes r (n+1) + (d+a)*classes r (n+2) +
        (c+a)*classes r (n+3) + b*classes r (n+4) = (0:ℤ) := by
      intro n hn
      have u := h (n+5) (by omega)
      simp only [coeff, ite_eq_left (show 0 ≤ n+5 by omega), ite_eq_left (show 1 ≤ n+5 by omega),
        ite_eq_left (show 2 ≤ n+5 by omega), ite_eq_left (show 3 ≤ n+5 by omega),
        ite_eq_left (show 4 ≤ n+5 by omega), ite_eq_left (show 5 ≤ n+5 by omega),
        Nat.sub_zero, show n+5-1=n+4 by omega, show n+5-2=n+3 by omega,
        show n+5-3=n+2 by omega, show n+5-4=n+1 by omega, show n+5-5=n by omega] at u
      have g : (classes r (n+5) : ℤ) + classes r n =
          (classes r (n+3) : ℤ) + classes r (n+2) := by
        have := last_error hr (n:=n) (by omega)
        rw [ite_eq_right (show n ≠ 4*r+5 by omega)] at this
        omega
      linarith only [u, congrArg (fun x : ℤ => a*x) g]
    obtain ⟨h1,h2,h3,h4,h5⟩ := minimal_order hr _ _ _ _ _ _ h'
    omega
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    refine ⟨4*r+11,fun n hn => ?_⟩
    have hn' := top_coefficient hr n (by omega)
    rw [ite_eq_right (show n ≠ 4*r+10 by omega)] at hn'
    calc
      _ = f * numerator r n := by unfold coeff numerator; dsimp only; ring
      _ = 0 := by rw [hn',mul_zero]

end B3
