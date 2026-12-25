module
public import Binary3.Split

@[expose] public section

namespace B3

/-- Affine formula with an anchor at any length in the stable range. -/
theorem affine {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+6 ≤ n) (k : ℕ) :
    classes r (n+k) + wave r n = classes r n + k * slope r + wave r (n+k) :=
  shift_step _ (tail_step hr) n k hn

theorem increment {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+6 ≤ n) :
    classes r (n+6) = classes r n + 6 * slope r := six_step _ (tail_step hr) n hn

theorem sharp {r : ℕ} (hr : 2 ≤ r) :
    classes r (4*r+5+6) + 4 = classes r (4*r+5) + 6 * slope r := by
  have h := first_difference hr (4*r+5) le_rfl
  rw [ite_eq_left rfl] at h
  have g := affine hr (n:=4*r+5+1) (by omega) 5
  have hw := wave_six (r:=r) le_rfl
  rw [show 4*r+5+1+5 = 4*r+5+6 by omega, hw] at g
  omega

theorem exact_step {r N k c : ℕ} (hr : 2 ≤ r)
    (h : ∀ n, N ≤ n → classes r (n+k) = classes r n + c) :
    6 ∣ k ∧ c = k * slope r := least_step hr _ (tail_step hr) h

theorem period {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    (∃ N, ∀ n, N ≤ n → classes r (n+2*k) + classes r n = 2 * classes r (n+k)) ↔ 6 ∣ k :=
  affine_period_iff hr _ (tail_step hr) k

theorem values (r : ℕ) : (exceptional r → 6*slope r = 60) ∧
    (¬ exceptional r → 6*slope r = 48) := by
  unfold slope
  split <;> simp_all

theorem last_error {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+5 ≤ n) :
    classes r (n+5) + classes r n =
    classes r (n+3) + classes r (n+2) + (if n = 4*r+5 then 4 else 0) := by
  have h := first_difference hr n hn
  have h1 := affine hr (n:=n+1) (by omega) 1
  have h2 := affine hr (n:=n+1) (by omega) 2
  have h4 := affine hr (n:=n+1) (by omega) 4
  rw [show n+1+1 = n+2 by omega] at h1
  rw [show n+1+2 = n+3 by omega] at h2
  rw [show n+1+4 = n+5 by omega] at h4
  have hw : wave r (n+5) + wave r n = wave r (n+3) + wave r (n+2) := by
    have a : (n+5-(r+4))%2 = (n+3-(r+4))%2 := by omega
    have b : (n+5-(r+5))%3 = (n+2-(r+5))%3 := by omega
    have c : (n+3-(r+5))%3 = (n-(r+5))%3 := by omega
    have d : (n+2-(r+4))%2 = (n-(r+4))%2 := by omega
    unfold wave
    rw [a,b,c,d]
    omega
  omega

/-- Coefficients of (1-z²)(1-z³) times the counting series. -/
noncomputable def numerator (r n : ℕ) : ℤ :=
  let c (k : ℕ) : ℤ := if k ≤ n then classes r (n-k) else 0
  c 0 - c 2 - c 3 + c 5

theorem top_coefficient {r : ℕ} (hr : 2 ≤ r) (n : ℕ) (hn : 4*r+10 ≤ n) :
    numerator r n = if n = 4*r+10 then 4 else 0 := by
  have h := last_error hr (n:=n-5) (by omega)
  rw [show n-5+5=n by omega,show n-5+3=n-2 by omega,show n-5+2=n-3 by omega] at h
  simp only [numerator, Nat.sub_zero, ite_eq_left (show 0 ≤ n by omega),
    ite_eq_left (show 2 ≤ n by omega), ite_eq_left (show 3 ≤ n by omega),
    ite_eq_left (show 5 ≤ n by omega)]
  split_ifs at * <;> omega

end B3
