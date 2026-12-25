module
public import Binary3.Base

@[expose] public section

/-! The periodic correction attains its maximum on exactly one residue class.
A vanishing second difference centred at that maximum forces both neighbours
to attain the maximum too. -/

namespace B3

def wave (r n : ℕ) : ℕ :=
  (if (n - (r+4)) % 2 = 0 then 2 else 0) +
  (if (n - (r+5)) % 3 = 0 then 2 else 0)

theorem wave_le (r n : ℕ) : wave r n ≤ 4 := by
  unfold wave
  split_ifs <;> decide

theorem wave_max {r n : ℕ} (hn : 4*r+5 ≤ n) :
    wave r n = 4 ↔ (n - (r+2)) % 6 = 0 := by
  have h₂ : (n - (r+4)) % 2 = (n - (r+2)) % 2 := by omega
  have h₃ : (n - (r+5)) % 3 = (n - (r+2)) % 3 := by omega
  let m := n - (r+2)
  have h₆ : m % 2 = 0 → m % 3 = 0 → m % 6 = 0 := by
    intro he ht
    apply Nat.mod_eq_zero_of_dvd
    exact ⟨m/2 - m/3, by omega⟩
  unfold wave
  rw [h₂, h₃]
  change (if m % 2 = 0 then 2 else 0) + (if m % 3 = 0 then 2 else 0) = 4 ↔ m % 6 = 0
  constructor
  · intro h
    split_ifs at h <;> first | exact h₆ (by assumption) (by assumption) | contradiction
  · intro h
    have hd := Nat.dvd_of_mod_eq_zero h
    rw [Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (show 2 ∣ 6 by decide) hd),
        Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (show 3 ∣ 6 by decide) hd)]
    rfl

theorem wave_shift {r n k : ℕ} (hn : 4*r+5 ≤ n) (hk : 6 ∣ k) :
    wave r (n+k) = wave r n := by
  unfold wave
  split_ifs <;> omega

theorem wave_six {r n : ℕ} (hn : 4*r+5 ≤ n) : wave r (n+6) = wave r n :=
  wave_shift hn (dvd_refl 6)

theorem shift_step {r : ℕ} (C : ℕ → ℕ)
    (ha : ∀ n, 4*r+6 ≤ n → C (n+1) + wave r n = C n + slope r + wave r (n+1))
    (n k : ℕ) (hn : 4*r+6 ≤ n) :
    C (n+k) + wave r n = C n + k * slope r + wave r (n+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := ha (n+k) (by omega)
    rw [Nat.succ_mul, ← Nat.add_assoc n k 1]
    omega

theorem six_step {r : ℕ} (C : ℕ → ℕ)
    (ha : ∀ n, 4*r+6 ≤ n → C (n+1) + wave r n = C n + slope r + wave r (n+1))
    (n : ℕ) (hn : 4*r+6 ≤ n) : C (n+6) = C n + 6 * slope r := by
  have hs := shift_step C ha n 6 hn
  rw [wave_six (by omega)] at hs
  omega

/-- Vanishing second differences along every residue class characterize
eventually affine subsequences of stride k. -/
theorem affine_period_iff {r : ℕ} (hr : 2 ≤ r) (C : ℕ → ℕ)
    (ha : ∀ n, 4*r+6 ≤ n → C (n+1) + wave r n = C n + slope r + wave r (n+1))
    (k : ℕ) :
    (∃ N, ∀ n, N ≤ n → C (n+2*k) + C n = 2 * C (n+k)) ↔ 6 ∣ k := by
  constructor
  · rintro ⟨N,h⟩
    let n := r+2 + 6*(N+r) + 5*k
    have hn : 4*r+6 ≤ n := by unfold n; omega
    have hdiff := h n (by unfold n; omega)
    have h₁ := shift_step C ha n k hn
    have h₂ := shift_step C ha (n+k) k (by omega)
    rw [show n+k+k = n+2*k by omega] at h₂
    have hm : wave r (n+k) = 4 := (wave_max (by omega)).mpr (by unfold n; omega)
    have hm' : wave r n = 4 := by
      have := wave_le r n
      have := wave_le r (n+2*k)
      omega
    have hp := (wave_max (by omega)).mp hm'
    unfold n at hp
    omega
  · intro hk
    refine ⟨4*r+6, fun n hn => ?_⟩
    have h₁ := shift_step C ha n k hn
    have h₂ := shift_step C ha (n+k) k (by omega)
    rw [wave_shift (by omega) hk] at h₁
    rw [wave_shift (n:=n+k) (by omega) hk] at h₂
    rw [show n+k+k = n+2*k by omega] at h₂
    omega

theorem least_step {r : ℕ} (hr : 2 ≤ r) (C : ℕ → ℕ)
    (ha : ∀ n, 4*r+6 ≤ n → C (n+1) + wave r n = C n + slope r + wave r (n+1))
    {N k c : ℕ} (h : ∀ n, N ≤ n → C (n+k) = C n + c) :
    6 ∣ k ∧ c = k * slope r := by
  have hk : 6 ∣ k := by
    apply (affine_period_iff hr C ha k).mp
    refine ⟨N, fun n hn => ?_⟩
    rw [show n+2*k = n+k+k by omega, h (n+k) (by omega), h n hn]
    omega
  refine ⟨hk, ?_⟩
  let n := N+4*r+6
  have hs := shift_step C ha n k (by unfold n; omega)
  rw [wave_shift (by unfold n; omega) hk, h n (by unfold n; omega)] at hs
  omega

end B3
