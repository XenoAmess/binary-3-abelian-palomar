module
public import Binary3.Balance
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.Divisors

@[expose] public section

namespace B3
namespace Fold

def dist (m j : ℕ) := min j (m-j)
def upper (m j : ℕ) := decide (m-j ≤ j)

theorem power {m k : ℕ} (h : 2*k ≤ m) : 2^k ≤ m.choose k := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    -- Use the central two entries of row 2k+1.
    have hs : (2*k+1).choose (k+1) = (2*k+1).choose k := by
      rw [← Nat.choose_symm (show k ≤ 2*k+1 by omega), show 2*k+1-k=k+1 by omega]
    apply le_trans _ (Nat.choose_le_choose (k+1) (show 2*k+1+1 ≤ m by omega))
    rw [Nat.choose_succ_succ, hs, pow_succ]
    have := ih (m:=2*k+1) (by omega)
    omega

theorem fold_eq {m j : ℕ} (h : j ≤ m) : m.choose (dist m j) = m.choose j := by
  unfold dist
  rcases le_total j (m-j) with h1|h1
  · rw [min_eq_left h1]
  · rw [min_eq_right h1, Nat.choose_symm h]

theorem small {m j r : ℕ} (h : j ≤ m) (h' : m.choose j ≤ r) :
    dist m j < Nat.log 2 r + 1 := by
  rw [← fold_eq h] at h'
  have hs : 2 * dist m j ≤ m := by unfold dist; omega
  exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide : 1 < 2) ((power hs).trans h'))

theorem unfold_eq {m j k : ℕ} (h : j ≤ m) (h' : k ≤ m)
    (hd : dist m j = dist m k) (hs : upper m j = upper m k) : j = k := by
  simp only [upper, decide_eq_decide] at hs
  unfold dist at hd
  omega

theorem strict {m n j : ℕ} (h : j ≤ m) (hj : 0 < j) (hm : m < n) :
    m.choose j < n.choose j := by
  apply lt_of_lt_of_le _ (Nat.choose_le_choose j hm)
  rw [Nat.choose_succ_left m j hj]
  have := Nat.choose_pos (show j-1 ≤ m by omega)
  omega

theorem inverse {m n j k : ℕ} (hj : j ≤ m) (hk : k ≤ n)
    (h : 1 < m.choose j) (he : m.choose j = n.choose k)
    (hd : dist m j = dist n k) (hs : upper m j = upper n k) : m = n ∧ j = k := by
  rw [← fold_eq hj] at h he
  rw [← fold_eq hk, ← hd] at he
  have hp : 0 < dist m j := by
    by_contra! hz
    rw [show dist m j = 0 by omega, Nat.choose_zero_right] at h
    omega
  have hl : dist m j ≤ m := (min_le_left _ _).trans hj
  have hr : dist m j ≤ n := hd ▸ (min_le_left _ _).trans hk
  have : m = n := by
    rcases lt_trichotomy m n with a|a|a
    · exact ((strict hl hp a).ne he).elim
    · exact a
    · exact ((strict hr hp a).ne he.symm).elim
  subst n
  exact ⟨rfl, unfold_eq hj hk hd hs⟩

theorem pair_lt {m n d j k : ℕ} (h : m < n) (hj : j ≤ m) (hk : k ≤ m+d)
    (hz : 1 < m.choose j * (m+d).choose k) :
    m.choose j * (m+d).choose k < n.choose j * (n+d).choose k := by
  by_cases a : j = 0
  · subst j
    simp only [Nat.choose_zero_right, one_mul] at hz ⊢
    have b : 0 < k := by
      by_contra! hh
      simp [show k = 0 by omega] at hz
    exact strict hk b (by omega)
  have h1 := Nat.mul_lt_mul_of_pos_right (strict hj (by omega) h) (Nat.choose_pos hk)
  exact h1.trans_le (Nat.mul_le_mul_left _ (Nat.choose_le_choose k (by omega)))

end Fold
end B3
