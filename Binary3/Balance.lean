module
public import Binary3.Base

@[expose] public section

namespace B3
namespace Balance

def mass (x y e f : ℕ) := x.multichoose e * y.multichoose f
def side (x y e f : ℕ) := decide ((y-1)*(e+1) ≤ (x-1)*f)

private theorem update (a k : ℕ) :
    (a+1).multichoose (k+1) * (k+1) = (a+1).multichoose k * (a+k+1) := by
  rw [Nat.multichoose_eq, Nat.multichoose_eq,
    show a+1+(k+1)-1 = a+k+1 by omega, show a+1+k-1 = a+k by omega,
    ← Nat.add_one_mul_choose_eq, Nat.mul_comm]

theorem cross (a b e f : ℕ) :
    mass (a+1) (b+1) (e+1) f * ((e+1)*(b+f+1)) =
    mass (a+1) (b+1) e (f+1) * ((f+1)*(a+e+1)) := by
  unfold mass
  calc
    _ = ((a+1).multichoose (e+1) * (e+1)) *
        ((b+1).multichoose f * (b+f+1)) := by ring
    _ = _ := by rw [update a e, ← update b f]; ring

private theorem decrease (a b e f : ℕ) (h : a*(f+1) < b*(e+1)) :
    mass (a+1) (b+1) (e+1) f < mass (a+1) (b+1) e (f+1) := by
  have hh : (f+1)*(a+e+1) < (e+1)*(b+f+1) := by nlinarith
  apply Nat.lt_of_mul_lt_mul_right
  rw [cross a b e f]
  exact Nat.mul_lt_mul_of_pos_left hh (by
    unfold mass; rw [Nat.multichoose_eq, Nat.multichoose_eq]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))

private theorem right (a b e f k : ℕ)
    (h : a*(f+k+1) < b*(e+1)) :
    mass (a+1) (b+1) (e+k+1) f < mass (a+1) (b+1) e (f+k+1) := by
  induction k generalizing e with
  | succ k ih =>
    have hl : a*(f+k+1) < b*(e+1+1) := by nlinarith
    have hi := ih (e+1) hl
    rw [show e+1+k+1=e+(k+1)+1 by omega] at hi
    apply lt_trans hi
    rw [show f+(k+1)+1=f+k+1+1 by omega]
    exact decrease a b e (f+k+1) (by rwa [show f+k+1+1=f+(k+1)+1 by omega])
  | zero => exact decrease a b e f h

private theorem incompatible {a b e f k : ℕ} (hab : 0 < a+b)
    (hs : side (a+1) (b+1) e (f+k+1) = side (a+1) (b+1) (e+k+1) f)
    (hm : mass (a+1) (b+1) e (f+k+1) = mass (a+1) (b+1) (e+k+1) f) : False := by
  simp only [side, Nat.add_sub_cancel, decide_eq_decide] at hs
  by_cases h : a*(f+k+1) < b*(e+1)
  · exact (right a b e f k h).ne hm.symm
  have ht := hs.mp (le_of_not_gt h)
  have hu : b*(e+k+1) < a*(f+1) := by nlinarith
  have hh := right b a f e k hu
  unfold mass at hm hh
  rw [Nat.mul_comm, Nat.mul_comm ((a+1).multichoose (e+k+1))] at hm
  exact hh.ne hm

theorem unique {x y e f g h : ℕ} (hx : x = 0 → e = 0) (hy : y = 0 → f = 0)
    (hx' : x = 0 → g = 0) (hy' : y = 0 → h = 0) (nd : x ≠ 1 ∨ y ≠ 1)
    (len : e+f = g+h) (hm : mass x y e f = mass x y g h)
    (hs : side x y e f = side x y g h) : e = g ∧ f = h := by
  cases x with
  | zero => omega
  | succ a =>
    cases y with
    | zero => omega
    | succ b =>
      rcases lt_trichotomy e g with he | he | he
      · obtain ⟨k, hk⟩ : ∃ k, g = e+k+1 := ⟨g-e-1, by omega⟩
        rw [hk, show f=h+k+1 by omega] at hs hm
        exact (incompatible (by omega) hs hm).elim
      · omega
      · obtain ⟨k, hk⟩ : ∃ k, e = g+k+1 := ⟨e-g-1, by omega⟩
        rw [hk, show h=f+k+1 by omega] at hs hm
        exact (incompatible (by omega) hs.symm hm.symm).elim

end Balance
end B3
