module
public import Binary3.Formula
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

namespace B3
open Polynomial

/-- Each residue modulo k has a rational polynomial in the length. -/
def Quasi (r k : ℕ) : Prop :=
  ∃ (N : ℕ) (P : ℕ → ℚ[X]), ∀ n, N ≤ n → (classes r n : ℚ) = (P (n%k)).eval (n:ℚ)

private theorem poly_on_progression {r k N : ℕ} (hr : 2 ≤ r) (hk : 0 < k)
    (P : ℕ → ℚ[X]) (hp : ∀ n, N ≤ n → (classes r n : ℚ) = (P (n%k)).eval (n:ℚ))
    {n : ℕ} (hn : 4*r+6 ≤ n) (hn' : N ≤ n) :
    P (n%k) = X*C (slope r : ℚ)+C ((classes r n : ℚ)-(n:ℚ)*slope r) := by
  let f (i : ℕ) := ((n+k*(6*i) : ℕ) : ℚ)
  have hi : Function.Injective f := by
    intro i j hij
    have a : n+k*(6*i) = n+k*(6*j) := Nat.cast_injective hij
    have b := Nat.eq_of_mul_eq_mul_left hk (Nat.add_left_cancel a)
    omega
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hi)
  rintro _ ⟨i,rfl⟩
  have a := hp (n+k*(6*i)) (by omega)
  rw [Nat.add_mul_mod_self_left] at a
  have hd : 6 ∣ k*(6*i) := dvd_mul_of_dvd_right (dvd_mul_right 6 i) k
  have b : classes r (n+k*(6*i)) = classes r n + k*(6*i)*slope r := by
    obtain ⟨j,hj⟩ := hd
    rw [hj]
    clear hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc,increment hr (by omega)]
      rw [ih, Nat.add_mul,Nat.add_assoc]
  rw [b] at a
  simp only [Set.mem_ofPred_eq, f, eval_add, eval_mul, eval_X, eval_C, ← a]
  push_cast
  ring

theorem quasiperiod {r k : ℕ} (hr : 2 ≤ r) (hk : 0 < k) : Quasi r k ↔ 6 ∣ k := by
  constructor
  · rintro ⟨N,P,hp⟩
    apply (period hr k).mp
    refine ⟨N+4*r+6, fun n hn => ?_⟩
    have key := poly_on_progression hr hk P hp (n:=n) (by omega) (by omega)
    have h := hp (n+k) (by omega)
    have g := hp (n+2*k) (by omega)
    rw [Nat.add_mod_right,key] at h
    rw [show n+2*k=n+k+k by omega, Nat.add_mod_right, Nat.add_mod_right,key] at g
    simp only [eval_add,eval_mul,eval_X,eval_C,Nat.cast_add] at h g
    apply Nat.cast_injective (R:=ℚ)
    rw [show n+2*k=n+k+k by omega]
    push_cast
    linarith only [h,g]
  · intro hd
    let P (i : ℕ) := X*C (slope r : ℚ) +
      C ((intercept r : ℚ) + (wave r (i+6*(r+1)) : ℚ))
    refine ⟨4*r+6,P,fun n hn => ?_⟩
    have hb : n%k%6 = n%6 := Nat.mod_mod_of_dvd n hd
    have w : wave r (n%k+6*(r+1)) = wave r n := by
      unfold wave
      split_ifs <;> omega
    have a := formula hr (n:=n) (by omega)
    rw [ite_eq_right (show n≠4*r+5 by omega),add_zero] at a
    have h := congrArg (fun i : ℤ => (i:ℚ)) a
    simp only [P,w,eval_add,eval_mul,eval_C,eval_X]
    push_cast at h
    linarith only [h]

end B3
