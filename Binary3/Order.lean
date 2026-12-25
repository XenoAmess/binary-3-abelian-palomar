module
public import Binary3.Law

@[expose] public section

namespace B3

noncomputable def diff (r n : ℕ) : ℤ :=
  (classes r (n+2) : ℤ) - 2*(classes r (n+1) : ℤ) + classes r n

theorem diff_wave {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+6 ≤ n) :
    diff r n = (wave r (n+2) : ℤ) - 2*(wave r (n+1) : ℤ) + wave r n := by
  have a := affine hr hn 1
  have b := affine hr hn 2
  unfold diff
  omega

/-- All relations on five successive terms with a constant right side. -/
theorem classify_order {r : ℕ} (hr : 2 ≤ r) (N : ℕ) (a b c d e f : ℤ)
    (h : ∀ n, N ≤ n → a * classes r n + b * classes r (n+1) + c * classes r (n+2) +
      d * classes r (n+3) + e * classes r (n+4) = f) :
    b = a ∧ c = 0 ∧ d = -a ∧ e = -a ∧ f = -(6 * (slope r : ℤ)) * a := by
  have relation : ∀ n, N ≤ n → a * diff r n + b * diff r (n+1) + c * diff r (n+2) +
      d * diff r (n+3) + e * diff r (n+4) = 0 := by
    intro n hn
    have u := h n hn
    have v := h (n+1) (by omega)
    have w := h (n+2) (by omega)
    unfold diff
    simp only [Nat.add_assoc, Nat.reduceAdd] at v w ⊢
    linarith only [u,v,w]
  let n := r+2+6*(N+r)
  have hn : 4*r+6 ≤ n := by unfold n; omega
  have hN : N ≤ n := by unfold n; omega
  have w0 : wave r (n+0) = 4 := by
    unfold wave n
    split_ifs <;> omega
  have w1 : wave r (n+1) = 0 := by
    unfold wave n
    split_ifs <;> omega
  have w2 : wave r (n+2) = 2 := by
    unfold wave n
    split_ifs <;> omega
  have w3 : wave r (n+3) = 2 := by
    unfold wave n
    split_ifs <;> omega
  have w4 : wave r (n+4) = 2 := by
    unfold wave n
    split_ifs <;> omega
  have w5 : wave r (n+5) = 0 := by
    unfold wave n
    split_ifs <;> omega
  have w6 : wave r (n+6) = 4 := by
    unfold wave n
    split_ifs <;> omega
  have w7 : wave r (n+7) = 0 := by
    unfold wave n
    split_ifs <;> omega
  have w8 : wave r (n+8) = 2 := by
    unfold wave n
    split_ifs <;> omega
  have w9 : wave r (n+9) = 2 := by
    unfold wave n
    split_ifs <;> omega
  have w10 : wave r (n+10) = 2 := by
    unfold wave n
    split_ifs <;> omega
  have b0 : diff r (n+0) = 6 := by
    rw [diff_wave hr (by omega), show n+0+2=n+2 by omega, show n+0+1=n+1 by omega, w2, w1, w0]
    decide
  have b1 : diff r (n+1) = -2 := by
    rw [diff_wave hr (by omega), show n+1+2=n+3 by omega, show n+1+1=n+2 by omega, w3, w2, w1]
    decide
  have b2 : diff r (n+2) = 0 := by
    rw [diff_wave hr (by omega), show n+2+2=n+4 by omega, show n+2+1=n+3 by omega, w4, w3, w2]
    decide
  have b3 : diff r (n+3) = -2 := by
    rw [diff_wave hr (by omega), show n+3+2=n+5 by omega, show n+3+1=n+4 by omega, w5, w4, w3]
    decide
  have b4 : diff r (n+4) = 6 := by
    rw [diff_wave hr (by omega), show n+4+2=n+6 by omega, show n+4+1=n+5 by omega, w6, w5, w4]
    decide
  have b5 : diff r (n+5) = -8 := by
    rw [diff_wave hr (by omega), show n+5+2=n+7 by omega, show n+5+1=n+6 by omega, w7, w6, w5]
    decide
  have b6 : diff r (n+6) = 6 := by
    rw [diff_wave hr (by omega), show n+6+2=n+8 by omega, show n+6+1=n+7 by omega, w8, w7, w6]
    decide
  have b7 : diff r (n+7) = -2 := by
    rw [diff_wave hr (by omega), show n+7+2=n+9 by omega, show n+7+1=n+8 by omega, w9, w8, w7]
    decide
  have b8 : diff r (n+8) = 0 := by
    rw [diff_wave hr (by omega), show n+8+2=n+10 by omega, show n+8+1=n+9 by omega, w10, w9, w8]
    decide
  have e0 := relation (n+0) (by omega)
  rw [show n+0+1=n+1 by omega, show n+0+2=n+2 by omega,
    show n+0+3=n+3 by omega, show n+0+4=n+4 by omega,
    b0, b1, b2, b3, b4] at e0
  have e1 := relation (n+1) (by omega)
  rw [show n+1+1=n+2 by omega, show n+1+2=n+3 by omega,
    show n+1+3=n+4 by omega, show n+1+4=n+5 by omega,
    b1, b2, b3, b4, b5] at e1
  have e2 := relation (n+2) (by omega)
  rw [show n+2+1=n+3 by omega, show n+2+2=n+4 by omega,
    show n+2+3=n+5 by omega, show n+2+4=n+6 by omega,
    b2, b3, b4, b5, b6] at e2
  have e3 := relation (n+3) (by omega)
  rw [show n+3+1=n+4 by omega, show n+3+2=n+5 by omega,
    show n+3+3=n+6 by omega, show n+3+4=n+7 by omega,
    b3, b4, b5, b6, b7] at e3
  have e4 := relation (n+4) (by omega)
  rw [show n+4+1=n+5 by omega, show n+4+2=n+6 by omega,
    show n+4+3=n+7 by omega, show n+4+4=n+8 by omega,
    b4, b5, b6, b7, b8] at e4
  have total : a+b+c+d+e = 0 := by
    have j := h n hN
    have k := h (n+6) (by omega)
    rw [show n+6+1=n+1+6 by omega, show n+6+2=n+2+6 by omega,
      show n+6+3=n+3+6 by omega, show n+6+4=n+4+6 by omega,
      increment hr hn, increment hr (n:=n+1) (by omega), increment hr (n:=n+2) (by omega),
      increment hr (n:=n+3) (by omega), increment hr (n:=n+4) (by omega)] at k
    have hs : 6 * slope r = 48 ∨ 6 * slope r = 60 := by
      unfold slope
      split <;> decide
    rcases hs with hs | hs <;> rw [hs] at k <;> simp only [Nat.cast_add, Nat.cast_ofNat] at k <;>
      linarith only [j,k]
  have hb : b = a := by linarith only [e0,e1,e2,e3,e4,total]
  have hc : c = 0 := by linarith only [e0,e1,e2,e3,e4,total]
  have hd : d = -a := by linarith only [e0,e1,e2,e3,e4,total]
  have he : e = -a := by linarith only [e0,e1,e2,e3,e4,total]
  have j := h n hN
  rw [hb,hc,hd,he] at j
  have u := affine hr hn 1
  have v := affine hr hn 3
  have w := affine hr hn 4
  rw [Nat.add_zero] at w0
  rw [w0,w1] at u
  rw [w0,w3] at v
  rw [w0,w4] at w
  have sum : (classes r n : ℤ) + classes r (n+1) - classes r (n+3) - classes r (n+4)
      = -(6 * (slope r : ℤ)) := by omega
  refine ⟨hb,hc,hd,he,?_⟩
  rw [← j, ← sum]
  ring

theorem minimal_order {r : ℕ} (hr : 2 ≤ r) (N : ℕ) (a b c d e : ℤ)
    (h : ∀ n, N ≤ n → a * classes r n + b * classes r (n+1) + c * classes r (n+2) +
      d * classes r (n+3) + e * classes r (n+4) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  obtain ⟨hb,hc,hd,he,hf⟩ := classify_order hr N a b c d e 0 h
  have pos : 0 < slope r := by unfold slope; split <;> decide
  have ha : a = 0 := (mul_eq_zero.mp hf.symm).resolve_left (by omega)
  simp [ha,hb,hc,hd,he]

end B3
