module
public import Binary3.Base

@[expose] public section

namespace B3

theorem interior {k n : ℕ} (lo : 0 < k) (hi : k < n) : n ≤ n.choose k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    by_cases he : k = n
    · rw [he, Nat.choose_succ_self_right]
    have h := ih lo (by omega)
    have g := Nat.choose_pos (show k - 1 ≤ n by omega)
    rw [Nat.choose_succ_left n k lo]
    omega

theorem multi_bound {x e r : ℕ} (h : x.multichoose e ≤ r) :
    x ≤ 1 ∨ e = 0 ∨ x + e ≤ r + 1 := by
  rw [Nat.multichoose_eq] at h
  by_cases hx : x ≤ 1
  · exact .inl hx
  by_cases he : e = 0
  · exact .inr (.inl he)
  have := interior (k:=e) (n:=x+e-1) (by omega) (by omega)
  omega

theorem hit_bounds {p : Profile} {r n : ℕ} (h : p.hit r n) :
    (p.v = 0 ∨ p.v = p.t ∨ p.t ≤ r) ∧ (p.w = 0 ∨ p.w = p.u ∨ p.u ≤ r) ∧
    (p.x ≤ 1 ∨ p.e = 0 ∨ p.x + p.e ≤ r+1) ∧ (p.y ≤ 1 ∨ p.f = 0 ∨ p.y + p.f ≤ r+1) := by
  obtain ⟨⟨hv, hw, hx, hy⟩,hs,_⟩ := h
  have he : 0 < p.x.multichoose p.e := by
    rw [Nat.multichoose_eq]
    exact Nat.choose_pos (by omega)
  have hf : 0 < p.y.multichoose p.f := by
    rw [Nat.multichoose_eq]
    exact Nat.choose_pos (by omega)
  have av := Nat.choose_pos hv
  have aw := Nat.choose_pos hw
  unfold Profile.size at hs
  have mid := Nat.mul_pos av aw
  have mid' := Nat.mul_pos mid he
  have hab := Nat.le_mul_of_pos_right (p.t.choose p.v * p.u.choose p.w * p.x.multichoose p.e) hf
  have hab' := Nat.le_mul_of_pos_right (p.t.choose p.v * p.u.choose p.w) he
  have ha := Nat.le_mul_of_pos_right (p.t.choose p.v) aw
  have hb := Nat.le_mul_of_pos_left (p.u.choose p.w) av
  have hc := Nat.le_mul_of_pos_left (p.x.multichoose p.e) mid
  have hd := Nat.le_mul_of_pos_left (p.y.multichoose p.f) mid'
  refine ⟨?_, ?_, multi_bound (by omega), multi_bound (by omega)⟩
  · by_cases h1 : 0 < p.v ∧ p.v < p.t
    · have := interior h1.1 h1.2
      omega
    omega
  · by_cases h1 : 0 < p.w ∧ p.w < p.u
    · have := interior h1.1 h1.2
      omega
    omega
end B3
