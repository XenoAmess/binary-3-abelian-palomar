module
public import Binary3.Bounds

@[expose] public section

namespace B3

theorem coords (p : Profile) :
    p.u ≤ p.t+1 ∧ p.y ≤ p.w+1 ∧ p.x ≤ p.v+2 ∧
    (p.x > p.v+1 → p.u = p.t+1 ∧ p.y = p.w) ∧
    (p.u = p.t+1 → p.y = p.w) := by
  unfold Profile.x Profile.y Profile.u
  cases p.d <;> cases p.a <;> cases p.b <;> simp

theorem caps {p : Profile} {r n : ℕ} (hr : 2 ≤ r) (h : p.hit r n) (ht : p.t ≤ r) :
    (p.x ≠ 1 → p.x + p.e ≤ r+1) ∧ (p.y ≠ 1 → p.y + p.f ≤ r+1) := by
  obtain ⟨_, hw, he, hf⟩ := hit_bounds h
  obtain ⟨hu, hy, hx, hg, hu'⟩ := coords p
  obtain ⟨⟨hv,hw',h0,h1⟩,hs,_⟩ := h
  have hyl : p.y ≤ r+1 := by
    by_cases ht' : p.u = p.t+1
    · have := hu' ht'
      omega
    omega
  have hxl : p.x ≤ r+1 := by
    by_contra! hh
    obtain ⟨hu'',hy'⟩ := hg (by omega)
    have he' : p.e = 0 := by omega
    have hv' : p.v = p.t := by omega
    have hw'' : p.w = 0 ∨ p.w = p.u := by omega
    have hf' : p.f = 0 := by omega
    unfold Profile.size at hs
    rcases hw'' with eq | eq <;> simp [he',hf',hv',eq] at hs <;> omega
  constructor <;> intro <;> omega

theorem short {p : Profile} {r n : ℕ} (hr : 2 ≤ r) (h : p.hit r n) (ht : p.t ≤ r)
    (hx : p.x ≠ 1) (hy : p.y ≠ 1) : n ≤ 4*r+5 := by
  obtain ⟨a,b⟩ := caps hr h ht
  have c := (coords p).1
  have d := h.2.2
  unfold Profile.len at d
  omega

end B3
