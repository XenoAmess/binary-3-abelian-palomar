module
public import Binary3.Caps

@[expose] public section

namespace B3
namespace Boundary

abbrev AtEdge (r : ℕ) (p : Profile) : Prop :=
  p.hit r (4*r+5) ∧ p.t ≤ r ∧ p.x ≠ 1 ∧ p.y ≠ 1

/-- At equality in the length bound the opposite-colour runs are all of
length two. Their number exceeds r, so no proper selection is possible. -/
theorem saturated {r : ℕ} (hr : 2 ≤ r) {p : Profile} (h : AtEdge r p) :
    p.t = r ∧ p.d = true ∧ p.w = r+1 ∧ p.f = 0 ∧ p.x + p.e = r+1 := by
  obtain ⟨hit, ht, hx, hy⟩ := h
  obtain ⟨cx, cy⟩ := caps hr hit ht
  have mx := cx hx
  have my := cy hy
  have hl := hit.2.2
  unfold Profile.len Profile.u at hl
  have hd : p.d = true := by
    cases he : p.d
    · simp [he] at hl
      omega
    · rfl
  simp only [hd, Bool.toNat_true] at hl
  have hw := (hit_bounds hit).2.1
  have hyw : p.y = p.w := by simp [Profile.y, hd]
  have hz := hit.1.2.2.2
  have hu : p.u = p.t + 1 := by simp [Profile.u, hd]
  have ht' : p.t = r := by omega
  have hy' : p.y + p.f = r + 1 := by omega
  have hpos : p.y ≠ 0 := by
    intro h0
    have := hz h0
    omega
  have hw' : p.w = r+1 := by omega
  exact ⟨ht', hd, hw', by omega, by omega⟩

abbrev Choice := Bool ⊕ Bool ⊕ Bool

def model (r : ℕ) (s a : Bool) (v e : ℕ) : Profile :=
  ⟨s, true, r, a, a, v, r+1, e, 0⟩

def table (r : ℕ) : Choice → Profile
  | .inl s => model r s true 0 (r-1)
  | .inr (.inl s) => model r s false r 1
  | .inr (.inr s) => model r s true (r-1) 0

theorem table_ok {r : ℕ} (hr : 2 ≤ r) (c : Choice) :
    AtEdge r (table r c) := by
  have hc : r.choose (r-1) = r := by
    rw [Nat.choose_symm (by omega), Nat.choose_one_right]
  rcases c with s | s | s <;>
    simp [AtEdge, table, model, Profile.hit, Profile.valid, Profile.len, Profile.size,
      Profile.u, Profile.x, Profile.y, Nat.multichoose_two, Nat.multichoose_one_right, hc] <;> omega

theorem table_inj {r : ℕ} (hr : 2 ≤ r) : Function.Injective (table r) := by
  rintro (a | a | a) (b | b | b) h <;>
    simp [table, model, show r - 1 ≠ 0 by omega, show 0 ≠ r - 1 by omega] at h ⊢ <;> exact h

theorem table_complete {r : ℕ} (hr : 2 ≤ r) {p : Profile} (h : AtEdge r p) :
    ∃ c, table r c = p := by
  obtain ⟨ht, hd, hw, hf, he⟩ := saturated hr h
  have hm : r.choose p.v * r.choose p.e = r := by
    have hs := h.1.2.1
    simpa only [Profile.size, Profile.u, ht, hd, hw, hf, Bool.toNat_true, Nat.choose_self,
      Nat.multichoose_zero_right, mul_one, Nat.multichoose_eq p.x, he, Nat.add_sub_cancel]
      using hs
  have hx : 2 ≤ p.x := by
    have := h.1.1.2.2.1
    have := h.2.2.1
    omega
  have hv := h.1.1.1
  have hvx : p.x = p.v + p.a.toNat + p.b.toNat := by simp [Profile.x, hd]
  have hab : p.x = p.v + 2 → p.a = true ∧ p.b = true := by
    revert hvx
    cases p.a <;> cases p.b <;> simp <;> omega
  by_cases hv0 : p.v = 0
  · have ha : p.a.toNat ≤ 1 := by cases p.a <;> decide
    have hb : p.b.toNat ≤ 1 := by cases p.b <;> decide
    obtain ⟨ha', hb'⟩ := hab (by omega)
    exact ⟨.inl p.s, Profile.ext rfl hd.symm ht.symm ha'.symm hb'.symm
      hv0.symm hw.symm (show r - 1 = p.e by omega) hf.symm⟩
  by_cases hvr : p.v = r
  · have hne : p.e ≠ 0 := by
      intro h0
      rw [hvr, h0, Nat.choose_zero_right, Nat.choose_self, mul_one] at hm
      omega
    have he1 : p.e = 1 := by omega
    have hz : p.a = false ∧ p.b = false := by
      revert hvx
      cases p.a <;> cases p.b <;> simp <;> omega
    exact ⟨.inr (.inl p.s), Profile.ext rfl hd.symm ht.symm hz.1.symm hz.2.symm
      hvr.symm hw.symm he1.symm hf.symm⟩
  have he0 : p.e = 0 := by
    by_contra hne
    have cv := interior (k := p.v) (n := r) (by omega) (by omega)
    have ce := interior (k := p.e) (n := r) (by omega) (by omega)
    have hsq := Nat.mul_le_mul cv ce
    rw [hm] at hsq
    nlinarith
  have ha : p.a.toNat ≤ 1 := by cases p.a <;> decide
  have hb : p.b.toNat ≤ 1 := by cases p.b <;> decide
  obtain ⟨ha', hb'⟩ := hab (by omega)
  exact ⟨.inr (.inr p.s), Profile.ext rfl hd.symm ht.symm ha'.symm hb'.symm
    (show r - 1 = p.v by omega) hw.symm he0.symm hf.symm⟩

end Boundary

open Boundary in
theorem boundary_count {r : ℕ} (hr : 2 ≤ r) :
    Nat.card {p : Profile // p.hit r (4*r+5) ∧ p.t ≤ r ∧ p.x ≠ 1 ∧ p.y ≠ 1} = 6 := by
  let f : Choice → {p : Profile // AtEdge r p} := fun c => ⟨table r c, table_ok hr c⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      exact table_inj hr (congrArg Subtype.val h)
    · rintro ⟨p, hp⟩
      obtain ⟨c, hc⟩ := table_complete hr hp
      exact ⟨c, Subtype.ext hc⟩
  change Nat.card {p : Profile // AtEdge r p} = 6
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  unfold Choice
  rw [Nat.card_sum, Nat.card_sum, Nat.card_eq_fintype_card, Fintype.card_bool]

end B3
