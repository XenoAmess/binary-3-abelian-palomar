module
public import Binary3.Bounds

@[expose] public section

namespace B3

/-- Above the run threshold, every internal selection is forced. Only the
two long boundary runs can support a nontrivial distribution of excess. -/
theorem large_shape {p : Profile} {r n : ℕ} (hr : 2 ≤ r)
    (h : p.hit r n) (ht : r < p.t) :
    p.d = true ∧ p.a = true ∧ p.b = true ∧ p.v = 0 ∧
    (p.w = 0 ∨ p.w = p.t + 1) ∧ p.e = r - 1 ∧ p.f = 0 := by
  obtain ⟨hv, hw, hx, hy⟩ := hit_bounds h
  have hu : r < p.u := by unfold Profile.u; omega
  have hvc : p.t.choose p.v = 1 := Nat.choose_eq_one_iff.mpr (by omega)
  have hwc : p.u.choose p.w = 1 := Nat.choose_eq_one_iff.mpr (by omega)
  have hyw : p.y ≤ 1 ∨ r < p.y := by
    unfold Profile.y
    cases p.b <;> cases p.d <;> simp <;> omega
  have hyc : p.y.multichoose p.f = 1 := by
    by_cases hf : p.f = 0
    · rw [hf, Nat.multichoose_zero_right]
    have hny : p.y ≠ 0 := fun h0 => hf (h.1.2.2.2 h0)
    have hy1 : p.y = 1 := by omega
    rw [hy1, Nat.multichoose_one]
  have hxc : p.x.multichoose p.e = r := by
    simpa only [Profile.size, hvc, hwc, hyc, one_mul, mul_one] using h.2.1
  have he : p.e ≠ 0 := by
    intro h0
    rw [h0, Nat.multichoose_zero_right] at hxc
    omega
  have hx0 : p.x ≠ 0 := fun h0 => he (h.1.2.2.1 h0)
  have hx1 : p.x ≠ 1 := by
    intro h1
    rw [h1, Nat.multichoose_one] at hxc
    omega
  have hx' : 2 ≤ p.x ∧ p.x ≤ r := by omega
  have hv0 : p.v = 0 := by
    unfold Profile.x at hx'
    omega
  have habd : p.d = true ∧ p.a = true ∧ p.b = true := by
    revert hx'
    unfold Profile.x
    rw [hv0]
    cases p.d <;> cases p.a <;> cases p.b <;> simp
  obtain ⟨hd, ha, hb⟩ := habd
  have hx2 : p.x = 2 := by simp [Profile.x, hd, ha, hb, hv0]
  rw [hx2, Nat.multichoose_two] at hxc
  have hy' : p.y = p.w := by simp [Profile.y, hd]
  have hu' : p.u = p.t + 1 := by simp [Profile.u, hd]
  refine ⟨hd, ha, hb, hv0, by omega, by omega, ?_⟩
  have := h.1.2.2.2
  omega

namespace Large

def low (r n : ℕ) (s : Bool) : Profile :=
  ⟨s, true, (n - (r+4))/2, true, true, 0, 0, r-1, 0⟩

def high (r n : ℕ) (s : Bool) : Profile :=
  let t := (n - (r+5))/3
  ⟨s, true, t, true, true, 0, t+1, r-1, 0⟩

theorem low_hit {r n : ℕ} (hr : 2 ≤ r)
    (hm : 3*r+4 < n ∧ (n - (r+4)) % 2 = 0) (s : Bool) :
    (low r n s).hit r n ∧ r < (low r n s).t := by
  simp [low, Profile.hit, Profile.valid, Profile.len, Profile.size,
    Profile.x, Profile.y, Profile.u, Nat.multichoose_two]
  omega

theorem high_hit {r n : ℕ} (hr : 2 ≤ r)
    (hm : 4*r+5 < n ∧ (n - (r+5)) % 3 = 0) (s : Bool) :
    (high r n s).hit r n ∧ r < (high r n s).t := by
  simp [high, Profile.hit, Profile.valid, Profile.len, Profile.size,
    Profile.x, Profile.y, Profile.u, Nat.multichoose_two]
  omega

private abbrev Choices (r n : ℕ) :=
  { _s : Bool // 3*r+4 < n ∧ (n - (r+4)) % 2 = 0 } ⊕
  { _s : Bool // 4*r+5 < n ∧ (n - (r+5)) % 3 = 0 }

private def build {r n : ℕ} (hr : 2 ≤ r) :
    Choices r n → {p : Profile // p.hit r n ∧ r < p.t}
  | .inl s => ⟨low r n s.val, low_hit hr s.property s.val⟩
  | .inr s => ⟨high r n s.val, high_hit hr s.property s.val⟩

private theorem build_inj {r n : ℕ} (hr : 2 ≤ r) :
    Function.Injective (build (n := n) hr) := by
  intro a b h
  have hs := congrArg (fun p => p.val.s) h
  have hw := congrArg (fun p => p.val.w) h
  cases a <;> cases b
  · exact congrArg Sum.inl (Subtype.ext hs)
  · simp [build, low, high] at hw
  · simp [build, low, high] at hw
  · exact congrArg Sum.inr (Subtype.ext hs)

private theorem build_surj {r n : ℕ} (hr : 2 ≤ r) :
    Function.Surjective (build (n := n) hr) := by
  rintro ⟨p, h, ht⟩
  obtain ⟨hd, ha, hb, hv, hw, he, hf⟩ := large_shape hr h ht
  have hl := h.2.2
  simp only [Profile.len, Profile.u, Profile.x, Profile.y, hd, ha, hb,
    hv, he, hf, Bool.toNat_true, ite_true] at hl
  rcases hw with hw | hw
  · have hmod : 3*r+4 < n ∧ (n - (r+4)) % 2 = 0 := by omega
    refine ⟨.inl ⟨p.s, hmod⟩, Subtype.ext ?_⟩
    change low r n p.s = p
    apply Profile.ext <;> simp [low, hd, ha, hb, hv, hw, he, hf]
    omega
  · have hmod : 4*r+5 < n ∧ (n - (r+5)) % 3 = 0 := by omega
    refine ⟨.inr ⟨p.s, hmod⟩, Subtype.ext ?_⟩
    change high r n p.s = p
    apply Profile.ext <;> simp [high, hd, ha, hb, hv, hw, he, hf] <;> omega

private theorem flag_card (P : Prop) [Decidable P] :
    Nat.card { _s : Bool // P } = if P then 2 else 0 := by
  by_cases hp : P
  · rw [ite_eq_left hp, Nat.card_congr (Equiv.subtypeUnivEquiv fun _ : Bool => hp),
      Nat.card_eq_fintype_card, Fintype.card_bool]
  · have : IsEmpty { _s : Bool // P } := ⟨fun s => hp s.property⟩
    rw [ite_eq_right hp, Nat.card_of_isEmpty]

/-- The two progressions both start with the first allowed value t = r + 1.
The strict tests exclude the respective t = r terms. -/
theorem all_lengths {r n : ℕ} (hr : 2 ≤ r) :
    Nat.card {p : Profile // p.hit r n ∧ r < p.t} =
      (if 3*r+4 < n ∧ (n - (r+4)) % 2 = 0 then 2 else 0) +
      (if 4*r+5 < n ∧ (n - (r+5)) % 3 = 0 then 2 else 0) := by
  rw [← Nat.card_congr (Equiv.ofBijective (build (n := n) hr) ⟨build_inj hr, build_surj hr⟩)]
  unfold Choices
  rw [Nat.card_sum, flag_card, flag_card]

theorem count {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+5 ≤ n) :
    Nat.card {p : Profile // p.hit r n ∧ r < p.t} =
      (if (n - (r+4)) % 2 = 0 then 2 else 0) +
      (if 4*r+5 < n ∧ (n - (r+5)) % 3 = 0 then 2 else 0) := by
  rw [all_lengths hr]
  simp [show 3*r+4 < n by omega]

end Large

theorem large_count {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+6 ≤ n) :
    Nat.card {p : Profile // p.hit r n ∧ r < p.t} =
      (if (n - (r+4)) % 2 = 0 then 2 else 0) +
      (if (n - (r+5)) % 3 = 0 then 2 else 0) := by
  rw [Large.count hr (by omega : 4*r+5 ≤ n)]
  simp [show 4*r+5 < n by omega]

theorem large_boundary {r : ℕ} (hr : 2 ≤ r) :
    Nat.card {p : Profile // p.hit r (4*r+5) ∧ r < p.t} =
      (if (4*r+5 - (r+4)) % 2 = 0 then 2 else 0) := by
  rw [Large.count hr le_rfl]
  simp

end B3
