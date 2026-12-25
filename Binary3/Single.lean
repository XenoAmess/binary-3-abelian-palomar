module
public import Binary3.Caps

@[expose] public section

namespace B3
def Single (p : Profile) : Prop :=
  (p.x = 1 ∧ p.y ≠ 1) ∨ (p.x ≠ 1 ∧ p.y = 1)

private def grow (p : Profile) :=
  if p.x = 1 then {p with e := p.e + 1} else {p with f := p.f + 1}

private theorem grow_iff {p : Profile} {r n : ℕ} :
    (Profile.hit (grow p) r (n+1) ∧ (grow p).t ≤ r ∧ Single (grow p)) ↔
      p.hit r n ∧ p.t ≤ r ∧ Single p := by
  by_cases hx : p.x = 1
  · rw [grow, ite_eq_left hx]
    simp [Profile.hit, Profile.valid, Profile.len, Profile.size,
      Single, show Profile.x {p with e := p.e+1} = p.x from rfl,
      show Profile.y {p with e := p.e+1} = p.y from rfl,
      show Profile.u {p with e := p.e+1} = p.u from rfl, hx, Nat.multichoose_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    omega
  · by_cases hy : p.y = 1
    · rw [grow, ite_eq_right hx]
      simp [Profile.hit, Profile.valid, Profile.len, Profile.size,
        Single, show Profile.x {p with f := p.f+1} = p.x from rfl,
        show Profile.y {p with f := p.f+1} = p.y from rfl,
        show Profile.u {p with f := p.f+1} = p.u from rfl, hy, Nat.multichoose_one, Nat.add_assoc]
      omega
    · simp [grow, hx, Single, show Profile.x {p with f := p.f+1} = p.x from rfl,
        show Profile.y {p with f := p.f+1} = p.y from rfl, hy]

private theorem grow_inj : Function.Injective grow := by
  intro p q eq
  have he : p.x = q.x := by
    have hh := congrArg Profile.x eq
    unfold grow at hh
    split_ifs at hh <;> exact hh
  unfold grow at eq
  rw [he] at eq
  cases p
  cases q
  split at eq <;> simpa using eq

theorem single_count {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+5 ≤ n) :
    Nat.card {p : Profile // p.hit r (n+1) ∧ p.t ≤ r ∧ Single p} =
    Nat.card {p : Profile // p.hit r n ∧ p.t ≤ r ∧ Single p} := by
  symm
  let g : {p : Profile // p.hit r n ∧ p.t ≤ r ∧ Single p} →
      {p : Profile // p.hit r (n+1) ∧ p.t ≤ r ∧ Single p} :=
    fun p => ⟨grow p.val, grow_iff.mpr p.property⟩
  apply Nat.card_congr
  refine Equiv.ofBijective g ⟨fun _ _ h => Subtype.ext (grow_inj (congrArg Subtype.val h)), ?_⟩
  rintro ⟨p,hp⟩
  suffices ∃ q, grow q = p by
    obtain ⟨q,eq⟩ := this
    subst p
    exact ⟨⟨q,grow_iff.mp hp⟩,rfl⟩
  obtain ⟨hit,ht,hs⟩ := hp
  obtain ⟨cx,cy⟩ := caps hr hit ht
  have hu := (coords p).1
  have hl := hit.2.2
  unfold Profile.len at hl
  rcases hs with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · have h : 0 < p.e := by omega
    refine ⟨{p with e := p.e-1}, ?_⟩
    rw [grow, ite_eq_left (show Profile.x {p with e := p.e-1} = 1 from hx)]
    simp [Nat.sub_add_cancel h]
  · have h : 0 < p.f := by omega
    refine ⟨{p with f := p.f-1}, ?_⟩
    rw [grow, ite_eq_right (show Profile.x {p with f := p.f-1} ≠ 1 from hx)]
    simp [Nat.sub_add_cancel h]

end B3
