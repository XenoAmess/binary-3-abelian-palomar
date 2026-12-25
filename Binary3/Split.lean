module
public import Binary3.Ramps
public import Binary3.Single
public import Binary3.Boundary
public import Binary3.Large
public import Binary3.Period
public import Binary3.ClassCount

@[expose] public section

namespace B3
noncomputable def part (r n : ℕ) (P : Profile → Prop) :=
  Nat.card {p : Profile // p.hit r n ∧ P p}

theorem partition (r n : ℕ) (P A B : Profile → Prop)
    (decomp : ∀ p, P p ↔ A p ∨ B p) (disj : ∀ p, A p → B p → False) :
    part r n P = part r n A + part r n B := by
  have := finite_hit r n A
  have := finite_hit r n B
  let f : ({p : Profile // p.hit r n ∧ A p} ⊕ {p : Profile // p.hit r n ∧ B p}) →
      {p : Profile // p.hit r n ∧ P p} :=
    Sum.elim (fun u => ⟨u.val, u.property.1, (decomp _).mpr (.inl u.property.2)⟩)
      (fun u => ⟨u.val, u.property.1, (decomp _).mpr (.inr u.property.2)⟩)
  unfold part
  rw [← Nat.card_sum]
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro (a|b) (c|d) eq
    · have he : a.val = c.val := congrArg (fun z : {p : Profile // p.hit r n ∧ P p} => z.val) eq
      exact congrArg Sum.inl (Subtype.ext he)
    · have he : a.val = d.val := congrArg (fun z : {p : Profile // p.hit r n ∧ P p} => z.val) eq
      exact (disj _ (he ▸ a.property.2) d.property.2).elim
    · have he : b.val = c.val := congrArg (fun z : {p : Profile // p.hit r n ∧ P p} => z.val) eq
      exact (disj _ c.property.2 (he ▸ b.property.2)).elim
    · have he : b.val = d.val := congrArg (fun z : {p : Profile // p.hit r n ∧ P p} => z.val) eq
      exact congrArg Sum.inr (Subtype.ext he)
  · rintro ⟨p,h,g⟩
    rcases (decomp p).mp g with a | b
    · exact ⟨.inl ⟨p,h,a⟩, rfl⟩
    · exact ⟨.inr ⟨p,h,b⟩, rfl⟩

noncomputable def doublePart (r n : ℕ) :=
  part r n (fun p => p.t ≤ r ∧ p.x = 1 ∧ p.y = 1)
noncomputable def singlePart (r n : ℕ) :=
  part r n (fun p => p.t ≤ r ∧ Single p)
noncomputable def fixedPart (r n : ℕ) :=
  part r n (fun p => p.t ≤ r ∧ p.x ≠ 1 ∧ p.y ≠ 1)
noncomputable def tailPart (r n : ℕ) := part r n (fun p => r < p.t)

theorem four_parts {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    classes r n = doublePart r n + singlePart r n + fixedPart r n + tailPart r n := by
  rw [classes_eq hr]
  have allP : count r n = part r n (fun _ => True) := by
    simp [count, profiles, part]
  rw [allP, partition r n _ (fun p => p.t ≤ r) (fun p => r < p.t)
    (by intro p; simp only [true_iff]; omega) (by intro p; omega)]
  rw [partition r n (fun p => p.t ≤ r)
    (fun p => p.t ≤ r ∧ (p.x = 1 ∨ p.y = 1))
    (fun p => p.t ≤ r ∧ p.x ≠ 1 ∧ p.y ≠ 1)
    (by intro p; omega) (by intro p; omega)]
  rw [partition r n (fun p => p.t ≤ r ∧ (p.x = 1 ∨ p.y = 1))
    (fun p => p.t ≤ r ∧ p.x = 1 ∧ p.y = 1)
    (fun p => p.t ≤ r ∧ Single p)
    (by intro p; unfold Single; omega) (by intro p; unfold Single; omega)]
  rfl

theorem fixed_zero {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+6 ≤ n) : fixedPart r n = 0 := by
  have : IsEmpty {p : Profile // p.hit r n ∧ p.t ≤ r ∧ p.x ≠ 1 ∧ p.y ≠ 1} := by
    refine ⟨fun ⟨p,h,t,x,y⟩ => ?_⟩
    have := short hr h t x y
    omega
  exact Nat.card_of_isEmpty

theorem corrected {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+5 ≤ n) :
    classes r n = doublePart r n + singlePart r n + wave r n +
      (if n = 4*r+5 then 4 else 0) := by
  rw [four_parts hr]
  by_cases h : n = 4*r+5
  · subst n
    have hf : fixedPart r (4*r+5) = 6 := boundary_count hr
    have hl : tailPart r (4*r+5) + 2 = wave r (4*r+5) := by
      unfold tailPart part wave
      rw [large_boundary hr, ite_eq_left (show (4*r+5 - (r+5)) % 3 = 0 by omega)]
    rw [ite_eq_left rfl]
    omega
  · have ht : tailPart r n = wave r n := large_count hr (by omega)
    rw [ite_eq_right h, ht, fixed_zero hr (by omega)]
    omega

theorem first_difference {r : ℕ} (hr : 2 ≤ r) (n : ℕ) (hn : 4*r+5 ≤ n) :
    classes r (n+1) + wave r n + (if n = 4*r+5 then 4 else 0) =
      classes r n + slope r + wave r (n+1) := by
  have hu : doublePart r (n+1) = doublePart r n + slope r := double_count hr hn
  have hv : singlePart r (n+1) = singlePart r n := single_count hr hn
  rw [corrected hr hn, corrected hr (show 4*r+5 ≤ n+1 by omega),
    ite_eq_right (show n+1 ≠ 4*r+5 by omega)]
  omega

theorem tail_step {r : ℕ} (hr : 2 ≤ r) (n : ℕ) (hn : 4*r+6 ≤ n) :
    classes r (n+1) + wave r n = classes r n + slope r + wave r (n+1) := by
  simpa [show n ≠ 4*r+5 by omega] using first_difference hr n (by omega)
end B3
