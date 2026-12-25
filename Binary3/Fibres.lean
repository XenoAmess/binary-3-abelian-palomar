module
public import Binary3.Words

@[expose] public section

/-!
For one letter, keep the excesses of the long endpoint runs in a list
of slots. An internal long run contributes one more slot, whose value
is the run length minus two. Reading internal runs from the left gives
Pascal's recursion without choosing any ordering of a finite set.
-/

namespace B3

private theorem longs_zero_cons (xs : List ℕ) : longs (0 :: xs) = longs xs := by
  simp [longs, long]
private theorem longs_succ_cons (x : ℕ) (xs : List ℕ) :
    longs ((x + 1) :: xs) = longs xs + 1 := by
  simp [longs, long]
private theorem extra_zero_cons (xs : List ℕ) : extra (0 :: xs) = extra xs := by
  simp [extra]
private theorem extra_succ_cons (x : ℕ) (xs : List ℕ) :
    extra ((x + 1) :: xs) = x + extra xs := by
  simp [extra]

attribute [local simp] longs_zero_cons longs_succ_cons extra_zero_cons extra_succ_cons

private theorem extra_vanishes (xs : List ℕ) (h : longs xs = 0) : extra xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | zero => simpa using ih (by simpa using h)
    | succ x => simp at h

private theorem end_vanishes (k : ℕ) (h : (long k).toNat = 0) : k - 1 = 0 := by
  cases k <;> simp_all [long]

theorem profile_valid (q : Runs) : q.profile.valid := by
  refine ⟨List.length_filter_le _ _, ?_, ?_, ?_⟩
  · change longs q.ys ≤ q.xs.length + q.d.toNat
    rw [← q.ok]
    exact List.length_filter_le _ _
  · change longs q.xs + (long q.left).toNat +
      (if q.d then (long q.right).toNat else 0) = 0 →
      extra q.xs + (q.left - 1) + (if q.d then q.right - 1 else 0) = 0
    cases q.d <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_eq_zero_iff]
    · rintro ⟨⟨h, l⟩, _⟩
      exact ⟨⟨extra_vanishes _ h, end_vanishes _ l⟩, trivial⟩
    · rintro ⟨⟨h, l⟩, r⟩
      exact ⟨⟨extra_vanishes _ h, end_vanishes _ l⟩, end_vanishes _ r⟩
  · change longs q.ys + (if q.d then 0 else (long q.right).toNat) = 0 →
      extra q.ys + (if q.d then 0 else q.right - 1) = 0
    cases q.d <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_eq_zero_iff]
    · rintro ⟨h, r⟩
      exact ⟨extra_vanishes _ h, end_vanishes _ r⟩
    · rintro ⟨h, _⟩
      exact ⟨extra_vanishes _ h, trivial⟩

private def Counts (α : Type) (n : ℕ) := Finite α ∧ Nat.card α = n

private theorem counts_empty {α : Type} (h : ∀ _ : α, False) : Counts α 0 := by
  let _ : IsEmpty α := ⟨h⟩
  exact ⟨inferInstance, Nat.card_of_isEmpty⟩

private theorem counts_one {α : Type} (x : α) (h : ∀ y : α, y = x) : Counts α 1 := by
  let _ : Subsingleton α := ⟨fun y z => (h y).trans (h z).symm⟩
  exact ⟨inferInstance, Nat.card_of_subsingleton x⟩

private theorem counts_equiv {α β : Type} {n : ℕ}
    (f : α ≃ β) (h : Counts α n) : Counts β n := by
  let _ := h.1
  exact ⟨Finite.of_equiv _ f, (Nat.card_congr f).symm.trans h.2⟩

private theorem counts_sum {α β : Type} {m n : ℕ}
    (h : Counts α m) (k : Counts β n) : Counts (α ⊕ β) (m + n) := by
  let _ := h.1
  let _ := k.1
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  exact ⟨inferInstance, by rw [Nat.card_sum, h.2, k.2]⟩

private abbrev Slots (a e : ℕ) := {z : List ℕ // z.length = a ∧ z.sum = e}

private def slotsEquiv (a e : ℕ) :
    Slots a (e+1) ⊕ Slots (a+1) e ≃ Slots (a+1) (e+1) where
  toFun
    | .inl ⟨xs, h⟩ => ⟨0 :: xs, by simp [h.1, h.2]⟩
    | .inr ⟨[], h⟩ => by simp at h
    | .inr ⟨x::xs, h⟩ =>
      ⟨(x+1) :: xs, by simp only [List.length_cons, List.sum_cons] at h ⊢; omega⟩
  invFun
    | ⟨[], h⟩ => by simp at h
    | ⟨0::xs, h⟩ => .inl ⟨xs, by simpa using h⟩
    | ⟨(x+1)::xs, h⟩ =>
      .inr ⟨x::xs, by simp only [List.length_cons, List.sum_cons] at h ⊢; omega⟩
  left_inv := by
    rintro (⟨xs, h⟩ | ⟨xs, h⟩)
    · rfl
    · cases xs with
      | nil => simp at h
      | cons x xs => rfl
  right_inv := by
    rintro ⟨xs, h⟩
    cases xs with
    | nil => simp at h
    | cons x xs => cases x <;> rfl

private theorem slots_count (a e : ℕ) : Counts (Slots a e) (a.multichoose e) := by
  induction a generalizing e with
  | zero =>
    cases e with
    | zero =>
      rw [Nat.multichoose_zero_right]
      exact counts_one (α := Slots 0 0) ⟨[], rfl, rfl⟩ fun y => Subtype.ext (List.length_eq_zero_iff.mp y.2.1)
    | succ e =>
      rw [Nat.multichoose_zero_succ]
      apply counts_empty
      rintro ⟨xs, hx, hs⟩
      rw [List.length_eq_zero_iff.mp hx] at hs
      simp at hs
  | succ a ih =>
    induction e with
    | zero =>
      rw [Nat.multichoose_zero_right]
      refine counts_one ⟨List.replicate (a+1) 0, by simp⟩ ?_
      rintro ⟨xs, hx, hs⟩
      apply Subtype.ext
      change xs = List.replicate (a+1) 0
      rw [← hx]
      clear hx
      induction xs with
      | nil => rfl
      | cons x xs ih' =>
        simp only [List.sum_cons, Nat.add_eq_zero_iff] at hs
        rw [List.length_cons, List.replicate_succ, ← ih' hs.2, hs.1]
    | succ e ih' =>
      rw [Nat.multichoose_succ_succ]
      exact counts_equiv (slotsEquiv a e) (counts_sum (ih _) ih')

/-- The first list contains excesses of prescribed long runs. The second
lists all internal run lengths minus one, including zeros. -/
private abbrev Row (a t v e : ℕ) :=
  {z : List ℕ × List ℕ // z.1.length = a ∧ z.2.length = t ∧
    longs z.2 = v ∧ z.1.sum + extra z.2 = e}

private def noInternal (a e : ℕ) : Slots a e ≃ Row a 0 0 e where
  toFun := fun ⟨xs, hx, hs⟩ => ⟨(xs, []), hx, rfl, rfl, by simpa [extra] using hs⟩
  invFun := by
    rintro ⟨⟨xs, ys⟩, hx, hy, _, hs⟩
    change ys.length = 0 at hy
    change xs.sum + extra ys = e at hs
    exact ⟨xs, hx, by simpa [List.length_eq_zero_iff.mp hy, extra] using hs⟩
  left_inv := by intro z; rfl
  right_inv := by
    rintro ⟨⟨xs, ys⟩, hx, hy, hv, hs⟩
    cases ys with
    | nil => rfl
    | cons y ys => simp at hy

private def noLong (a t e : ℕ) : Row a t 0 e ≃ Row a (t+1) 0 e where
  toFun := fun ⟨⟨xs, ys⟩, h⟩ => ⟨(xs, 0::ys), by simpa using h⟩
  invFun
    | ⟨(xs, []), h⟩ => by simp at h
    | ⟨(xs, 0::ys), h⟩ => ⟨(xs, ys), by simpa using h⟩
    | ⟨(xs, (_+1)::ys), h⟩ => by simp at h
  left_inv := by rintro ⟨⟨xs, ys⟩, h⟩; rfl
  right_inv := by
    rintro ⟨⟨xs, ys⟩, h⟩
    cases ys with
    | nil => simp at h
    | cons y ys => cases y with
      | zero => rfl
      | succ y => simp at h

private def nextRow (a t v e : ℕ) :
    Row (a+1) t v e ⊕ Row a t (v+1) e ≃ Row a (t+1) (v+1) e where
  toFun
    | .inl ⟨([], ys), h⟩ => by simp at h
    | .inl ⟨(x::xs, ys), h⟩ =>
      ⟨(xs, (x+1)::ys), by simp only [List.length_cons, List.sum_cons, longs_succ_cons,
        extra_succ_cons] at h ⊢; omega⟩
    | .inr ⟨(xs, ys), h⟩ => ⟨(xs, 0::ys), by simpa using h⟩
  invFun
    | ⟨(xs, []), h⟩ => by simp at h
    | ⟨(xs, 0::ys), h⟩ => .inr ⟨(xs, ys), by simpa using h⟩
    | ⟨(xs, (x+1)::ys), h⟩ =>
      .inl ⟨(x::xs, ys), by simp only [List.length_cons, List.sum_cons, longs_succ_cons,
        extra_succ_cons] at h ⊢; omega⟩
  left_inv := by
    rintro (⟨⟨xs, ys⟩, h⟩ | ⟨⟨xs, ys⟩, h⟩)
    · cases xs with
      | nil => simp at h
      | cons x xs => rfl
    · rfl
  right_inv := by
    rintro ⟨⟨xs, ys⟩, h⟩
    cases ys with
    | nil => simp at h
    | cons y ys => cases y <;> rfl

private theorem row_count (a t v e : ℕ) :
    Counts (Row a t v e) (t.choose v * (v+a).multichoose e) := by
  induction t generalizing a v with
  | zero =>
    cases v with
    | zero =>
      simp only [Nat.choose_zero_right, one_mul, zero_add]
      exact counts_equiv (noInternal a e) (slots_count a e)
    | succ v =>
      rw [Nat.choose_zero_succ, zero_mul]
      apply counts_empty
      rintro ⟨⟨xs, ys⟩, _, hy, hv, _⟩
      change ys.length = 0 at hy
      change longs ys = v+1 at hv
      simp [List.length_eq_zero_iff.mp hy, longs] at hv
  | succ t ih =>
    cases v with
    | zero =>
      rw [Nat.choose_zero_right]
      exact counts_equiv (noLong a t e) (by simpa using ih a 0)
    | succ v =>
      rw [Nat.choose_succ_succ, add_mul]
      apply counts_equiv (nextRow a t v e)
      apply counts_sum
      · rw [show v+1+a = v+(a+1) by omega]
        exact ih _ _
      · exact ih _ _

private def emit : ℕ → List ℕ
  | 0 => []
  | k+1 => [k]

private def xEnd (d : Bool) (l r : ℕ) := emit l ++ if d then emit r else []
private def yEnd (d : Bool) (r : ℕ) := if d then [] else emit r

private theorem emit_len (n : ℕ) : (emit n).length = (long n).toNat := by
  cases n <;> simp [emit, long]
private theorem emit_sum (n : ℕ) : (emit n).sum = n - 1 := by
  cases n <;> simp [emit]

private theorem xEnd_len (d : Bool) (l r : ℕ) :
    (xEnd d l r).length = (long l).toNat + (if d then (long r).toNat else 0) := by
  cases d <;> simp [xEnd, emit_len]
private theorem yEnd_len (d : Bool) (r : ℕ) :
    (yEnd d r).length = (if d then 0 else (long r).toNat) := by
  cases d <;> simp [yEnd, emit_len]
private theorem xEnd_sum (d : Bool) (l r : ℕ) :
    (xEnd d l r).sum = l - 1 + (if d then r - 1 else 0) := by
  cases d <;> simp [xEnd, emit_sum]
private theorem yEnd_sum (d : Bool) (r : ℕ) :
    (yEnd d r).sum = (if d then 0 else r - 1) := by
  cases d <;> simp [yEnd, emit_sum]

private theorem emit_inj {l r : ℕ} {xs ys : List ℕ} (hl : long l = long r)
    (h : emit l ++ xs = emit r ++ ys) : l = r ∧ xs = ys := by
  cases l <;> cases r <;> simp_all [emit, long]

private theorem ends_inj {d : Bool} {l r l' r' : ℕ}
    (ha : long l = long l') (hb : long r = long r')
    (hx : xEnd d l r = xEnd d l' r') (hy : yEnd d r = yEnd d r') :
    l = l' ∧ r = r' := by
  obtain ⟨h, k⟩ := emit_inj ha hx
  refine ⟨h, ?_⟩
  have hr : emit r = emit r' := by
    cases d
    · exact hy
    · exact k
  exact (emit_inj (xs := []) (ys := []) hb (by rw [hr])).1

private theorem readEmit (a : Bool) (xs : List ℕ) (n : ℕ) (h : xs.length = a.toNat + n) :
    ∃ (l : ℕ) (ys : List ℕ), long l = a ∧ ys.length = n ∧ emit l ++ ys = xs := by
  cases a with
  | false => exact ⟨0, xs, rfl, by simpa using h, rfl⟩
  | true =>
    cases xs with
    | nil => simp at h; omega
    | cons x xs =>
      exact ⟨x+1, xs, by simp [long], by simp at h; omega, rfl⟩

private theorem lastEmit (b : Bool) (ys : List ℕ) (h : ys.length = b.toNat) :
    ∃ r, long r = b ∧ emit r = ys := by
  obtain ⟨r, zs, hr, hz, he⟩ := readEmit b ys 0 h
  exact ⟨r, hr, by simpa [List.length_eq_zero_iff.mp hz] using he⟩

private theorem ends_surj (d a b : Bool) (xs ys : List ℕ)
    (hx : xs.length = a.toNat + (if d then b.toNat else 0))
    (hy : ys.length = (if d then 0 else b.toNat)) :
    ∃ l r, long l = a ∧ long r = b ∧ xEnd d l r = xs ∧ yEnd d r = ys := by
  cases d with
  | false =>
    obtain ⟨l, hl, hxl⟩ := lastEmit a xs hx
    obtain ⟨r, hr, hyr⟩ := lastEmit b ys hy
    exact ⟨l, r, hl, hr, by simpa [xEnd] using hxl, hyr⟩
  | true =>
    obtain ⟨l, zs, hl, hz, hxl⟩ := readEmit a xs _ hx
    obtain ⟨r, hr, he⟩ := lastEmit b zs hz
    exact ⟨l, r, hl, hr, by simpa [xEnd, he] using hxl, (List.length_eq_zero_iff.mp hy).symm⟩

private abbrev Rows (p : Profile) :=
  Row (p.a.toNat + if p.d then p.b.toNat else 0) p.t p.v p.e ×
    Row (if p.d then 0 else p.b.toNat) p.u p.w p.f

private def toRows (p : Profile) (q : {q : Runs // q.profile = p}) : Rows p :=
  (⟨(xEnd q.val.d q.val.left q.val.right, q.val.xs), by
      rcases q with ⟨q, rfl⟩
      refine ⟨xEnd_len _ _ _, rfl, rfl, ?_⟩
      simp only [Runs.profile, xEnd_sum]
      omega⟩,
   ⟨(yEnd q.val.d q.val.right, q.val.ys), by
      rcases q with ⟨q, rfl⟩
      refine ⟨yEnd_len _ _, q.ok, rfl, ?_⟩
      simp only [Runs.profile, yEnd_sum]
      omega⟩)

private theorem toRows_inj (p : Profile) : Function.Injective (toRows p) := by
  rintro ⟨q, hq⟩ ⟨r, hr⟩ h
  have hp := hq.trans hr.symm
  have hs : q.s = r.s := congrArg Profile.s hp
  have hd : q.d = r.d := congrArg Profile.d hp
  have ha : long q.left = long r.left := congrArg Profile.a hp
  have hb : long q.right = long r.right := congrArg Profile.b hp
  have hx : xEnd q.d q.left q.right = xEnd r.d r.left r.right :=
    congrArg (fun z : Rows p => z.1.val.1) h
  have hy : yEnd q.d q.right = yEnd r.d r.right :=
    congrArg (fun z : Rows p => z.2.val.1) h
  rw [hd] at hx hy
  obtain ⟨hl, hr'⟩ := ends_inj ha hb hx hy
  exact Subtype.ext (Runs.ext hs hd hl hr'
    (congrArg (fun z : Rows p => z.1.val.2) h) (congrArg (fun z : Rows p => z.2.val.2) h))

private theorem toRows_surj (p : Profile) : Function.Surjective (toRows p) := by
  rintro ⟨⟨⟨xl, xs⟩, hxl, hxs, hv, he⟩, ⟨⟨yl, ys⟩, hyl, hys, hw, hf⟩⟩
  change xs.length = p.t at hxs
  change ys.length = p.t + p.d.toNat at hys
  change xl.sum + extra xs = p.e at he
  change yl.sum + extra ys = p.f at hf
  obtain ⟨l, r, ha, hb, hx, hy⟩ := ends_surj p.d p.a p.b xl yl hxl hyl
  rw [← hx, xEnd_sum] at he
  rw [← hy, yEnd_sum] at hf
  let q : Runs := ⟨p.s, p.d, l, r, xs, ys, by rw [hxs, hys]⟩
  have hq : q.profile = p := by
    refine Profile.ext rfl rfl hxs ha hb hv hw ?_ ?_
    · change extra xs + (l - 1) + (if p.d then r - 1 else 0) = p.e
      omega
    · change extra ys + (if p.d then 0 else r - 1) = p.f
      omega
  exact ⟨⟨q, hq⟩, Prod.ext (Subtype.ext (Prod.ext hx rfl)) (Subtype.ext (Prod.ext hy rfl))⟩

/-- The counting formula holds even for inconsistent numerical parameters.
Both sides then vanish. -/
theorem fibre_card_all (p : Profile) :
    Nat.card {q : Runs // q.profile = p} = p.size := by
  rw [Nat.card_eq_of_bijective (toRows p) ⟨toRows_inj p, toRows_surj p⟩]
  unfold Rows
  rw [Nat.card_prod, (row_count _ _ _ _).2, (row_count _ _ _ _).2]
  unfold Profile.size Profile.x Profile.y
  rw [Nat.add_assoc p.v]
  ring

theorem fibre_card (p : Profile) (_hp : p.valid) :
    Nat.card {q : Runs // q.profile = p} = p.size := fibre_card_all p

end B3
