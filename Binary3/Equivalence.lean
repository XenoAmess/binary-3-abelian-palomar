module
public import Binary3.Words

@[expose] public section

namespace B3

namespace Factor

/-- An occurrence anchored at the left end. -/
def front (u w : List Bool) := if w.take u.length = u then 1 else 0

private theorem occ_step (u : List Bool) (b : Bool) (bs : List Bool) :
    occ u (b::bs) = front u (b::bs) + occ u bs := rfl

theorem left_sum (a : Bool) (u w : List Bool) :
    occ (a::u) w = front (a::u) w + occ (false::a::u) w + occ (true::a::u) w := by
  induction w with
  | nil => simp [occ, front]
  | cons b bs ih =>
    have hv : front (false::a::u) (b::bs) + front (true::a::u) (b::bs) =
        front (a::u) bs := by cases b <;> simp [front]
    rw [occ_step, occ_step, occ_step]
    omega

private theorem front_append (u w z : List Bool) (h : u.length ≤ w.length) :
    front u (w ++ z) = front u w := by
  simp only [front, List.take_append_of_le_length h]

theorem right_one (a : Bool) (w : List Bool) :
    occ [a] w = front [a] w.reverse + occ [a,false] w + occ [a,true] w := by
  induction w with
  | nil => simp [occ, front]
  | cons b bs ih =>
    rcases bs with _|⟨c,cs⟩
    · simp [occ, front]
    have hv : front [a,false] (b::c::cs) + front [a,true] (b::c::cs) =
        front [a] (b::c::cs) := by cases c <;> simp [front]
    rw [List.reverse_cons, front_append _ _ _ (by simp), occ_step [a],
        occ_step [a,false], occ_step [a,true]]
    omega

theorem right_two (a b : Bool) (w : List Bool) :
    occ [a,b] w = front [b,a] w.reverse + occ [a,b,false] w + occ [a,b,true] w := by
  induction w with
  | nil => simp [occ, front]
  | cons c cs ih =>
    rcases cs with _|⟨d,_|⟨e,es⟩⟩
    · simp [occ, front]
    · simp [occ, front, and_comm]
    have hv : front [a,b,false] (c::d::e::es) + front [a,b,true] (c::d::e::es) =
        front [a,b] (c::d::e::es) := by cases e <;> simp [front]
    rw [List.reverse_cons, front_append _ _ _ (by simp), occ_step [a,b],
        occ_step [a,b,false], occ_step [a,b,true]]
    omega

private theorem front_split (a : Bool) (w : List Bool) (hw : 2 ≤ w.length) :
    front [a] w = front [a,false] w + front [a,true] w := by
  rcases w with _|⟨c,_|⟨d,ds⟩⟩
  · simp at hw
  · simp at hw
  cases d <;> simp [front]

structure Sig where
  single : ℕ
  double : ℕ
  triple : ℕ
  first : ℕ
  firstPair : ℕ
  last : ℕ
  lastPair : ℕ

def readWord (w : List Bool) (c : Bool) : Sig :=
  ⟨occ [c] w, occ [c,c] w, occ [c,c,c] w, front [c] w, front [c,c] w,
   front [c] w.reverse, front [c,c] w.reverse⟩

/-- Left and right extension identities recover all nonconstant factors.
Only the three constant factors and two end tests at each end are needed
for each letter. -/
theorem sufficient (w z : List Bool) (hw : 2 ≤ w.length) (hz : 2 ≤ z.length) :
    Same w z ↔ ∀ c, readWord w c = readWord z c := by
  simp only [readWord, Sig.mk.injEq]
  constructor
  · intro h c
    have h₁ (a : Bool) := h [a] (by simp) (by simp)
    have h₂ (a b : Bool) := h [a,b] (by simp) (by simp)
    have h₃ (a b d : Bool) := h [a,b,d] (by simp) (by simp)
    refine ⟨h₁ _, h₂ _ _, h₃ _ _ _, ?_, ?_, ?_, ?_⟩
    · have h₀ := left_sum c [] w
      rw [h₁, h₂, h₂] at h₀
      have := left_sum c [] z
      omega
    · have h₀ := left_sum c [c] w
      rw [h₂, h₃, h₃] at h₀
      have := left_sum c [c] z
      omega
    · have h₀ := right_one c w
      rw [h₁, h₂, h₂] at h₀
      have := right_one c z
      omega
    · have h₀ := right_two c c w
      rw [h₂, h₃, h₃] at h₀
      have := right_two c c z
      omega
  · intro h
    have pairs (a b : Bool) : occ [a,b] w = occ [a,b] z ∧ front [a,b] w = front [a,b] z := by
      obtain ⟨_, _, _, _, _, _, _⟩ := h a
      have := right_one a w
      have := right_one a z
      have := front_split a w hw
      have := front_split a z hz
      cases a <;> cases b <;> omega
    have head_doubled (a b : Bool) : occ [a,a,b] w = occ [a,a,b] z := by
      obtain ⟨_, _, _, _, _, _, _⟩ := h a
      have := right_two a a w
      have := right_two a a z
      cases a <;> cases b <;> omega
    have triples (a b c : Bool) : occ [a,b,c] w = occ [a,b,c] z := by
      have := left_sum b [c] w
      have := left_sum b [c] z
      have := pairs b c
      have := head_doubled b c
      cases a <;> cases b <;> omega
    intro u lo hi
    rcases u with _|⟨a,_|⟨b,_|⟨c,_|⟨d,ds⟩⟩⟩⟩
    · simp at lo
    · exact (h a).1
    · exact (pairs a b).1
    · exact triples a b c
    · simp only [List.length_cons] at hi
      omega

private def nextBit (s : Bool) (w : List Bool) : Prop :=
  w = [] ∨ ∃ zs, w = (!s) :: zs

private theorem next_block (s : Bool) (k : ℕ) (w : List Bool) :
    nextBit (!s) (block s k ++ w) := by
  right
  simp [block, List.replicate_succ]

private theorem front_const (s c : Bool) (w : List Bool) (hw : nextBit s w)
    (j k : ℕ) (hj : j ≤ 2) :
    front (block c j) (block s k ++ w) = if s = c ∧ j ≤ k then 1 else 0 := by
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  by_cases hc : s = c
  · subst c
    rcases hw with rfl|⟨zs,rfl⟩ <;>
      rcases hj' with rfl|rfl|rfl <;> rcases k with _|_|k <;>
      simp [front, block, List.replicate_succ]
  · rcases hj' with rfl|rfl|rfl <;> simp [front, block, List.replicate_succ, hc]

/-- A constant factor cannot cross a change of letter. The left run
contributes its length minus the factor length plus one, truncated at zero. -/
private theorem count_const (s c : Bool) (w : List Bool) (hw : nextBit s w)
    (j k : ℕ) (hj : j ≤ 2) :
    occ (block c j) (block s k ++ w) =
    (if s = c then k + 1 - j else 0) + occ (block c j) w := by
  induction k with
  | zero =>
    change occ _ (s :: w) = _
    rw [occ_step]
    have he := front_const s c w hw j 0 hj
    change front (block c j) (s :: w) = _ at he
    rw [he]
    by_cases hsc : s = c
    · simp only [hsc, ↓reduceIte, true_and]
      split <;> omega
    · simp [hsc]
  | succ k ih =>
    have he := front_const s c w hw j (k+1) hj
    change front (block c j) (s :: (block s k ++ w)) = _ at he
    change occ _ (s :: (block s k ++ w)) = _
    rw [occ_step, he, ih]
    by_cases hsc : s = c
    · simp only [hsc, ↓reduceIte, true_and]
      split <;> omega
    · simp [hsc]

def finalBit (s d : Bool) := if d then s else !s

private theorem after_left {s d : Bool} {xs ys : List ℕ}
    (h : ys.length = xs.length + d.toNat) (r : ℕ) :
    nextBit s (inside s xs ys ++ block (finalBit s d) r) := by
  right
  cases ys with
  | nil =>
    cases d
    · cases xs <;> simp [inside, finalBit, block, List.replicate_succ]
    · simp at h
  | cons y ys =>
    cases xs <;> simp [inside, block, List.replicate_succ]

private theorem before_right {s d : Bool} {xs ys : List ℕ}
    (h : ys.length = xs.length + d.toNat) (l : ℕ) :
    nextBit (finalBit s d) (block s l ++ inside s xs ys).reverse := by
  induction xs generalizing l ys with
  | nil =>
    right
    cases d <;> rcases ys with _|⟨y,ys⟩ <;> simp [inside, finalBit, block] at h ⊢ <;>
       simp [List.replicate_succ]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h; omega
    | cons y ys =>
      simp only [List.length_cons, Nat.succ_add, Nat.succ.injEq] at h
      have H := ih h x
      have hp : (block s x ++ inside s xs ys).reverse ≠ [] := by simp [block]
      obtain h'|⟨zs,h'⟩ := H
      · exact False.elim (hp h')
      right
      rw [inside, List.append_assoc (block (!s) y), ← List.append_assoc (block s l),
          List.reverse_append, h']
      simp

private def tally (j : ℕ) (xs : List ℕ) := (xs.map (fun k => k+1-j)).sum

private theorem one_run (s c : Bool) (j k : ℕ) (hj : j ≤ 2) :
    occ (block c j) (block s k) = if s = c then k + 1 - j else 0 := by
  simpa only [List.append_nil, occ, Nat.add_zero] using
    count_const s c [] (.inl rfl) j k hj

private theorem inner_count (s d c : Bool) (r j : ℕ) (hj : j ≤ 2)
    (xs ys : List ℕ) (h : ys.length = xs.length + d.toNat) :
    occ (block c j) (inside s xs ys ++ block (finalBit s d) r) =
    (if s = c then tally j xs else tally j ys) +
    (if finalBit s d = c then r + 1 - j else 0) := by
  induction xs generalizing ys with
  | nil =>
    cases d with
    | false =>
      simp at h
      subst ys
      simp [inside, tally, one_run _ _ _ _ hj]
    | true =>
      rcases ys with _|⟨y,ys⟩
      · simp at h
      simp at h
      subst ys
      have hn : nextBit (!s) (block s r) := by simpa using next_block s r []
      rw [inside]
      change occ _ (block (!s) y ++ block s r) = _
      rw [count_const _ _ _ hn _ _ hj, one_run _ _ _ _ hj]
      cases s <;> cases c <;> simp [tally, finalBit]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h; omega
    | cons y ys =>
      simp only [List.length_cons, Nat.succ_add, Nat.succ.injEq] at h
      rw [inside, List.append_assoc, List.append_assoc,
          count_const _ _ _ (next_block s x _) _ _ hj,
          count_const _ _ _ (after_left h r) _ _ hj, ih ys h]
      cases s <;> cases c <;> simp [tally, Nat.add_assoc]

private theorem whole_count (q : Runs) (c : Bool) (j : ℕ) (hj : j ≤ 2) :
    occ (block c j) q.word =
    (if q.s = c then q.left + 1 - j else 0) +
    ((if q.s = c then tally j q.xs else tally j q.ys) +
    (if finalBit q.s q.d = c then q.right + 1 - j else 0)) := by
  rw [Runs.word, List.append_assoc]
  exact (count_const _ _ _ (after_left q.ok q.right) _ _ hj).trans
    (congrArg (_ + ·) (inner_count q.s q.d c q.right j hj q.xs q.ys q.ok))

private theorem long_extra (k : ℕ) : (long k).toNat + (k-1) = k := by
  cases k <;> simp [long, Nat.add_comm]

private theorem tallies (xs : List ℕ) :
    tally 0 xs = xs.length + longs xs + extra xs ∧
    tally 1 xs = longs xs + extra xs ∧ tally 2 xs = extra xs := by
  induction xs with
  | nil => simp [tally, longs, extra]
  | cons x xs ih =>
    have h : longs (x::xs) = (long x).toNat + longs xs := by
      unfold longs
      rw [List.filter_cons]
      cases long x <;> simp [Nat.add_comm]
    rw [h]
    have hx := long_extra x
    simp only [tally, extra, List.length_cons, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem first_tests (s c : Bool) (k : ℕ) (w : List Bool) (h : nextBit s w) :
    front [c] (block s k ++ w) = (if s = c then 1 else 0) ∧
    front [c,c] (block s k ++ w) = (if s = c then (long k).toNat else 0) := by
  change front (block c 0) _ = _ ∧ front (block c 1) _ = _
  rw [front_const _ _ _ h _ _ (by decide), front_const _ _ _ h _ _ (by decide)]
  cases k <;> simp [long]

/-- If a letter has R runs, L long runs and E excess letters,
its constant factors have counts R + L + E, L + E and E. -/
def readProfile (p : Profile) (c : Bool) : Sig :=
  let nr := if p.s = c then p.t + 1 + p.d.toNat else p.u + (!p.d).toNat
  let nl := if p.s = c then p.x else p.y
  let ne := if p.s = c then p.e else p.f
  ⟨nr + nl + ne, nl + ne, ne,
   if p.s = c then 1 else 0, if p.s = c then p.a.toNat else 0,
   if finalBit p.s p.d = c then 1 else 0, if finalBit p.s p.d = c then p.b.toNat else 0⟩

theorem read_eq (q : Runs) (c : Bool) : readWord q.word c = readProfile q.profile c := by
  have hfirst := first_tests q.s c q.left _ (after_left q.ok q.right)
  have hlast := first_tests _ c q.right _ (before_right (s := q.s) q.ok q.left)
  have h₁ : q.word = block q.s q.left ++ (inside q.s q.xs q.ys ++
      block (finalBit q.s q.d) q.right) := List.append_assoc ..
  have h₂ : q.word.reverse = block (finalBit q.s q.d) q.right ++
      (block q.s q.left ++ inside q.s q.xs q.ys).reverse := by
    rw [Runs.word, List.reverse_append]; simp [block, finalBit]
  rw [← h₁] at hfirst
  rw [← h₂] at hlast
  simp only [readWord, readProfile, Sig.mk.injEq, hfirst.1, hfirst.2, hlast.1, hlast.2]
  have ha : occ [c] q.word = _ := whole_count q c 0 (by decide)
  have hb : occ [c,c] q.word = _ := whole_count q c 1 (by decide)
  have hd : occ [c,c,c] q.word = _ := whole_count q c 2 (by decide)
  rw [ha, hb, hd]
  obtain ⟨hx,hy,hz⟩ := tallies q.xs
  obtain ⟨hi,hj,hk⟩ := tallies q.ys
  rw [hx,hy,hz,hi,hj,hk]
  have hl := long_extra q.left
  have hr := long_extra q.right
  rcases q with ⟨s,d,l,r,xs,ys,h⟩
  cases s <;> cases d <;> cases c <;>
    simp [Runs.profile, Profile.x, Profile.y, Profile.u, finalBit] at h hl hr ⊢ <;> omega

private theorem bool_nat {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all

theorem reconstruct (p q : Profile)
    (h : ∀ c, readProfile p c = readProfile q c) : p = q := by
  rcases p with ⟨s,d,t,a,b,v,w,e,f⟩
  rcases q with ⟨s',d',t',a',b',v',w',e',f'⟩
  simp only [readProfile, Sig.mk.injEq] at h
  have hs : s' = s := by
    have he := (h s).2.2.2.1
    by_cases hu : s' = s
    · exact hu
    · simp [hu] at he
  subst s'
  have hd : d' = d := by
    have he := (h (finalBit s d)).2.2.2.2.2.1
    cases s <;> cases d <;> cases d' <;> simp [finalBit] at he ⊢
  subst d'
  have ha : a = a' := bool_nat (by simpa using (h s).2.2.2.2.1)
  have hb : b = b' := bool_nat (by simpa using (h (finalBit s d)).2.2.2.2.2.2)
  subst a' b'
  have hu := h s
  have hv := h (!s)
  simp [Profile.x, Profile.y, Profile.u] at hu hv ⊢
  omega

private theorem len_ge_two (q : Runs) : 2 ≤ q.word.length := by
  simp only [Runs.word, List.length_append, block, List.length_replicate]
  omega

end Factor

open Factor in
/-- For nonconstant binary words, the counts of all factors of lengths
one through three determine the run profile and conversely. -/
theorem same_iff (q p : Runs) : Same q.word p.word ↔ q.profile = p.profile := by
  rw [sufficient _ _ (len_ge_two q) (len_ge_two p)]
  simp only [read_eq]
  exact ⟨reconstruct _ _, fun h _ => by rw [h]⟩

end B3
