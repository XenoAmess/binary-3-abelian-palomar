module
public import Binary3.Words

@[expose] public section

/-!
The binary alphabet forces successive runs to alternate. We first use
one list of lengths minus one, then split its interior by parity.
-/

namespace B3

private def expand (s : Bool) : List ℕ → List Bool
  | [] => []
  | k :: ks => block s k ++ expand (!s) ks

private theorem first_unique {s : Bool} {k m : ℕ} {ks ms : List ℕ}
    (h : List.replicate k s ++ expand (!s) ks =
      List.replicate m s ++ expand (!s) ms) :
    k = m ∧ expand (!s) ks = expand (!s) ms := by
  induction k generalizing m with
  | zero =>
    cases m with
    | zero => simpa using h
    | succ m => cases ks <;> simp [expand, block, List.replicate_succ] at h
  | succ k ih =>
    cases m with
    | zero => cases ms <;> simp [expand, block, List.replicate_succ] at h
    | succ m =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      exact ⟨congrArg Nat.succ (ih h).1, (ih h).2⟩

private theorem expand_inj {s t : Bool} {k m : ℕ} {ks ms : List ℕ}
    (h : expand s (k :: ks) = expand t (m :: ms)) :
    s = t ∧ k = m ∧ ks = ms := by
  induction ks generalizing s t k m ms with
  | nil =>
    change s :: (List.replicate k s ++ expand (!s) []) =
      t :: (List.replicate m t ++ expand (!t) ms) at h
    obtain ⟨rfl,h₁⟩ := List.cons.inj h
    obtain ⟨rfl,h₂⟩ := first_unique h₁
    cases ms <;> simp [expand, block, List.replicate_succ] at h₂ ⊢
  | cons a as ih =>
    change s :: (List.replicate k s ++ expand (!s) (a :: as)) =
      t :: (List.replicate m t ++ expand (!t) ms) at h
    obtain ⟨rfl,h₁⟩ := List.cons.inj h
    obtain ⟨rfl,h₂⟩ := first_unique h₁
    cases ms with
    | nil => simp [expand, block, List.replicate_succ] at h₂
    | cons b bs =>
      obtain ⟨_,rfl,rfl⟩ := ih h₂
      exact ⟨rfl,rfl,rfl⟩

private theorem expand_surj (s : Bool) (w : List Bool) :
    ∃ k ks, expand s (k :: ks) = s :: w := by
  induction w generalizing s with
  | nil => exact ⟨0,[],rfl⟩
  | cons t w ih =>
    obtain ⟨k,ks,h⟩ := ih t
    by_cases e : t = s
    · subst t
      exact ⟨k+1,ks,congrArg (List.cons s) h⟩
    · rw [Bool.eq_not_of_ne e] at h ⊢
      exact ⟨0,k::ks,congrArg (List.cons s) h⟩

private def inter (r : ℕ) : List ℕ → List ℕ → List ℕ
  | x::xs, y::ys => y :: x :: inter r xs ys
  | [], y::_ => [y,r]
  | _, _ => [r]

private theorem inter_ne (r : ℕ) (xs ys : List ℕ) : inter r xs ys ≠ [] := by
  cases xs <;> cases ys <;> simp [inter]

private theorem inter_inj {d d' : Bool} {r r' : ℕ} {xs ys xs' ys' : List ℕ}
    (ok : ys.length = xs.length + d.toNat)
    (ok' : ys'.length = xs'.length + d'.toNat)
    (h : inter r xs ys = inter r' xs' ys') :
    d = d' ∧ r = r' ∧ xs = xs' ∧ ys = ys' := by
  have bd := Bool.toNat_le d
  have bd' := Bool.toNat_le d'
  induction xs generalizing ys xs' ys' with
  | nil =>
    cases xs' <;> cases ys <;> cases ys' <;>
      simp [inter, inter_ne] at h ok ok' ⊢ <;> try omega
    · cases d <;> cases d' <;> simp [h] at ok ok' ⊢
    · rename_i y ys z zs
      have ey : ys = [] := List.length_eq_zero_iff.mp (by omega)
      have ez : zs = [] := List.length_eq_zero_iff.mp (by omega)
      cases d <;> cases d' <;> simp [h,ey,ez] at ok ok' ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp only [List.length_nil,List.length_cons] at ok; omega
    | cons y ys =>
      cases xs' with
      | nil =>
        cases ys' <;> simp [inter, inter_ne] at h
      | cons z zs =>
        cases ys' with
        | nil => simp only [List.length_nil,List.length_cons] at ok'; omega
        | cons v vs =>
          simp only [inter, List.cons.injEq] at h
          obtain ⟨rfl,rfl,h₁⟩ := h
          simp only [List.length_cons] at ok ok'
          obtain ⟨rfl,rfl,rfl,rfl⟩ := ih (ys := ys) (by omega) (by omega) h₁
          exact ⟨rfl,rfl,rfl,rfl⟩

private theorem inter_surj (k : ℕ) (ks : List ℕ) :
    ∃ (d : Bool) (r : ℕ) (xs ys : List ℕ),
      ys.length = xs.length + d.toNat ∧ inter r xs ys = k :: ks := by
  match ks with
  | [] => exact ⟨false,k,[],[],rfl,rfl⟩
  | [r] => exact ⟨true,r,[],[k],rfl,rfl⟩
  | x :: z :: zs =>
    obtain ⟨d,r,xs,ys,ok,h⟩ := inter_surj z zs
    exact ⟨d,r,x::xs,k::ys,by simp only [List.length_cons]; omega,
      by rw [inter,h]⟩

private theorem expand_inter (s d : Bool) (r : ℕ) (xs ys : List ℕ)
    (ok : ys.length = xs.length + d.toNat) :
    expand (!s) (inter r xs ys) = inside s xs ys ++ block (if d then s else !s) r := by
  induction xs generalizing ys with
  | nil =>
    cases d <;> cases ys <;> simp [inter,expand,inside] at ok ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp only [List.length_nil,List.length_cons] at ok; omega
    | cons y ys =>
      simp only [List.length_cons] at ok
      simp [inter,expand,inside,ih ys (by omega)]

private theorem word_expand (q : Runs) :
    q.word = expand q.s (q.left :: inter q.right q.xs q.ys) := by
  rw [Runs.word,expand,expand_inter q.s q.d q.right q.xs q.ys q.ok,List.append_assoc]

theorem word_mixed (q : Runs) : Mixed q.word := by
  rw [word_expand]
  have h := inter_ne q.right q.xs q.ys
  cases e : inter q.right q.xs q.ys with
  | nil => exact (h e).elim
  | cons k ks =>
    cases q.s <;> simp [Mixed,expand,block]

theorem word_inj : Function.Injective Runs.word := by
  rintro ⟨s,d,l,r,xs,ys,ok⟩ ⟨s',d',l',r',xs',ys',ok'⟩ h
  rw [word_expand,word_expand] at h
  dsimp only at h
  obtain ⟨rfl,rfl,h₁⟩ := expand_inj h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := inter_inj ok ok' h₁
  rfl

theorem word_surj (w : List Bool) (h : Mixed w) : ∃ q : Runs, q.word = w := by
  cases w with
  | nil => simp [Mixed] at h
  | cons s w =>
    obtain ⟨l,ks,h₁⟩ := expand_surj s w
    cases ks with
    | nil =>
      rw [← h₁] at h
      cases s <;> simp [Mixed,expand,block] at h
    | cons k ks =>
      obtain ⟨d,r,xs,ys,ok,h₂⟩ := inter_surj k ks
      refine ⟨⟨s,d,l,r,xs,ys,ok⟩,?_⟩
      rw [word_expand]
      dsimp only
      rw [h₂,h₁]

private theorem total_runs (xs : List ℕ) : xs.sum = longs xs + extra xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [longs,extra,long] at ih ⊢ <;> omega

private theorem inside_length (s d : Bool) (xs ys : List ℕ)
    (ok : ys.length = xs.length + d.toNat) :
    (inside s xs ys).length = xs.length + ys.length + xs.sum + ys.sum := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have bd := Bool.toNat_le d
      simp only [List.length_nil,List.length_cons] at ok
      have ey : ys = [] := List.length_eq_zero_iff.mp (by omega)
      simp [inside,block,ey,Nat.add_comm]
  | cons x xs ih =>
    cases ys with
    | nil => simp only [List.length_nil,List.length_cons] at ok; omega
    | cons y ys =>
      simp only [List.length_cons] at ok
      simp only [inside, List.length_append, List.length_cons, List.sum_cons,
        ih ys (by omega), block, List.length_replicate]
      omega

private theorem long_split (k : ℕ) : k = (long k).toNat + (k - 1) := by
  cases k <;> simp [long, Nat.add_comm]

theorem word_length (q : Runs) : q.word.length = q.profile.len := by
  obtain ⟨s,d,l,r,xs,ys,ok⟩ := q
  have hl := long_split l
  have hr := long_split r
  have hi := inside_length s d xs ys ok
  cases d <;>
    simp [Runs.word, block, hi, total_runs, Runs.profile, Profile.len, Profile.u,
      Profile.x, Profile.y] at ok ⊢ <;> omega

end B3
