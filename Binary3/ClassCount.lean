module
public import Binary3.RunWords
public import Binary3.Fibres
public import Binary3.Equivalence

@[expose] public section

/-!
Count distinct sets of words, with the equivalence relation specified
directly by the overlapping factor counts of lengths one through three.
-/

namespace B3

def cls (w : List Bool) : Set (List Bool) := {z | z.length = w.length ∧ Same w z}

/-- The sets themselves are counted, so their choice of representative
does not contribute to the count. -/
abbrev ClassSets (r n : ℕ) :=
  {S : Set (List Bool) // (∃ w, w.length = n ∧ cls w = S) ∧ Nat.card S = r}

noncomputable def classes (r n : ℕ) := Nat.card (ClassSets r n)

private theorem letter_occ (b : Bool) (w : List Bool) :
    0 < occ [b] w ↔ b ∈ w := by
  induction w with
  | nil => simp [occ]
  | cons a as ih =>
    by_cases h : a = b
    · subst a
      simp [occ]
    · simpa [occ,h,Ne.symm h] using ih

private theorem same_mem {w z : List Bool} (h : Same w z) (b : Bool) :
    b ∈ w ↔ b ∈ z := by
  rw [← letter_occ, ← letter_occ b z, h [b] (by simp) (by simp)]

/-- A missing symbol forces a singleton class, also for the empty word. -/
theorem singleton_of_not_mixed (w : List Bool) (h : ¬Mixed w) : Nat.card (cls w) = 1 := by
  obtain ⟨b,hb⟩ : ∃ b : Bool, b ∉ w := by
    by_cases e : true ∈ w
    · exact ⟨false,fun hf => h ⟨e,hf⟩⟩
    · exact ⟨true,e⟩
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨w,rfl,fun _ _ _ => rfl⟩, ?_⟩
  rintro ⟨z,hz,hs⟩
  apply Subtype.ext
  change z = w
  have hw : ∀ c ∈ w, c = !b := by
    intro c hc
    exact Bool.eq_not_of_ne (fun e => hb (e ▸ hc))
  have hz' : ∀ c ∈ z, c = !b := fun c hc => hw c ((same_mem hs c).mpr hc)
  exact (List.eq_replicate_iff.mpr ⟨hz,hz'⟩).trans (List.eq_replicate_of_mem hw).symm

private def family (p : Profile) : Set (List Bool) :=
  {w | ∃ q : Runs, q.profile = p ∧ q.word = w}

private theorem family_card (p : Profile) (hp : p.valid) : Nat.card (family p) = p.size := by
  let f : {q : Runs // q.profile = p} → family p :=
    fun q => ⟨q.val.word,q.val,q.property,rfl⟩
  rw [← fibre_card p hp]
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro q u h
    exact Subtype.ext (word_inj (congrArg Subtype.val h))
  · rintro ⟨w,q,hq,rfl⟩
    exact ⟨⟨q,hq⟩,rfl⟩

private theorem cls_word (q : Runs) : cls q.word = family q.profile := by
  ext z
  constructor
  · rintro ⟨_,hs⟩
    obtain ⟨ht,hf⟩ := word_mixed q
    obtain ⟨u,rfl⟩ := word_surj z ⟨(same_mem hs true).mp ht,(same_mem hs false).mp hf⟩
    exact ⟨u, ((same_iff q u).mp hs).symm, rfl⟩
  · rintro ⟨u,h,rfl⟩
    exact ⟨by rw [word_length,word_length,h],(same_iff q u).mpr h.symm⟩

private theorem witness_of_hit {p : Profile} {r n : ℕ} (hr : 2 ≤ r) (hp : p.hit r n) :
    ∃ q : Runs, q.profile = p := by
  have h : 0 < Nat.card {q : Runs // q.profile = p} := by
    rw [fibre_card p hp.1,hp.2.1]
    omega
  obtain ⟨⟨q,hq⟩⟩ := (Nat.card_pos_iff.mp h).1
  exact ⟨q,hq⟩

/-- For every length, the profile count gives the exact number of
equivalence classes of any prescribed size at least two. -/
theorem classes_eq {r : ℕ} (hr : 2 ≤ r) (n : ℕ) : classes r n = count r n := by
  let f : profiles r n → ClassSets r n := fun ⟨p,hp⟩ => by
    refine ⟨family p,?_,(family_card p hp.1).trans hp.2.1⟩
    obtain ⟨q,hq⟩ := witness_of_hit hr hp
    exact ⟨q.word,by rw [word_length,hq,hp.2.2],by rw [cls_word,hq]⟩
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨p,hp⟩ ⟨v,hv⟩ h
    have he : family p = family v := congrArg Subtype.val h
    obtain ⟨q,hq⟩ := witness_of_hit hr hp
    have hm : q.word ∈ family p := ⟨q,hq,rfl⟩
    rw [he] at hm
    obtain ⟨u,hu,hw⟩ := hm
    obtain rfl := word_inj hw
    exact Subtype.ext (hq.symm.trans hu)
  · rintro ⟨S,⟨w,hw,rfl⟩,hc⟩
    have hm : Mixed w := by
      by_contra h
      rw [singleton_of_not_mixed w h] at hc
      omega
    obtain ⟨q,rfl⟩ := word_surj w hm
    have hv := profile_valid q
    rw [cls_word, family_card q.profile hv] at hc
    rw [word_length] at hw
    exact ⟨⟨q.profile,hv,hc,hw⟩,Subtype.ext (cls_word q).symm⟩

end B3
