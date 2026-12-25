module
public import Binary3.Base

@[expose] public section

/-! Profiles with exactly one long run of each colour. Raising the length by
one adds a single profile per choice of starting letter and admissible run
pattern. The extra patterns are indexed by square and oblong numbers. -/

namespace B3
namespace Double

abbrev Root (r : ℕ) :=
  {jd : ℕ × Bool // jd.1 * (jd.1 + jd.2.toNat) = r}

theorem root_unique {r : ℕ} (hr : 2 ≤ r) : Subsingleton (Root r) := by
  constructor
  rintro ⟨⟨i, a⟩, hi⟩ ⟨⟨j, b⟩, hj⟩
  apply Subtype.ext
  change i * (i + a.toNat) = r at hi
  change j * (j + b.toNat) = r at hj
  have ia : a.toNat ≤ 1 := by cases a <;> decide
  have ib : b.toNat ≤ 1 := by cases b <;> decide
  have ij : i = j := by
    rcases lt_trichotomy i j with h|h|h
    · nlinarith [Nat.mul_le_mul_left i ia, Nat.mul_le_mul_right (i+1) h,
        Nat.mul_le_mul_left j h]
    · exact h
    · nlinarith [Nat.mul_le_mul_left j ib, Nat.mul_le_mul_right (j+1) h,
        Nat.mul_le_mul_left i h]
  subst j
  have hi0 : 0 < i := by
    by_contra h
    have : i = 0 := by omega
    simp [this] at hi
    omega
  have hab := Nat.eq_of_mul_eq_mul_left hi0 (hi.trans hj.symm)
  cases a <;> cases b <;> simp_all

theorem root_exists (r : ℕ) : Nonempty (Root r) ↔ exceptional r := by
  constructor
  · rintro ⟨⟨⟨j, d⟩, h⟩⟩
    refine ⟨j, ?_⟩
    cases d
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro ⟨j, h|h⟩
    · exact ⟨⟨(j, false), h.symm⟩⟩
    · exact ⟨⟨(j, true), h.symm⟩⟩

abbrev Code (r : ℕ) := Bool × ((Bool × Bool) ⊕ Root r)

abbrev Good (r n : ℕ) (p : Profile) :=
  p.hit r n ∧ p.t ≤ r ∧ p.x = 1 ∧ p.y = 1

theorem good_iff {p : Profile} {r n : ℕ} :
    Good r n p ↔ p.x = 1 ∧ p.y = 1 ∧ p.t ≤ r ∧ p.v ≤ p.t ∧ p.w ≤ p.u ∧
      p.t.choose p.v * p.u.choose p.w = r ∧ 4 + p.t + p.u + p.e + p.f = n := by
  by_cases hx : p.x = 1
  · by_cases hy : p.y = 1
    · have hl : 2 + p.t + p.u + 1 + 1 = 4 + p.t + p.u := by omega
      simp [Good, Profile.hit, Profile.valid, Profile.size, Profile.len, hx, hy,
        hl, and_assoc, and_comm, and_left_comm]
    · simp [Good, hy]
  · simp [Good, hx]

def start (n : ℕ) (s d : Bool) (t : ℕ) (a b : Bool) (v w : ℕ) : Profile :=
  ⟨s, d, t, a, b, v, w, 0, n - (4 + t + (t + d.toNat))⟩

/-- Ordinary codes have one long end. The exceptional code has two short ends. -/
def first {r : ℕ} (n : ℕ) : Code r → Profile
  | (s, .inl (false, a)) => start n s false r a (!a) (!a).toNat a.toNat
  | (s, .inl (true, a)) => start n s true (r-1) a (!a) 0 1
  | (s, .inr q) => start n s q.val.2 q.val.1 false false 1 1

theorem first_good {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+5 ≤ n) (c : Code r) :
    Good r n (first n c) := by
  rw [good_iff]
  rcases c with ⟨s, ⟨d,a⟩ | ⟨⟨j,d⟩,hj⟩⟩
  · cases d <;> cases a <;>
      simp [first, start, Profile.x, Profile.y, Profile.u, Nat.choose_one_right] <;> omega
  · change j * (j + d.toNat) = r at hj
    have jpos : 0 < j := by
      by_contra h
      have : j = 0 := by omega
      simp [this] at hj
      omega
    have jr : j ≤ r := by nlinarith
    cases d <;> simp [first, start, Profile.x, Profile.y, Profile.u, Nat.choose_one_right] at hj ⊢
      <;> omega

theorem first_zero {r n : ℕ} (c : Code r) : (first n c).e = 0 := by
  rcases c with ⟨s, ⟨d,a⟩ | q⟩
  · cases d <;> rfl
  · rfl

theorem first_inj {r n : ℕ} (hr : 2 ≤ r) :
    Function.Injective (first (r:=r) n) := by
  have := root_unique hr
  rintro ⟨s, ⟨d,a⟩ | q⟩ ⟨s', ⟨d',a'⟩ | q'⟩ h
  · cases d <;> cases d' <;> simp [first, start] at h ⊢ <;> simp_all
  · cases d <;> cases a <;> simp [first, start] at h
  · cases d' <;> cases a' <;> simp [first, start] at h
  · have hs : s = s' := congrArg Profile.s h
    rw [hs, Subsingleton.elim q q']

theorem first_surj {r n : ℕ} (hr : 2 ≤ r) {p : Profile} (hp : Good r n p)
    (he : p.e = 0) : ∃ c : Code r, first n c = p := by
  rcases p with ⟨s,d,t,a,b,v,w,e,f⟩
  obtain ⟨hx,hy,ht,hv,hw,hs,hn⟩ := good_iff.mp hp
  simp only [Profile.x, Profile.y, Profile.u] at hx hy ht hv hw hs hn he
  subst e
  have hf : f = n - (4 + t + (t + d.toNat)) := by omega
  subst f
  cases d <;> cases a <;> cases b <;> simp at hx hy
  · have hv1 : v = 1 := by omega
    have hw1 : w = 1 := by omega
    subst v w
    simp [Nat.choose_one_right] at hs
    exact ⟨(s, .inr ⟨(t,false), hs⟩), rfl⟩
  · have hv1 : v = 1 := by omega
    have hw0 : w = 0 := by omega
    subst v w
    simp [Nat.choose_one_right] at hs
    exact ⟨(s, .inl (false,false)), by subst t; rfl⟩
  · have hv0 : v = 0 := by omega
    have hw1 : w = 1 := by omega
    subst v w
    simp [Nat.choose_one_right] at hs
    exact ⟨(s, .inl (false,true)), by subst t; rfl⟩
  · have hv0 : v = 0 := by omega
    have hw0 : w = 0 := by omega
    subst v w
    simp at hs
    omega
  · have hv1 : v = 1 := by omega
    have hw1 : w = 1 := by omega
    subst v w
    simp [Nat.choose_one_right] at hs
    exact ⟨(s, .inr ⟨(t,true), hs⟩), rfl⟩
  · have hv0 : v = 0 := by omega
    have hw1 : w = 1 := by omega
    subst v w
    simp [Nat.choose_one_right] at hs
    have ht' : t = r-1 := by omega
    exact ⟨(s, .inl (true,false)), by rw [ht']; rfl⟩
  · have hv0 : v = 0 := by omega
    have hw1 : w = 1 := by omega
    subst v w
    simp [Nat.choose_one_right] at hs
    have ht' : t = r-1 := by omega
    exact ⟨(s, .inl (true,true)), by rw [ht']; rfl⟩

end Double
end B3
