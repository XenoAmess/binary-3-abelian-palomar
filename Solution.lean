module

public import Binary3

@[expose] public section

namespace B3.Recover
open Fold

/-- Select the code according to the internal product and active allocation factors. -/
noncomputable def encode_v1 {r n : ℕ} (hr : 2 ≤ r) (p : Profile) (hp : p.hit r n) : Key r := by
  classical
  have nz : r ≠ 0 := (lt_of_lt_of_le Nat.zero_lt_two hr).ne'
  have i : inner p ∣ r := ⟨_, (product hp).symm⟩
  have a : left p ∣ r := ⟨inner p * right p, by rw [← product hp]; ring⟩
  have b : right p ∣ r := ⟨inner p * left p, by rw [← product hp]; ring⟩
  have li := Nat.le_of_dvd (lt_of_lt_of_le Nat.zero_lt_two hr) i
  have lv := Nat.le_mul_of_pos_right (p.t.choose p.v) (Nat.choose_pos hp.1.2.1)
  have lw := Nat.le_mul_of_pos_left (p.u.choose p.w) (Nat.choose_pos hp.1.1)
  have la := Nat.le_of_dvd (lt_of_lt_of_le Nat.zero_lt_two hr) a
  have lb := Nat.le_of_dvd (lt_of_lt_of_le Nat.zero_lt_two hr) b
  have hx := hp.1.2.2.1
  have hy := hp.1.2.2.2
  unfold left at la
  unfold right at lb
  rw [Nat.multichoose_eq] at la lb
  exact (frame p,
    if 1 < inner p then
      .inl (⟨inner p, Nat.mem_divisors.mpr ⟨i,nz⟩⟩,
        ⟨dist p.t p.v, small hp.1.1 (lv.trans li)⟩,
        ⟨dist p.u p.w, small hp.1.2.1 (lw.trans li)⟩, Balance.side p.x p.y p.e p.f)
    else if activeX p then
      .inr (.inl (false, ⟨left p,Nat.mem_divisors.mpr ⟨a,nz⟩⟩,
        ⟨dist (p.x+p.e-1) p.e, small (by
          by_cases h : p.x = 0
          · exact (hx h).symm ▸ Nat.zero_le _
          · exact Nat.le_sub_one_of_lt (Nat.lt_add_of_pos_left (Nat.pos_of_ne_zero h))) la⟩, upper (p.x+p.e-1) p.e))
    else if activeY p then
      .inr (.inl (true, ⟨right p,Nat.mem_divisors.mpr ⟨b,nz⟩⟩,
        ⟨dist (p.y+p.f-1) p.f, small (by
          by_cases h : p.y = 0
          · exact (hy h).symm ▸ Nat.zero_le _
          · exact Nat.le_sub_one_of_lt (Nat.lt_add_of_pos_left (Nat.pos_of_ne_zero h))) lb⟩, upper (p.y+p.f-1) p.f))
    else .inr (.inr ()))

theorem encode_v1_eq {r n : ℕ} (hr : 2 ≤ r) (p : Profile) (hp : p.hit r n) :
    encode_v1 hr p hp = encode hr p hp := rfl

theorem recover_v1 {r n : ℕ} {p q : Profile} (hr : 2 ≤ r) (hp : p.hit r n)
    (hq : q.hit r n) (nd : other p) (h : encode_v1 hr p hp = encode_v1 hr q hq) : p=q :=
  recover hr hp hq nd h

end B3.Recover

namespace B3.Fold

/-- Strict increase on the whole positive support, including a first value of one. -/
theorem pair_pos {m n d j k : ℕ} (h : m < n) (hnz : 0 < j + k)
    (hp : 0 < m.choose j * (m+d).choose k) :
    m.choose j * (m+d).choose k < n.choose j * (n+d).choose k := by
  have hj : j ≤ m := by
    by_contra! he
    simp [Nat.choose_eq_zero_of_lt he] at hp
  have hk : k ≤ m + d := by
    by_contra! he
    simp [Nat.choose_eq_zero_of_lt he] at hp
  by_cases a : j = 0
  · subst j
    simp only [Nat.choose_zero_right, one_mul]
    exact strict hk (by omega) (by omega)
  have lt := Nat.mul_lt_mul_of_pos_right (strict hj (by omega) h) (Nat.choose_pos hk)
  exact lt.trans_le (Nat.mul_le_mul_left _ (Nat.choose_le_choose k (by omega)))

end B3.Fold

namespace B3

theorem complement_runs (q : Runs) :
    ({q with s := !q.s} : Runs).word = q.word.map Bool.not ∧
    ({q with s := !q.s} : Runs).profile = {q.profile with s := !q.s} := by
  have aux (s : Bool) (xs ys : List ℕ) :
      inside (!s) xs ys = (inside s xs ys).map Bool.not := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp [inside, block]
    | cons x xs ih =>
      cases ys with
      | nil => simp [inside]
      | cons y ys => simp [inside, ih ys, block]
  constructor
  · simp [Runs.word, aux, block, apply_ite Bool.not]
  · rfl

theorem opening_profile :
    (Runs.mk false true 2 1 [] [0] rfl).word = word000100 ∧
    (Runs.mk false true 1 2 [] [0] rfl).word = word001000 ∧
    (Runs.mk false true 2 1 [] [0] rfl).profile = Profile.mk false true 0 true true 0 0 1 0 ∧
    (Runs.mk false true 1 2 [] [0] rfl).profile = Profile.mk false true 0 true true 0 0 1 0 ∧
    (Profile.mk false true 0 true true 0 0 1 0).size = 2 ∧
    Nat.multichoose 2 1 * Nat.multichoose 0 0 = 2 := by
  refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩ <;>
    simp [Profile.size, Profile.x, Profile.y, Profile.u, Nat.multichoose_eq]

theorem diagonal_bonus {r j : ℕ} {d : Bool} (hr : 2 ≤ r) (h : j*(j+d.toNat)=r) :
    j*j ≤ r ∧ 2*r ≤ 2*bonus r r + 4*j + 8 ∧ (100 ≤ r → 4*j+8 < r) := by
  have hd : d.toNat ≤ 1 := by cases d <;> decide
  rw [root_bonus hr h]
  refine ⟨by nlinarith, by omega, ?_⟩
  intro hbig
  by_cases a : j < 8
  · omega
  · nlinarith

end B3
