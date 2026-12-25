module
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace B3

/-- The initial letter, whether the two ends agree, the number of internal
runs of the initial letter, and the two long-end flags. The remaining
coordinates count internal long runs and excess letters by colour. -/
@[ext] structure Profile where
  s : Bool
  d : Bool
  t : ℕ
  a : Bool
  b : Bool
  v : ℕ
  w : ℕ
  e : ℕ
  f : ℕ
deriving DecidableEq, Repr

namespace Profile
def u (p : Profile) := p.t + p.d.toNat
def x (p : Profile) := p.v + p.a.toNat + (if p.d then p.b.toNat else 0)
def y (p : Profile) := p.w + (if p.d then 0 else p.b.toNat)
def len (p : Profile) := 2 + p.t + p.u + p.x + p.y + p.e + p.f
def valid (p : Profile) : Prop :=
  p.v ≤ p.t ∧ p.w ≤ p.u ∧ (p.x = 0 → p.e = 0) ∧ (p.y = 0 → p.f = 0)
def size (p : Profile) :=
  p.t.choose p.v * p.u.choose p.w * p.x.multichoose p.e * p.y.multichoose p.f
def hit (p : Profile) (r n : ℕ) : Prop := p.valid ∧ p.size = r ∧ p.len = n
end Profile

def profiles (r n : ℕ) := {p : Profile // p.hit r n}
noncomputable def count (r n : ℕ) := Nat.card (profiles r n)
def exceptional (r : ℕ) : Prop := ∃ j : ℕ, r = j*j ∨ r = j*(j+1)
open Classical in
noncomputable def slope (r : ℕ) : ℕ := if exceptional r then 10 else 8

theorem finite_hit (r n : ℕ) (P : Profile → Prop) :
    Finite {p : Profile // p.hit r n ∧ P p} := by
  let f : {p : Profile // p.hit r n ∧ P p} →
      Bool × Bool × Fin (n+1) × Bool × Bool × Fin (n+1) × Fin (n+1) × Fin (n+1) × Fin (n+1) :=
    fun ⟨p, hp, _⟩ => by
      obtain ⟨⟨hv,hw,_,_⟩,_,hn⟩ := hp
      unfold Profile.len at hn
      exact ⟨p.s, p.d, ⟨p.t, by omega⟩, p.a, p.b, ⟨p.v, by omega⟩, ⟨p.w, by omega⟩,
        ⟨p.e, by omega⟩, ⟨p.f, by omega⟩⟩
  apply Finite.of_injective f
  rintro ⟨p,h⟩ ⟨q,g⟩ eq
  simp only [f, Prod.mk.injEq, Fin.mk.injEq] at eq
  apply Subtype.ext
  exact Profile.ext eq.1 eq.2.1 eq.2.2.1 eq.2.2.2.1 eq.2.2.2.2.1 eq.2.2.2.2.2.1
    eq.2.2.2.2.2.2.1 eq.2.2.2.2.2.2.2.1 eq.2.2.2.2.2.2.2.2

instance instFiniteProfiles (r n : ℕ) : Finite {p : Profile // p.hit r n} := by
  have h := finite_hit r n (fun _ => True)
  simpa using h

end B3
