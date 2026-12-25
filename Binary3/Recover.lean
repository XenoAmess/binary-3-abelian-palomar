module
public import Binary3.Fold
public import Binary3.Caps

@[expose] public section

namespace B3
namespace Recover
open Fold

def inner (p : Profile) := p.t.choose p.v * p.u.choose p.w
def left (p : Profile) := p.x.multichoose p.e
def right (p : Profile) := p.y.multichoose p.f

theorem product {r n : ℕ} {p : Profile} (h : p.hit r n) : inner p * (left p * right p) = r := by
  rw [← Nat.mul_assoc]
  exact h.2.1

theorem positive {r n : ℕ} {p : Profile} (h : p.hit r n) :
    0 < inner p ∧ 0 < left p ∧ 0 < right p := by
  obtain ⟨⟨a,b,c,d⟩,_⟩ := h
  unfold inner left right
  rw [Nat.multichoose_eq, Nat.multichoose_eq]
  exact ⟨Nat.mul_pos (Nat.choose_pos a) (Nat.choose_pos b),
    Nat.choose_pos (by omega), Nat.choose_pos (by omega)⟩

abbrev Frame := Bool × Bool × Bool × Bool × Bool × Bool
def frame (p : Profile) : Frame :=
  (p.s, p.d, p.a, p.b, upper p.t p.v, upper p.u p.w)

theorem fold_product (p : Profile) (hp : p.valid) :
    p.t.choose (dist p.t p.v) * (p.t+p.d.toNat).choose (dist p.u p.w) = inner p := by
  rw [fold_eq hp.1, show p.t+p.d.toNat=p.u from rfl, fold_eq hp.2.1]
  rfl

theorem regular_lt {p q : Profile} (hp : p.valid) (hq : q.valid)
    (fr : frame p = frame q) (hd : dist p.t p.v = dist q.t q.v)
    (he : dist p.u p.w = dist q.u q.w) (hi : 1 < inner p)
    (ht : p.t < q.t) : inner p < inner q := by
  have h := fold_product p hp
  have g := fold_product q hq
  simp only [frame, Prod.mk.injEq] at fr
  rw [← h] at hi ⊢
  rw [← g, ← hd, ← he, ← fr.2.1]
  exact pair_lt ht ((min_le_left _ _).trans hp.1) ((min_le_left _ _).trans hp.2.1) hi

def other (p : Profile) : Prop := p.x ≠ 1 ∨ p.y ≠ 1

private theorem finish {r n : ℕ} {p q : Profile} (hp : p.hit r n) (hq : q.hit r n)
    (nd : other p) (fr : frame p = frame q) (ht : p.t = q.t) (hv : p.v=q.v) (hw : p.w=q.w)
    (hs : Balance.side p.x p.y p.e p.f = Balance.side q.x q.y q.e q.f) : p = q := by
  simp only [frame, Prod.mk.injEq] at fr
  obtain ⟨s,d,a,b,_⟩ := fr
  have ux : p.u=q.u := by simp only [Profile.u, ht, d]
  have x : p.x=q.x := by simp only [Profile.x,hv,a,b,d]
  have y : p.y=q.y := by simp only [Profile.y,hw,b,d]
  have hi : inner p=inner q := by simp only [inner,ht,ux,hv,hw]
  have hm := (product hp).trans (product hq).symm
  rw [← hi] at hm
  have m : Balance.mass p.x p.y p.e p.f = Balance.mass q.x q.y q.e q.f :=
    Nat.eq_of_mul_eq_mul_left (positive hp).1 hm
  have l := hp.2.2.trans hq.2.2.symm
  unfold Profile.len at l
  rw [ht,ux,x,y] at l
  rw [x,y] at hs m
  have vv := hp.1
  unfold other at nd
  unfold Profile.valid at vv
  rw [x,y] at nd vv
  obtain ⟨e,f⟩ := Balance.unique vv.2.2.1 vv.2.2.2 hq.1.2.2.1 hq.1.2.2.2
    nd (by omega) m hs
  exact Profile.ext s d ht a b hv hw e f

theorem regular {r n : ℕ} {p q : Profile} (hp : p.hit r n) (hq : q.hit r n)
    (nd : other p) (fr : frame p = frame q) (ip : 1 < inner p)
    (hi : inner p = inner q) (hd : dist p.t p.v = dist q.t q.v)
    (he : dist p.u p.w = dist q.u q.w)
    (hs : Balance.side p.x p.y p.e p.f = Balance.side q.x q.y q.e q.f) : p = q := by
  have ht : p.t=q.t := by
    rcases lt_trichotomy p.t q.t with a|a|a
    · exact ((regular_lt hp.1 hq.1 fr hd he ip a).ne hi).elim
    · exact a
    · exact ((regular_lt hq.1 hp.1 fr.symm hd.symm he.symm (hi ▸ ip) a).ne hi.symm).elim
  apply finish hp hq nd fr ht _ _ hs
  all_goals simp only [frame, Prod.mk.injEq] at fr
  · have eq := fr.2.2.2.2.1
    have v := hp.1.1
    rw [ht] at hd eq v
    exact unfold_eq v hq.1.1 hd eq
  · have eq := fr.2.2.2.2.2
    have w := hp.1.2.1
    have hu : p.u=q.u := by simp only [Profile.u, ht, fr.2.1]
    rw [hu] at he eq w
    exact unfold_eq w hq.1.2.1 he eq

theorem extremes {p : Profile} (hp : p.valid) (h : ¬ 1 < inner p) :
    (p.v=0 ∨ p.v=p.t) ∧ (p.w=0 ∨ p.w=p.u) ∧ inner p=1 := by
  have a := Nat.choose_pos hp.1
  have b := Nat.choose_pos hp.2.1
  have c := Nat.le_mul_of_pos_right (p.t.choose p.v) b
  have d := Nat.le_mul_of_pos_left (p.u.choose p.w) a
  unfold inner at *
  exact ⟨(Nat.choose_eq_one_iff.mp (show p.t.choose p.v = 1 by omega)).imp_right Eq.symm,
    (Nat.choose_eq_one_iff.mp (show p.u.choose p.w = 1 by omega)).imp_right Eq.symm, by omega⟩

theorem flat_frame {p q : Profile} (hp : p.valid) (hq : q.valid)
    (ip : ¬ 1 < inner p) (iq : ¬ 1 < inner q) (fr : frame p = frame q) :
    (p.v=p.t ∧ q.v=q.t ∨ p.v=0 ∧ q.v=0 ∧ 0<p.t ∧ 0<q.t) ∧
    (p.w=p.u ∧ q.w=q.u ∨ p.w=0 ∧ q.w=0 ∧ 0<p.u ∧ 0<q.u) := by
  have a := extremes hp ip
  have b := extremes hq iq
  simp only [frame, Prod.mk.injEq, upper, decide_eq_decide] at fr
  omega

theorem multi_unique {x e g : ℕ} (vx : x=0 → e=0) (vg : x=0 → g=0)
    (hn : x ≠ 1) (hm : x.multichoose e = x.multichoose g) : e=g := by
  by_cases hx : x = 0
  · omega
  have hh (j : ℕ) : x.multichoose j = (x+j-1).choose (x-1) := by
    rw [Nat.multichoose_eq, ← Nat.choose_symm (show j ≤ x+j-1 by omega),
        show x+j-1-j = x-1 by omega]
  rw [hh,hh] at hm
  rcases lt_trichotomy e g with a|a|a
  · exact ((strict (j:=x-1) (m:=x+e-1) (n:=x+g-1) (by omega) (by omega) (by omega)).ne hm).elim
  · exact a
  · exact ((strict (j:=x-1) (m:=x+g-1) (n:=x+e-1) (by omega) (by omega) (by omega)).ne hm.symm).elim

end Recover
end B3
