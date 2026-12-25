module
public import Binary3.Recover

@[expose] public section

namespace B3.Recover
open Fold

theorem flat {r n : ℕ} {p q : Profile} (hp : p.hit r n) (hq : q.hit r n)
    (ip : ¬ 1 < inner p) (iq : ¬ 1 < inner q) (fr : frame p = frame q)
    (ht : p.t=q.t) (nd : other p) (he : left p=left q ∨ right p=right q) : p=q := by
  obtain ⟨v,w⟩ := flat_frame hp.1 hq.1 ip iq fr
  simp only [frame, Prod.mk.injEq] at fr
  obtain ⟨s,d,a,b,_⟩ := fr
  have hu : p.u=q.u := by simp [Profile.u, ht, d]
  have hv : p.v=q.v := by omega
  have hw : p.w=q.w := by omega
  have x : p.x=q.x := by simp [Profile.x,hv,a,b,d]
  have y : p.y=q.y := by simp [Profile.y,hw,b,d]
  have hm := (product hp).trans (product hq).symm
  rw [(extremes hp.1 ip).2.2,(extremes hq.1 iq).2.2,one_mul,one_mul] at hm
  have H : left p=left q ∧ right p=right q := by
    rcases he with he|he
    · rw [← he] at hm
      exact ⟨he,Nat.eq_of_mul_eq_mul_left (positive hp).2.1 hm⟩
    · rw [← he] at hm
      exact ⟨Nat.eq_of_mul_eq_mul_right (positive hp).2.2 hm,he⟩
  have l := hp.2.2.trans hq.2.2.symm
  unfold Profile.len at l
  rw [ht,hu,x,y] at l
  have vv := hq.1
  unfold Profile.valid at vv
  unfold left right at H
  rw [← x, ← y] at H vv
  have ef : p.e=q.e ∧ p.f=q.f := by
    rcases nd with h|h
    · have := multi_unique hp.1.2.2.1 vv.2.2.1 h H.1
      omega
    · have := multi_unique hp.1.2.2.2 vv.2.2.2 h H.2
      omega
  exact Profile.ext s d ht a b hv hw ef.1 ef.2

def activeX (p : Profile) := p.v=p.t ∧ 1 < left p
def activeY (p : Profile) := p.w=p.u ∧ 1 < right p

theorem plain {r n : ℕ} {p : Profile} (hr : 2 ≤ r) (hp : p.hit r n)
    (ip : ¬ 1 < inner p) (hx : ¬ activeX p) (hy : ¬ activeY p) :
    p.v=0 ∧ 0<p.t ∧ p.x=2 ∧ p.u=p.t+1 ∧ p.y=p.w ∧ p.f=0 ∧ p.e=r-1 := by
  obtain ⟨v,w,i⟩ := extremes hp.1 ip
  obtain ⟨_,a,b⟩ := positive hp
  obtain ⟨_,yy,xx,c,_⟩ := coords p
  have h : right p = 1 := by
    by_contra hh
    have wz : p.w=0 := by
      unfold activeY at hy
      omega
    unfold right at hh
    rcases (show p.y=0 ∨ p.y=1 by omega) with z|z
    · rw [hp.1.2.2.2 z, Nat.multichoose_zero_right] at hh
      contradiction
    · rw [z,Nat.multichoose_one] at hh
      contradiction
  have g := product hp
  rw [i, h, one_mul, mul_one] at g
  unfold activeX at hx
  have vl : p.v=0 ∧ 0<p.t := by omega
  unfold left at g
  have x : p.x=2 := by
    rcases (show p.x=0 ∨ p.x=1 ∨ p.x=2 by omega) with z|z|z
    · rw [hp.1.2.2.1 z,Nat.multichoose_zero_right] at g
      omega
    · rw [z,Nat.multichoose_one] at g
      omega
    · exact z
  obtain ⟨u,y⟩ := c (by omega)
  rw [x, Nat.multichoose_two] at g
  have f : p.f=0 := multi_unique hp.1.2.2.2 (fun _ => rfl) (by omega)
    (by rw [Nat.multichoose_zero_right]; exact h)
  exact ⟨vl.1,vl.2,x,u,y,f,by omega⟩

theorem direct {r n : ℕ} {p q : Profile} (hr : 2 ≤ r) (hp : p.hit r n) (hq : q.hit r n)
    (ip : ¬ 1 < inner p) (iq : ¬ 1 < inner q) (fr : frame p = frame q)
    (ax : ¬ activeX p) (ay : ¬ activeY p) (bx : ¬ activeX q) (by' : ¬ activeY q) : p=q := by
  have w := (flat_frame hp.1 hq.1 ip iq fr).2
  have a := plain hr hp ip ax ay
  have b := plain hr hq iq bx by'
  have l := hp.2.2.trans hq.2.2.symm
  unfold Profile.len at l
  simp only [frame, Prod.mk.injEq] at fr
  obtain ⟨s,d,i,j,_⟩ := fr
  exact Profile.ext s d (by omega) i j (by omega) (by omega) (by omega) (by omega)

theorem inv_mass {x y e f : ℕ} (h : 1 < x.multichoose e)
    (g : x.multichoose e = y.multichoose f) (a : x=0 → e=0) (b : y=0 → f=0)
    (hd : dist (x+e-1) e = dist (y+f-1) f)
    (hs : upper (x+e-1) e = upper (y+f-1) f) : x=y := by
  rw [Nat.multichoose_eq] at h
  rw [Nat.multichoose_eq, Nat.multichoose_eq] at g
  have c := inverse (by omega) (by omega) h g hd hs
  have hp : e ≠ 0 := by
    intro hz
    rw [hz, Nat.choose_zero_right] at h
    omega
  omega

end B3.Recover
