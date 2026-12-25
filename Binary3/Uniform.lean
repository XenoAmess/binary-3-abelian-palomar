module
public import Binary3.Flat
public import Binary3.Split

@[expose] public section

namespace B3

noncomputable def remainder (r n : ℕ) := part r n Recover.other
def width (r : ℕ) := Nat.log 2 r + 1
def tau (r : ℕ) := r.divisors.card
def budget (r : ℕ) := 128 * tau r * (width r ^ 2 + 2 * width r) + 64

namespace Recover
open Fold

abbrev Key (r : ℕ) := Frame ×
  ((↥r.divisors × Fin (width r) × Fin (width r) × Bool) ⊕
   (Bool × ↥r.divisors × Fin (width r) × Bool) ⊕ Unit)

theorem key_count (r : ℕ) : Nat.card (Key r) = budget r := by
  simp only [Key, Frame, budget, tau, Nat.card_prod, Nat.card_sum]
  rw [show Nat.card ↥r.divisors = r.divisors.card by rw [Nat.card_eq_fintype_card, Fintype.card_coe]]
  simp [Nat.card_eq_fintype_card]
  ring

noncomputable def encode {r n : ℕ} (hr : 2 ≤ r) (p : Profile) (hp : p.hit r n) : Key r := by
  classical
  have nz : r ≠ 0 := by omega
  have i : inner p ∣ r := ⟨_, (product hp).symm⟩
  have a : left p ∣ r := ⟨inner p * right p, by rw [← product hp]; ring⟩
  have b : right p ∣ r := ⟨inner p * left p, by rw [← product hp]; ring⟩
  have li := Nat.le_of_dvd (by omega : 0<r) i
  have lv := Nat.le_mul_of_pos_right (p.t.choose p.v) (Nat.choose_pos hp.1.2.1)
  have lw := Nat.le_mul_of_pos_left (p.u.choose p.w) (Nat.choose_pos hp.1.1)
  have la := Nat.le_of_dvd (by omega : 0<r) a
  have lb := Nat.le_of_dvd (by omega : 0<r) b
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
        ⟨dist (p.x+p.e-1) p.e, small (by omega) la⟩, upper (p.x+p.e-1) p.e))
    else if activeY p then
      .inr (.inl (true, ⟨right p,Nat.mem_divisors.mpr ⟨b,nz⟩⟩,
        ⟨dist (p.y+p.f-1) p.f, small (by omega) lb⟩, upper (p.y+p.f-1) p.f))
    else .inr (.inr ()))

theorem recover {r n : ℕ} {p q : Profile} (hr : 2 ≤ r) (hp : p.hit r n)
    (hq : q.hit r n) (nd : other p) (h : encode hr p hp = encode hr q hq) : p=q := by
  classical
  simp only [encode, Prod.mk.injEq] at h
  obtain ⟨fr,h⟩ := h
  split_ifs at h <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
    Subtype.mk.injEq, reduceCtorEq, true_and, false_and] at h
  · obtain ⟨i,j,k,m⟩ := h
    exact regular hp hq nd fr (by assumption) i (congrArg Fin.val j) (congrArg Fin.val k) m
  · rename_i ip ax iq bx
    obtain ⟨i,j,k⟩ := h
    have x := inv_mass ax.2 i hp.1.2.2.1 hq.1.2.2.1 (congrArg Fin.val j) k
    apply flat hp hq ip iq fr _ nd (.inl i)
    simp only [frame, Prod.mk.injEq] at fr
    simp only [Profile.x,ax.1,bx.1,fr.2.1,fr.2.2.1,fr.2.2.2.1] at x
    omega
  · rename_i ip ax ay iq bx by'
    obtain ⟨i,j,k⟩ := h
    have y := inv_mass ay.2 i hp.1.2.2.2 hq.1.2.2.2 (congrArg Fin.val j) k
    apply flat hp hq ip iq fr _ nd (.inr i)
    simp only [frame, Prod.mk.injEq] at fr
    simp only [Profile.y,ay.1,by'.1,Profile.u,fr.2.1,fr.2.2.2.1] at y
    omega
  · exact direct hr hp hq (by assumption) (by assumption) fr (by assumption)
      (by assumption) (by assumption) (by assumption)

end Recover

theorem upper_uniform {r : ℕ} (hr : 2 ≤ r) (n : ℕ) : remainder r n ≤ budget r := by
  let key : {p : Profile // p.hit r n ∧ Recover.other p} → Recover.Key r :=
    fun p => Recover.encode hr p.val p.property.1
  rw [← Recover.key_count]
  exact Nat.card_le_card_of_injective key (fun p q h =>
    Subtype.ext (Recover.recover hr p.property.1 q.property.1 p.property.2 h))

theorem split_uniform {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    classes r n = doublePart r n + remainder r n := by
  have hm : remainder r n =
      singlePart r n + fixedPart r n + tailPart r n := by
    have ha : remainder r n = part r n (fun p =>
        (p.t ≤ r ∧ Recover.other p) ∨ r < p.t) := by
      unfold remainder part
      congr 1
      apply congrArg (fun f : Profile → Prop => Subtype f)
      funext p
      apply propext
      refine ⟨fun ⟨h,a⟩ => ⟨h, by by_cases ht : p.t ≤ r; exact .inl ⟨ht,a⟩; exact .inr (by omega)⟩, ?_⟩
      rintro ⟨h,⟨_,a⟩|t⟩
      · exact ⟨h,a⟩
      · obtain ⟨d,a,b,v,_⟩ := large_shape hr h t
        exact ⟨h,.inl (by simp [Profile.x,d,a,b,v])⟩
    rw [ha,partition r n _ (fun p => p.t ≤ r ∧ Recover.other p) (fun p => r<p.t)
      (by intro; rfl) (by intro p; omega)]
    rw [partition r n _ (fun p => p.t ≤ r ∧ Single p)
      (fun p => p.t ≤ r ∧ p.x ≠ 1 ∧ p.y ≠ 1)
      (by intro; unfold Recover.other Single; omega) (by intro; unfold Single; omega)]
    rfl
  rw [four_parts hr, hm]
  omega

end B3
