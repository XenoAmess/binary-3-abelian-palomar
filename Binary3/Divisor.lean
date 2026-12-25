module
public import Binary3.Ramps
public import Binary3.Uniform
public import Binary3.Formula

@[expose] public section

namespace B3

def fromDivisor (r n : ℕ) (s : Bool) (h : ℕ) : Profile :=
  ⟨s,true,h-1,true,true,0,1,r/h-1,n-(2*h+r/h+3)⟩

theorem divisor_profile {r n h : ℕ} (hr : 2 ≤ r) (hn : 2*h+r/h+3 ≤ n)
    (a : h ∈ r.divisors) (s : Bool) :
    (fromDivisor r n s h).hit r n ∧ (fromDivisor r n s h).t ≤ r ∧
    Single (fromDivisor r n s h) := by
  have hd := (Nat.mem_divisors.mp a).1
  have hm := Nat.div_mul_cancel hd
  have h1 : 0<h := by by_contra! z; rw [show h=0 by omega,mul_zero] at hm; omega
  have h2 : 0<r/h := by apply Nat.pos_of_ne_zero; intro z; rw [z,zero_mul] at hm; omega
  have hu := Nat.le_of_dvd (by omega : 0<r) hd
  have hx : (fromDivisor r n s h).x = 2 := rfl
  have hy : (fromDivisor r n s h).y = 1 := rfl
  have hu' : (fromDivisor r n s h).u = h := by simp [fromDivisor, Profile.u]; omega
  simp only [Profile.hit, Profile.valid, Profile.size, Profile.len, Single, hx, hy, hu']
  simp [fromDivisor, Nat.choose_one_right, Nat.multichoose_two, Nat.sub_add_cancel h2,
    Nat.mul_comm h (r/h), hm]
  omega

theorem short_divisor {r n h k : ℕ}
    (hn : 2*r+(2*k+1)*(2*k+4) ≤ (2*k+1)*n)
    (hd : h ∣ r) (a : k<h) (b : 2*k<r/h) : 2*h+r/h+3 ≤ n := by
  have hh : 2*k+1 ≤ 2*h := by omega
  have he := Nat.div_mul_cancel hd
  generalize r/h = q at *
  have ha : 0 ≤ ((2*h:ℤ)-(2*k+1))*((q:ℕ)-(2*(k:ℤ)+1)) :=
    mul_nonneg (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0<2*k+1 by omega)
  zify at he hn ⊢
  nlinarith only [ha,he,hn]

theorem scale_lower {r n k : ℕ} (hr : 2 ≤ r)
    (hn : 2*r+(2*k+1)*(2*k+4) ≤ (2*k+1)*n) :
    2*tau r ≤ singlePart r n + 6*k := by
  let ty := {p : Profile // p.hit r n ∧ p.t ≤ r ∧ Single p}
  have : Finite ty := finite_hit r n _
  let _ : Fintype ty := Fintype.ofFinite ty
  let f : Bool × ↥r.divisors → ty ⊕ Bool × (Fin k ⊕ Fin (2*k)) :=
    fun ⟨s,h⟩ => by
      have a := Nat.pos_of_mem_divisors h.property
      have hd := (Nat.mem_divisors.mp h.property).1
      have b : 0<r/h.val := Nat.div_pos (Nat.le_of_dvd (by omega) hd) a
      exact if j : h.val ≤ k then .inr (s,.inl ⟨h.val-1,by omega⟩)
        else if m : r/h.val ≤ 2*k then .inr (s,.inr ⟨r/h.val-1,by omega⟩)
        else .inl ⟨_,divisor_profile hr (short_divisor hn hd (by omega) (by omega)) h.property s⟩
  have hf : Function.Injective f := by
    rintro ⟨s,h⟩ ⟨u,l⟩ e
    have a := Nat.pos_of_mem_divisors h.property
    have b := Nat.pos_of_mem_divisors l.property
    have g := (Nat.mem_divisors.mp h.property).1
    have j := (Nat.mem_divisors.mp l.property).1
    have c : 0<r/h.val := Nat.div_pos (Nat.le_of_dvd (by omega) g) a
    have d : 0<r/l.val := Nat.div_pos (Nat.le_of_dvd (by omega) j) b
    simp only [f] at e
    split_ifs at e <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      reduceCtorEq, and_false] at e
    · have z : h.val-1 = l.val-1 := congrArg Fin.val e.2
      have hz : h.val=l.val := by omega
      exact Prod.ext e.1 (Subtype.ext hz)
    · have z : r/h.val-1 = r/l.val-1 := congrArg Fin.val e.2
      have hz : r/h.val=r/l.val := by omega
      have he := (Nat.div_mul_cancel g).trans (Nat.div_mul_cancel j).symm
      rw [← hz] at he
      exact Prod.ext e.1 (Subtype.ext (Nat.eq_of_mul_eq_mul_left c he))
    · have heq : fromDivisor r n s h.val = fromDivisor r n u l.val := congrArg Subtype.val e
      have es : s=u := congrArg Profile.s heq
      have et : h.val-1=l.val-1 := congrArg Profile.t heq
      have he : h.val=l.val := by omega
      exact Prod.ext es (Subtype.ext he)
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α:=↥r.divisors),
    Fintype.card_coe, Fintype.card_bool, Nat.card_sum, Nat.card_prod,
    Nat.card_eq_fintype_card (α:=Bool), Fintype.card_bool, Nat.card_sum,
    Nat.card_fin, Nat.card_fin] at h
  change 2*r.divisors.card ≤ Nat.card ty + 6*k
  omega

theorem divisor_lower {r n : ℕ} (hr : 2 ≤ r) (hn : 2*r+4 ≤ n) :
    2*tau r ≤ singlePart r n := by
  simpa using scale_lower (n:=n) (k:=0) hr (by omega)

theorem uniform_scale {r n k : ℕ} (hr : 2 ≤ r)
    (hn : 2*r+(2*k+1)*(2*k+4) ≤ (2*k+1)*n) :
    2*tau r ≤ remainder r n + 6*k := by
  have a := scale_lower hr hn
  have b := four_parts hr n
  have c := split_uniform hr n
  omega

theorem diagonal_lower {r : ℕ} (h : 18 ≤ r) : 2*tau r ≤ remainder r r + 6 := by
  simpa using uniform_scale (n:=r) (k:=1) (show 2 ≤ r by omega) (by omega)

theorem uniform_count {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    classes r n = ramps r n + remainder r n ∧ remainder r n ≤ budget r ∧
    (2*r+4 ≤ n → 2*tau r ≤ remainder r n) := by
  have d : doublePart r n = ramps r n := Double.all_lengths hr n
  have s := split_uniform hr n
  refine ⟨by omega, upper_uniform hr n, fun hn => ?_⟩
  have := four_parts hr n
  have := divisor_lower hr hn
  omega

noncomputable def correction (r : ℕ) := singlePart r (4*r+6)

theorem correction_bounds {r : ℕ} (hr : 2 ≤ r) :
    2*tau r ≤ correction r ∧ correction r ≤ budget r := by
  unfold correction
  refine ⟨divisor_lower hr (by omega),?_⟩
  have a := upper_uniform hr (4*r+6)
  have b := four_parts hr (4*r+6)
  have c := split_uniform hr (4*r+6)
  omega

theorem intercept_parts {r : ℕ} (hr : 2 ≤ r) :
    intercept r + ((4*r+6 : ℕ) : ℤ)*slope r =
    (ramps r (4*r+6) : ℤ) + correction r := by
  have d : doublePart r (4*r+6) = ramps r (4*r+6) := Double.all_lengths hr _
  have h := corrected hr (n:=4*r+6) (by omega)
  rw [d, ite_eq_right (by omega)] at h
  unfold intercept correction
  omega

theorem intercept_ordinary {r : ℕ} (hr : 2 ≤ r) (h : ¬ exceptional r) :
    intercept r + 16*(r:ℤ)+20 = correction r := by
  have a := intercept_parts hr
  rw [ramps,no_bonus h,slope,ite_eq_right h] at a
  omega

theorem intercept_special {r j : ℕ} {d : Bool} (hr : 2 ≤ r) (h : j*(j+d.toNat)=r) :
    intercept r + 16*(r:ℤ)+20 + 2*(2*(j:ℤ)+3+d.toNat) = correction r := by
  have he : exceptional r := (Double.root_exists r).mp ⟨⟨(j,d),h⟩⟩
  have a := intercept_parts hr
  rw [ramps,root_bonus hr h,slope,ite_eq_left he] at a
  have hj : j ≤ r := by nlinarith
  have hd : d.toNat ≤ 1 := by cases d <;> decide
  omega

end B3
