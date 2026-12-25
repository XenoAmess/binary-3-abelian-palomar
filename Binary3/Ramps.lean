module
public import Binary3.Double
public import Mathlib.NumberTheory.Divisors

@[expose] public section

namespace B3
open Double

noncomputable def bonus (r n : ℕ) :=
  Nat.card (Σ j : Root r, Fin (n - (2*j.val.1 + 3 + j.val.2.toNat)))

noncomputable def ramps (r n : ℕ) :=
  4*(n-(2*r+3)) + 4*(n-(2*r+2)) + 2*bonus r n

theorem no_bonus {r : ℕ} (h : ¬ exceptional r) (n : ℕ) : bonus r n = 0 := by
  have : IsEmpty (Root r) := ⟨fun j => h ((root_exists r).mp ⟨j⟩)⟩
  exact Nat.card_of_isEmpty

theorem root_bonus {r j : ℕ} {d : Bool} (hr : 2 ≤ r)
    (h : j*(j+d.toNat)=r) (n : ℕ) : bonus r n = n-(2*j+3+d.toNat) := by
  let z : Root r := ⟨(j,d),h⟩
  have := root_unique hr
  let : Unique (Root r) := ⟨⟨z⟩,fun _ => Subsingleton.elim _ _⟩
  unfold bonus
  rw [Nat.card_sigma,Fintype.sum_unique,Nat.card_fin]
  rfl

namespace Double

def capacity {r : ℕ} (n : ℕ) (c : Code r) :=
  n - (3 + (first n c).t + (first n c).u)

abbrev Slots (r n : ℕ) := Σ c : Code r, Fin (capacity n c)

theorem slot_count {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    Nat.card (Slots r n) = ramps r n := by
  have := root_unique hr
  let : Fintype (Root r) := Fintype.ofFinite _
  have val (s : Bool) (j : Root r) :
      capacity n (s, .inr j) = n-(2*j.val.1+3+j.val.2.toNat) := by
    simp only [capacity, first, start, Profile.u]
    omega
  have val1 (s a : Bool) :
      capacity n (r:=r) (s, .inl (true,a)) = n-(2*r+2) := by
    simp [capacity, first, start, Profile.u]
    omega
  have val0 (s a : Bool) :
      capacity n (r:=r) (s, .inl (false,a)) = n-(2*r+3) := by
    simp [capacity, first, start, Profile.u]
    omega
  unfold Slots ramps bonus
  rw [Nat.card_sigma,Nat.card_sigma]
  simp only [Nat.card_fin,Fintype.sum_prod_type,Fintype.sum_sum_type,Fintype.sum_bool,
    val1,val0,val]
  omega

def fill (p : Profile) (i : ℕ) := {p with e:=i, f:=p.f-i}
def erase (p : Profile) := {p with e:=0, f:=p.e+p.f}

theorem room {r : ℕ} (n : ℕ) (c : Code r) :
    (first n c).f = n-(4+(first n c).t+(first n c).u) := by
  rcases c with ⟨s,⟨(_|_),a⟩ | j⟩ <;> rfl

private theorem fill_good {r n : ℕ} (hr : 2 ≤ r) (c : Code r) (i : Fin (capacity n c)) :
    Good r n (fill (first n c) i) := by
  have g := good_iff.mp (first_good hr (n:=4*r+5) le_rfl c)
  have g' : first (4*r+5) c = {first n c with f := (first (4*r+5) c).f} := by
    rcases c with ⟨s,⟨(_|_),a⟩ | j⟩ <;> rfl
  rw [g'] at g
  apply good_iff.mpr
  refine ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.1,?_⟩
  change 4+(first n c).t+(first n c).u+i.val+((first n c).f-i.val) = n
  rw [room]
  have hi := i.isLt
  unfold capacity at hi
  omega

private theorem erase_fill {r n : ℕ} (c : Code r) (i : Fin (capacity n c)) :
    erase (fill (first n c) i) = first n c := by
  have hi := i.isLt
  unfold capacity at hi
  have g := room n c
  have z := first_zero (n:=n) c
  apply Profile.ext <;> first | rfl | (simp only [erase,fill]; omega)

theorem all_lengths {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    Nat.card {p : Profile // p.hit r n ∧ p.t ≤ r ∧ p.x=1 ∧ p.y=1} = ramps r n := by
  let map : Slots r n → {p : Profile // Good r n p} :=
    fun ⟨c,i⟩ => ⟨fill (first n c) i, fill_good hr c i⟩
  rw [← slot_count hr]
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective map ⟨?_,?_⟩
  · rintro ⟨c,i⟩ ⟨d,j⟩ h
    have he : fill (first n c) i = fill (first n d) j := congrArg Subtype.val h
    have eq := congrArg erase he
    rw [erase_fill,erase_fill] at eq
    have cd := first_inj hr eq
    subst d
    have ij : i=j := Fin.ext (congrArg Profile.e he)
    rw [ij]
  · rintro ⟨p,h⟩
    obtain ⟨x,y,t,v,w,e,l⟩ := good_iff.mp h
    have he : Good r n (erase p) := by
      apply good_iff.mpr
      refine ⟨x,y,t,v,w,e,?_⟩
      change 4+p.t+p.u+0+(p.e+p.f)=n
      omega
    obtain ⟨c,eq⟩ := first_surj hr he rfl
    have hi : p.e < capacity n c := by
      rw [capacity,eq]
      change p.e < n-(3+p.t+p.u)
      omega
    refine ⟨⟨c,⟨p.e,hi⟩⟩, Subtype.ext ?_⟩
    change fill (first n c) p.e = p
    rw [eq]
    simp [fill,erase]

end Double

theorem double_count {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+5 ≤ n) :
    Nat.card {p : Profile // p.hit r (n+1) ∧ p.t ≤ r ∧ p.x = 1 ∧ p.y = 1} =
    Nat.card {p : Profile // p.hit r n ∧ p.t ≤ r ∧ p.x = 1 ∧ p.y = 1} + slope r := by
  rw [Double.all_lengths hr,Double.all_lengths hr,ramps,ramps,slope]
  split
  · next h =>
    obtain ⟨⟨⟨j,d⟩,hjd⟩⟩ := (root_exists r).mpr h
    change j*(j+d.toNat)=r at hjd
    have hj : j ≤ r := by nlinarith
    have hd : d.toNat ≤ 1 := by cases d <;> decide
    rw [root_bonus hr hjd, root_bonus hr hjd]
    omega
  · next h => rw [no_bonus h,no_bonus h]; omega

end B3
