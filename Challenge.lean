module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-! Counting Binary 3-Abelian Classes of Prescribed Size.
See targets.md for paper locations. Each hole specifies one theorem to compare. -/

-- Binary3.Base
namespace B3
/-- Run data. The bits s and d specify the initial letter and equality of endpoints. The flags a and b mark long end runs. The counts v,w and e,f give long internal runs and total excesses. -/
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
/-- Number of internal runs of the opposite letter, given t of the initial letter. -/
def u (p : Profile) := p.t + p.d.toNat
/-- Number of long runs of the initial letter, including the ends. -/
def x (p : Profile) := p.v + p.a.toNat + (if p.d then p.b.toNat else 0)
/-- Number of long runs of the opposite letter. -/
def y (p : Profile) := p.w + (if p.d then 0 else p.b.toNat)
/-- Total word length determined by the profile. -/
def len (p : Profile) := 2 + p.t + p.u + p.x + p.y + p.e + p.f
/-- Feasible internal long-run counts and no excess without a long run. -/
def valid (p : Profile) : Prop :=
  p.v ≤ p.t ∧ p.w ≤ p.u ∧ (p.x = 0 → p.e = 0) ∧ (p.y = 0 → p.f = 0)
/-- Number of choices of long internal runs and distributions of excess letters. -/
def size (p : Profile) :=
  p.t.choose p.v * p.u.choose p.w * p.x.multichoose p.e * p.y.multichoose p.f
/-- A valid profile of multiplicity r and length n. -/
def hit (p : Profile) (r n : ℕ) : Prop := p.valid ∧ p.size = r ∧ p.len = n
end Profile
/-- Profiles at the given size and length. -/
def profiles (r n : ℕ) := {p : Profile // p.hit r n}
/-- Number of valid profiles at the given size and length. -/
noncomputable def count (r n : ℕ) := Nat.card (profiles r n)
/-- Squares and products of consecutive natural numbers. -/
def exceptional (r : ℕ) : Prop := ∃ j : ℕ, r = j*j ∨ r = j*(j+1)
open Classical in
/-- Linear coefficient in the eventual counting formula. -/
noncomputable def slope (r : ℕ) : ℕ := if exceptional r then 10 else 8
theorem finite_hit (r n : ℕ) (P : Profile → Prop) :
    Finite {p : Profile // p.hit r n ∧ P p} := by sorry
instance instFiniteProfiles (r n : ℕ) : Finite {p : Profile // p.hit r n} := by sorry
end B3

-- Binary3.Double
namespace B3
namespace Double
/-- A factorization of r with factor difference zero or one. -/
abbrev Root (r : ℕ) :=
  {jd : ℕ × Bool // jd.1 * (jd.1 + jd.2.toNat) = r}
theorem root_unique {r : ℕ} (hr : 2 ≤ r) : Subsingleton (Root r) := by sorry
theorem root_exists (r : ℕ) : Nonempty (Root r) ↔ exceptional r := by sorry
/-- Initial letter and one of the ordinary or exceptional patterns with two free excesses. -/
abbrev Code (r : ℕ) := Bool × ((Bool × Bool) ⊕ Root r)
/-- A hit with t at most r and exactly one long run of each letter. -/
abbrev Good (r n : ℕ) (p : Profile) :=
  p.hit r n ∧ p.t ≤ r ∧ p.x = 1 ∧ p.y = 1
theorem good_iff {p : Profile} {r n : ℕ} :
    Good r n p ↔ p.x = 1 ∧ p.y = 1 ∧ p.t ≤ r ∧ p.v ≤ p.t ∧ p.w ≤ p.u ∧
      p.t.choose p.v * p.u.choose p.w = r ∧ 4 + p.t + p.u + p.e + p.f = n := by sorry
/-- Place the available excess on the second letter for a given run pattern. -/
def start (n : ℕ) (s d : Bool) (t : ℕ) (a b : Bool) (v w : ℕ) : Profile :=
  ⟨s, d, t, a, b, v, w, 0, n - (4 + t + (t + d.toNat))⟩
/-- Starting profile of a coded pattern before distributing the excess. -/
def first {r : ℕ} (n : ℕ) : Code r → Profile
  | (s, .inl (false, a)) => start n s false r a (!a) (!a).toNat a.toNat
  | (s, .inl (true, a)) => start n s true (r-1) a (!a) 0 1
  | (s, .inr q) => start n s q.val.2 q.val.1 false false 1 1
theorem first_good {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+5 ≤ n) (c : Code r) :
    Good r n (first n c) := by sorry
theorem first_zero {r n : ℕ} (c : Code r) : (first n c).e = 0 := by sorry
theorem first_inj {r n : ℕ} (hr : 2 ≤ r) :
    Function.Injective (first (r:=r) n) := by sorry
theorem first_surj {r n : ℕ} (hr : 2 ≤ r) {p : Profile} (hp : Good r n p)
    (he : p.e = 0) : ∃ c : Code r, first n c = p := by sorry
end Double
end B3

-- Binary3.Ramps
namespace B3
open Double
/-- Total number of excess allocations for exceptional roots for one initial letter. -/
noncomputable def bonus (r n : ℕ) :=
  Nat.card (Σ j : Root r, Fin (n - (2*j.val.1 + 3 + j.val.2.toNat)))
/-- Positive-part main term for the number of classes at any length. -/
noncomputable def ramps (r n : ℕ) :=
  4*(n-(2*r+3)) + 4*(n-(2*r+2)) + 2*bonus r n
theorem no_bonus {r : ℕ} (h : ¬ exceptional r) (n : ℕ) : bonus r n = 0 := by sorry
theorem root_bonus {r j : ℕ} {d : Bool} (hr : 2 ≤ r)
    (h : j*(j+d.toNat)=r) (n : ℕ) : bonus r n = n-(2*j+3+d.toNat) := by sorry
namespace Double
/-- Number of possible allocations for one pattern. -/
def capacity {r : ℕ} (n : ℕ) (c : Code r) :=
  n - (3 + (first n c).t + (first n c).u)
/-- A pattern together with a valid allocation index. -/
abbrev Slots (r n : ℕ) := Σ c : Code r, Fin (capacity n c)
theorem slot_count {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    Nat.card (Slots r n) = ramps r n := by sorry
/-- Assign i excess letters to the first letter and the balance to the second. -/
def fill (p : Profile) (i : ℕ) := {p with e:=i, f:=p.f-i}
/-- Move both excesses to the second letter. -/
def erase (p : Profile) := {p with e:=0, f:=p.e+p.f}
theorem room {r : ℕ} (n : ℕ) (c : Code r) :
    (first n c).f = n-(4+(first n c).t+(first n c).u) := by sorry
theorem all_lengths {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    Nat.card {p : Profile // p.hit r n ∧ p.t ≤ r ∧ p.x=1 ∧ p.y=1} = ramps r n := by sorry
end Double
theorem double_count {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+5 ≤ n) :
    Nat.card {p : Profile // p.hit r (n+1) ∧ p.t ≤ r ∧ p.x = 1 ∧ p.y = 1} =
    Nat.card {p : Profile // p.hit r n ∧ p.t ≤ r ∧ p.x = 1 ∧ p.y = 1} + slope r := by sorry
end B3

-- Binary3.Bounds
namespace B3
theorem interior {k n : ℕ} (lo : 0 < k) (hi : k < n) : n ≤ n.choose k := by sorry
theorem multi_bound {x e r : ℕ} (h : x.multichoose e ≤ r) :
    x ≤ 1 ∨ e = 0 ∨ x + e ≤ r + 1 := by sorry
theorem hit_bounds {p : Profile} {r n : ℕ} (h : p.hit r n) :
    (p.v = 0 ∨ p.v = p.t ∨ p.t ≤ r) ∧ (p.w = 0 ∨ p.w = p.u ∨ p.u ≤ r) ∧
    (p.x ≤ 1 ∨ p.e = 0 ∨ p.x + p.e ≤ r+1) ∧ (p.y ≤ 1 ∨ p.f = 0 ∨ p.y + p.f ≤ r+1) := by sorry
end B3

-- Binary3.Caps
namespace B3
theorem coords (p : Profile) :
    p.u ≤ p.t+1 ∧ p.y ≤ p.w+1 ∧ p.x ≤ p.v+2 ∧
    (p.x > p.v+1 → p.u = p.t+1 ∧ p.y = p.w) ∧
    (p.u = p.t+1 → p.y = p.w) := by sorry
theorem caps {p : Profile} {r n : ℕ} (hr : 2 ≤ r) (h : p.hit r n) (ht : p.t ≤ r) :
    (p.x ≠ 1 → p.x + p.e ≤ r+1) ∧ (p.y ≠ 1 → p.y + p.f ≤ r+1) := by sorry
theorem short {p : Profile} {r n : ℕ} (hr : 2 ≤ r) (h : p.hit r n) (ht : p.t ≤ r)
    (hx : p.x ≠ 1) (hy : p.y ≠ 1) : n ≤ 4*r+5 := by sorry
end B3

-- Binary3.Single
namespace B3
/-- Exactly one of the two long-run counts equals one. -/
def Single (p : Profile) : Prop :=
  (p.x = 1 ∧ p.y ≠ 1) ∨ (p.x ≠ 1 ∧ p.y = 1)
theorem single_count {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+5 ≤ n) :
    Nat.card {p : Profile // p.hit r (n+1) ∧ p.t ≤ r ∧ Single p} =
    Nat.card {p : Profile // p.hit r n ∧ p.t ≤ r ∧ Single p} := by sorry
end B3

-- Binary3.Boundary
namespace B3
namespace Boundary
/-- Hit at the last exceptional length with bounded run count and no free excess. -/
abbrev AtEdge (r : ℕ) (p : Profile) : Prop :=
  p.hit r (4*r+5) ∧ p.t ≤ r ∧ p.x ≠ 1 ∧ p.y ≠ 1
theorem saturated {r : ℕ} (hr : 2 ≤ r) {p : Profile} (h : AtEdge r p) :
    p.t = r ∧ p.d = true ∧ p.w = r+1 ∧ p.f = 0 ∧ p.x + p.e = r+1 := by sorry
/-- Three boundary patterns, each with a choice of first letter. -/
abbrev Choice := Bool ⊕ Bool ⊕ Bool
/-- Profile underlying the boundary table. -/
def model (r : ℕ) (s a : Bool) (v e : ℕ) : Profile :=
  ⟨s, true, r, a, a, v, r+1, e, 0⟩
/-- Boundary profiles indexed by pattern and initial letter. -/
def table (r : ℕ) : Choice → Profile
  | .inl s => model r s true 0 (r-1)
  | .inr (.inl s) => model r s false r 1
  | .inr (.inr s) => model r s true (r-1) 0
theorem table_ok {r : ℕ} (hr : 2 ≤ r) (c : Choice) :
    AtEdge r (table r c) := by sorry
theorem table_inj {r : ℕ} (hr : 2 ≤ r) : Function.Injective (table r) := by sorry
theorem table_complete {r : ℕ} (hr : 2 ≤ r) {p : Profile} (h : AtEdge r p) :
    ∃ c, table r c = p := by sorry
end Boundary
open Boundary in
theorem boundary_count {r : ℕ} (hr : 2 ≤ r) :
    Nat.card {p : Profile // p.hit r (4*r+5) ∧ p.t ≤ r ∧ p.x ≠ 1 ∧ p.y ≠ 1} = 6 := by sorry
end B3

-- Binary3.Large
namespace B3
theorem large_shape {p : Profile} {r n : ℕ} (hr : 2 ≤ r)
    (h : p.hit r n) (ht : r < p.t) :
    p.d = true ∧ p.a = true ∧ p.b = true ∧ p.v = 0 ∧
    (p.w = 0 ∨ p.w = p.t + 1) ∧ p.e = r - 1 ∧ p.f = 0 := by sorry
namespace Large
/-- Candidate with run parameter obtained by division by two. -/
def low (r n : ℕ) (s : Bool) : Profile :=
  ⟨s, true, (n - (r+4))/2, true, true, 0, 0, r-1, 0⟩
/-- Candidate with run parameter obtained by division by three. -/
def high (r n : ℕ) (s : Bool) : Profile :=
  let t := (n - (r+5))/3
  ⟨s, true, t, true, true, 0, t+1, r-1, 0⟩
theorem low_hit {r n : ℕ} (hr : 2 ≤ r)
    (hm : 3*r+4 < n ∧ (n - (r+4)) % 2 = 0) (s : Bool) :
    (low r n s).hit r n ∧ r < (low r n s).t := by sorry
theorem high_hit {r n : ℕ} (hr : 2 ≤ r)
    (hm : 4*r+5 < n ∧ (n - (r+5)) % 3 = 0) (s : Bool) :
    (high r n s).hit r n ∧ r < (high r n s).t := by sorry
theorem all_lengths {r n : ℕ} (hr : 2 ≤ r) :
    Nat.card {p : Profile // p.hit r n ∧ r < p.t} =
      (if 3*r+4 < n ∧ (n - (r+4)) % 2 = 0 then 2 else 0) +
      (if 4*r+5 < n ∧ (n - (r+5)) % 3 = 0 then 2 else 0) := by sorry
end Large
theorem large_count {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+6 ≤ n) :
    Nat.card {p : Profile // p.hit r n ∧ r < p.t} =
      (if (n - (r+4)) % 2 = 0 then 2 else 0) +
      (if (n - (r+5)) % 3 = 0 then 2 else 0) := by sorry
theorem large_boundary {r : ℕ} (hr : 2 ≤ r) :
    Nat.card {p : Profile // p.hit r (4*r+5) ∧ r < p.t} =
      (if (4*r+5 - (r+4)) % 2 = 0 then 2 else 0) := by sorry
end B3

-- Binary3.Period
namespace B3
/-- Sum of weighted congruence indicators in the tail. -/
def wave (r n : ℕ) : ℕ :=
  (if (n - (r+4)) % 2 = 0 then 2 else 0) +
  (if (n - (r+5)) % 3 = 0 then 2 else 0)
theorem wave_le (r n : ℕ) : wave r n ≤ 4 := by sorry
theorem wave_max {r n : ℕ} (hn : 4*r+5 ≤ n) :
    wave r n = 4 ↔ (n - (r+2)) % 6 = 0 := by sorry
theorem wave_shift {r n k : ℕ} (hn : 4*r+5 ≤ n) (hk : 6 ∣ k) :
    wave r (n+k) = wave r n := by sorry
theorem wave_six {r n : ℕ} (hn : 4*r+5 ≤ n) : wave r (n+6) = wave r n := by sorry
theorem shift_step {r : ℕ} (C : ℕ → ℕ)
    (ha : ∀ n, 4*r+6 ≤ n → C (n+1) + wave r n = C n + slope r + wave r (n+1))
    (n k : ℕ) (hn : 4*r+6 ≤ n) :
    C (n+k) + wave r n = C n + k * slope r + wave r (n+k) := by sorry
theorem six_step {r : ℕ} (C : ℕ → ℕ)
    (ha : ∀ n, 4*r+6 ≤ n → C (n+1) + wave r n = C n + slope r + wave r (n+1))
    (n : ℕ) (hn : 4*r+6 ≤ n) : C (n+6) = C n + 6 * slope r := by sorry
theorem affine_period_iff {r : ℕ} (hr : 2 ≤ r) (C : ℕ → ℕ)
    (ha : ∀ n, 4*r+6 ≤ n → C (n+1) + wave r n = C n + slope r + wave r (n+1))
    (k : ℕ) :
    (∃ N, ∀ n, N ≤ n → C (n+2*k) + C n = 2 * C (n+k)) ↔ 6 ∣ k := by sorry
theorem least_step {r : ℕ} (hr : 2 ≤ r) (C : ℕ → ℕ)
    (ha : ∀ n, 4*r+6 ≤ n → C (n+1) + wave r n = C n + slope r + wave r (n+1))
    {N k c : ℕ} (h : ∀ n, N ≤ n → C (n+k) = C n + c) :
    6 ∣ k ∧ c = k * slope r := by sorry
end B3

-- Binary3.Words
namespace B3
/-- End runs and two alternating lists of interior run lengths, each length encoded minus one. -/
@[ext] structure Runs where
  s : Bool
  d : Bool
  left : ℕ
  right : ℕ
  xs : List ℕ
  ys : List ℕ
  ok : ys.length = xs.length + d.toNat
/-- Test whether a run has length at least two. -/
def long (z : ℕ) : Bool := decide (0 < z)
/-- Number of long runs in a list of encoded lengths. -/
def longs (zs : List ℕ) := (zs.filter long).length
/-- Total length beyond the first two letters of each run. -/
def extra (zs : List ℕ) := (zs.map (fun z => z - 1)).sum
/-- Extract the run statistics. -/
def Runs.profile (q : Runs) : Profile :=
  ⟨q.s, q.d, q.xs.length, long q.left, long q.right,
   longs q.xs, longs q.ys,
   extra q.xs + (q.left - 1) + (if q.d then q.right - 1 else 0),
   extra q.ys + (if q.d then 0 else q.right - 1)⟩
/-- A run of length k plus one. -/
def block (s : Bool) (k : ℕ) := List.replicate (k+1) s
/-- Interleave the opposite and initial letters in the interior runs. -/
def inside (s : Bool) : List ℕ → List ℕ → List Bool
  | x::xs, y::ys => block (!s) y ++ block s x ++ inside s xs ys
  | [], y::_ => block (!s) y
  | _, _ => []
/-- Concatenate the encoded runs. -/
def Runs.word (q : Runs) :=
  block q.s q.left ++ inside q.s q.xs q.ys ++ block (if q.d then q.s else !q.s) q.right
/-- Both letters occur. -/
def Mixed (w : List Bool) := true ∈ w ∧ false ∈ w
/-- Count contiguous occurrences, advancing one position even after a match. -/
def occ (u : List Bool) : List Bool → ℕ
  | [] => 0
  | b::bs => (if (b::bs).take u.length = u then 1 else 0) + occ u bs
/-- Equality of all nonempty factor counts through length three. -/
def Same (w z : List Bool) := ∀ u : List Bool, 1 ≤ u.length → u.length ≤ 3 → occ u w = occ u z
end B3

-- Binary3.RunWords
namespace B3
theorem word_mixed (q : Runs) : Mixed q.word := by sorry
theorem word_inj : Function.Injective Runs.word := by sorry
theorem word_surj (w : List Bool) (h : Mixed w) : ∃ q : Runs, q.word = w := by sorry
theorem word_length (q : Runs) : q.word.length = q.profile.len := by sorry
end B3

-- Binary3.Fibres
namespace B3
theorem profile_valid (q : Runs) : q.profile.valid := by sorry
theorem fibre_card_all (p : Profile) :
    Nat.card {q : Runs // q.profile = p} = p.size := by sorry
theorem fibre_card (p : Profile) (_hp : p.valid) :
    Nat.card {q : Runs // q.profile = p} = p.size := by sorry
end B3

-- Binary3.Equivalence
namespace B3
namespace Factor
/-- Indicator that u is a prefix of w. -/
def front (u w : List Bool) := if w.take u.length = u then 1 else 0
theorem left_sum (a : Bool) (u w : List Bool) :
    occ (a::u) w = front (a::u) w + occ (false::a::u) w + occ (true::a::u) w := by sorry
theorem right_one (a : Bool) (w : List Bool) :
    occ [a] w = front [a] w.reverse + occ [a,false] w + occ [a,true] w := by sorry
theorem right_two (a b : Bool) (w : List Bool) :
    occ [a,b] w = front [b,a] w.reverse + occ [a,b,false] w + occ [a,b,true] w := by sorry
/-- Counts of one, two and three repeated letters and the prefix and suffix indicators of lengths one and two. -/
structure Sig where
  single : ℕ
  double : ℕ
  triple : ℕ
  first : ℕ
  firstPair : ℕ
  last : ℕ
  lastPair : ℕ
/-- Read the signature directly from the word. -/
def readWord (w : List Bool) (c : Bool) : Sig :=
  ⟨occ [c] w, occ [c,c] w, occ [c,c,c] w, front [c] w, front [c,c] w,
   front [c] w.reverse, front [c,c] w.reverse⟩
theorem sufficient (w z : List Bool) (hw : 2 ≤ w.length) (hz : 2 ≤ z.length) :
    Same w z ↔ ∀ c, readWord w c = readWord z c := by sorry
/-- Last letter given the first letter and the endpoint equality flag. -/
def finalBit (s d : Bool) := if d then s else !s
/-- Recover the signature from profile data. -/
def readProfile (p : Profile) (c : Bool) : Sig :=
  let nr := if p.s = c then p.t + 1 + p.d.toNat else p.u + (!p.d).toNat
  let nl := if p.s = c then p.x else p.y
  let ne := if p.s = c then p.e else p.f
  ⟨nr + nl + ne, nl + ne, ne,
   if p.s = c then 1 else 0, if p.s = c then p.a.toNat else 0,
   if finalBit p.s p.d = c then 1 else 0, if finalBit p.s p.d = c then p.b.toNat else 0⟩
theorem read_eq (q : Runs) (c : Bool) : readWord q.word c = readProfile q.profile c := by sorry
theorem reconstruct (p q : Profile)
    (h : ∀ c, readProfile p c = readProfile q c) : p = q := by sorry
end Factor
open Factor in
theorem same_iff (q p : Runs) : Same q.word p.word ↔ q.profile = p.profile := by sorry
end B3

-- Binary3.ClassCount
namespace B3
/-- The class of a word under equality of factor counts. -/
def cls (w : List Bool) : Set (List Bool) := {z | z.length = w.length ∧ Same w z}
/-- Distinct classes of length n with exactly r elements. -/
abbrev ClassSets (r n : ℕ) :=
  {S : Set (List Bool) // (∃ w, w.length = n ∧ cls w = S) ∧ Nat.card S = r}
/-- Number of distinct classes in ClassSets. -/
noncomputable def classes (r n : ℕ) := Nat.card (ClassSets r n)
theorem singleton_of_not_mixed (w : List Bool) (h : ¬Mixed w) : Nat.card (cls w) = 1 := by sorry
theorem classes_eq {r : ℕ} (hr : 2 ≤ r) (n : ℕ) : classes r n = count r n := by sorry
end B3

-- Binary3.Split
namespace B3
/-- Number of hit profiles satisfying an additional predicate. -/
noncomputable def part (r n : ℕ) (P : Profile → Prop) :=
  Nat.card {p : Profile // p.hit r n ∧ P p}
/-- Contribution with bounded t and both excesses free. -/
noncomputable def doublePart (r n : ℕ) :=
  part r n (fun p => p.t ≤ r ∧ p.x = 1 ∧ p.y = 1)
/-- Contribution with bounded t and one excess free. -/
noncomputable def singlePart (r n : ℕ) :=
  part r n (fun p => p.t ≤ r ∧ Single p)
/-- Contribution with bounded t and neither excess free. -/
noncomputable def fixedPart (r n : ℕ) :=
  part r n (fun p => p.t ≤ r ∧ p.x ≠ 1 ∧ p.y ≠ 1)
/-- Contribution with t greater than r. -/
noncomputable def tailPart (r n : ℕ) := part r n (fun p => r < p.t)
theorem four_parts {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    classes r n = doublePart r n + singlePart r n + fixedPart r n + tailPart r n := by sorry
theorem fixed_zero {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+6 ≤ n) : fixedPart r n = 0 := by sorry
theorem corrected {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+5 ≤ n) :
    classes r n = doublePart r n + singlePart r n + wave r n +
      (if n = 4*r+5 then 4 else 0) := by sorry
theorem first_difference {r : ℕ} (hr : 2 ≤ r) (n : ℕ) (hn : 4*r+5 ≤ n) :
    classes r (n+1) + wave r n + (if n = 4*r+5 then 4 else 0) =
      classes r n + slope r + wave r (n+1) := by sorry
theorem tail_step {r : ℕ} (hr : 2 ≤ r) (n : ℕ) (hn : 4*r+6 ≤ n) :
    classes r (n+1) + wave r n = classes r n + slope r + wave r (n+1) := by sorry
end B3

-- Binary3.Law
namespace B3
theorem affine {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+6 ≤ n) (k : ℕ) :
    classes r (n+k) + wave r n = classes r n + k * slope r + wave r (n+k) := by sorry
theorem increment {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+6 ≤ n) :
    classes r (n+6) = classes r n + 6 * slope r := by sorry
theorem sharp {r : ℕ} (hr : 2 ≤ r) :
    classes r (4*r+5+6) + 4 = classes r (4*r+5) + 6 * slope r := by sorry
theorem exact_step {r N k c : ℕ} (hr : 2 ≤ r)
    (h : ∀ n, N ≤ n → classes r (n+k) = classes r n + c) :
    6 ∣ k ∧ c = k * slope r := by sorry
theorem period {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    (∃ N, ∀ n, N ≤ n → classes r (n+2*k) + classes r n = 2 * classes r (n+k)) ↔ 6 ∣ k := by sorry
theorem values (r : ℕ) : (exceptional r → 6*slope r = 60) ∧
    (¬ exceptional r → 6*slope r = 48) := by sorry
theorem last_error {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+5 ≤ n) :
    classes r (n+5) + classes r n =
    classes r (n+3) + classes r (n+2) + (if n = 4*r+5 then 4 else 0) := by sorry
/-- Coefficient after multiplication by the product of one minus z squared and one minus z cubed. -/
noncomputable def numerator (r n : ℕ) : ℤ :=
  let c (k : ℕ) : ℤ := if k ≤ n then classes r (n-k) else 0
  c 0 - c 2 - c 3 + c 5
theorem top_coefficient {r : ℕ} (hr : 2 ≤ r) (n : ℕ) (hn : 4*r+10 ≤ n) :
    numerator r n = if n = 4*r+10 then 4 else 0 := by sorry
end B3

-- Binary3.Order
namespace B3
/-- Second forward difference of the counting sequence. -/
noncomputable def diff (r n : ℕ) : ℤ :=
  (classes r (n+2) : ℤ) - 2*(classes r (n+1) : ℤ) + classes r n
theorem diff_wave {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+6 ≤ n) :
    diff r n = (wave r (n+2) : ℤ) - 2*(wave r (n+1) : ℤ) + wave r n := by sorry
theorem classify_order {r : ℕ} (hr : 2 ≤ r) (N : ℕ) (a b c d e f : ℤ)
    (h : ∀ n, N ≤ n → a * classes r n + b * classes r (n+1) + c * classes r (n+2) +
      d * classes r (n+3) + e * classes r (n+4) = f) :
    b = a ∧ c = 0 ∧ d = -a ∧ e = -a ∧ f = -(6 * (slope r : ℤ)) * a := by sorry
theorem minimal_order {r : ℕ} (hr : 2 ≤ r) (N : ℕ) (a b c d e : ℤ)
    (h : ∀ n, N ≤ n → a * classes r n + b * classes r (n+1) + c * classes r (n+2) +
      d * classes r (n+3) + e * classes r (n+4) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by sorry
end B3

-- Binary3.Denominator
namespace B3
/-- Coefficient after multiplication by the polynomial with ascending coefficients a through f. -/
noncomputable def coeff (r : ℕ) (a b c d e f : ℤ) (n : ℕ) :=
  let t (k : ℕ) : ℤ := if k ≤ n then classes r (n-k) else 0
  a*t 0 + b*t 1 + c*t 2 + d*t 3 + e*t 4 + f*t 5
theorem numerator_coeff (r n : ℕ) :
    coeff r 1 0 (-1) (-1) 0 1 n = numerator r n := by sorry
theorem denominator {r : ℕ} (hr : 2 ≤ r) (a b c d e f : ℤ) :
    (∃ M, ∀ n, M ≤ n → coeff r a b c d e f n = 0) ↔
      b = 0 ∧ c = -a ∧ d = -a ∧ e = 0 ∧ f = a := by sorry
end B3

-- Binary3.Example
namespace B3
/-- First example word with false representing zero. -/
def word000100 : List Bool := [false, false, false, true,  false, false]
/-- Second example word with false representing zero. -/
def word001000 : List Bool := [false, false, true,  false, false, false]
theorem example_class : cls word000100 = {word000100, word001000} := by sorry
theorem example_card : Nat.card (cls word000100) = 2 := by sorry
theorem example_lengths : word000100.length = 6 ∧ word001000.length = 6 := by sorry
end B3

-- Binary3.Formula
namespace B3
/-- Constant term after removing the slope and the periodic correction at the onset. -/
noncomputable def intercept (r : ℕ) : ℤ :=
  (classes r (4*r+6) : ℤ) - ((4*r+6 : ℕ) : ℤ) * slope r - wave r (4*r+6)
theorem formula {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+5 ≤ n) :
    (classes r n : ℤ) = (n : ℤ) * slope r + intercept r + wave r n +
      (if n = 4*r+5 then 4 else 0) := by sorry
theorem constant_iff {r k c : ℕ} (hr : 2 ≤ r) :
    (∃ N, ∀ n, N ≤ n → classes r (n+k) = classes r n + c) ↔
    6 ∣ k ∧ c = k * slope r := by sorry
end B3

-- Binary3.Rows
namespace B3
/-- Slope, intercept and four counts immediately before and at the onset and six steps later. -/
def Row (r s : ℕ) (z : ℤ) (p x q y : ℕ) : Prop :=
  slope r = s ∧ intercept r = z ∧ classes r (4*r+5) = p ∧ classes r (4*r+6) = x ∧
  classes r (4*r+5+6) = q ∧ classes r (4*r+6+6) = y
/-- Conjunction of the five rows of the table. -/
def PrintedRows : Prop :=
  Row 2 10 (-14) 122 128 178 188 ∧
  Row 3 8 8 152 152 196 200 ∧
  Row 4 10 (-4) 212 218 268 278 ∧
  Row 5 8 (-24) 184 184 228 232 ∧
  Row 6 10 14 310 316 366 376
theorem rows_of_anchors
    (h : classes 2 14 = 128 ∧ classes 3 18 = 152 ∧ classes 4 22 = 218 ∧
      classes 5 26 = 184 ∧ classes 6 30 = 316) : PrintedRows := by sorry
end B3

-- Binary3.Table
namespace B3
namespace Table
end Table
theorem table_anchors : classes 2 14 = 128 ∧ classes 3 18 = 152 ∧
    classes 4 22 = 218 ∧ classes 5 26 = 184 ∧ classes 6 30 = 316 := by sorry
end B3

-- Binary3.Balance
namespace B3
namespace Balance
/-- Product of the two multiset coefficients. -/
def mass (x y e f : ℕ) := x.multichoose e * y.multichoose f
/-- Test which side of the adjacent-term comparison holds. -/
def side (x y e f : ℕ) := decide ((y-1)*(e+1) ≤ (x-1)*f)
theorem cross (a b e f : ℕ) :
    mass (a+1) (b+1) (e+1) f * ((e+1)*(b+f+1)) =
    mass (a+1) (b+1) e (f+1) * ((f+1)*(a+e+1)) := by sorry
theorem unique {x y e f g h : ℕ} (hx : x = 0 → e = 0) (hy : y = 0 → f = 0)
    (hx' : x = 0 → g = 0) (hy' : y = 0 → h = 0) (nd : x ≠ 1 ∨ y ≠ 1)
    (len : e+f = g+h) (hm : mass x y e f = mass x y g h)
    (hs : side x y e f = side x y g h) : e = g ∧ f = h := by sorry
end Balance
end B3

-- Binary3.Fold
namespace B3
namespace Fold
/-- Distance from the nearer edge of a binomial row. -/
def dist (m j : ℕ) := min j (m-j)
/-- Flag for the upper index including the centre. -/
def upper (m j : ℕ) := decide (m-j ≤ j)
theorem power {m k : ℕ} (h : 2*k ≤ m) : 2^k ≤ m.choose k := by sorry
theorem fold_eq {m j : ℕ} (h : j ≤ m) : m.choose (dist m j) = m.choose j := by sorry
theorem small {m j r : ℕ} (h : j ≤ m) (h' : m.choose j ≤ r) :
    dist m j < Nat.log 2 r + 1 := by sorry
theorem unfold_eq {m j k : ℕ} (h : j ≤ m) (h' : k ≤ m)
    (hd : dist m j = dist m k) (hs : upper m j = upper m k) : j = k := by sorry
theorem strict {m n j : ℕ} (h : j ≤ m) (hj : 0 < j) (hm : m < n) :
    m.choose j < n.choose j := by sorry
theorem inverse {m n j k : ℕ} (hj : j ≤ m) (hk : k ≤ n)
    (h : 1 < m.choose j) (he : m.choose j = n.choose k)
    (hd : dist m j = dist n k) (hs : upper m j = upper n k) : m = n ∧ j = k := by sorry
theorem pair_lt {m n d j k : ℕ} (h : m < n) (hj : j ≤ m) (hk : k ≤ m+d)
    (hz : 1 < m.choose j * (m+d).choose k) :
    m.choose j * (m+d).choose k < n.choose j * (n+d).choose k := by sorry
end Fold
end B3

-- Binary3.Recover
namespace B3
namespace Recover
open Fold
/-- Product of the two internal binomial coefficients. -/
def inner (p : Profile) := p.t.choose p.v * p.u.choose p.w
/-- Number of allocations for the initial letter. -/
def left (p : Profile) := p.x.multichoose p.e
/-- Number of allocations for the opposite letter. -/
def right (p : Profile) := p.y.multichoose p.f
theorem product {r n : ℕ} {p : Profile} (h : p.hit r n) : inner p * (left p * right p) = r := by sorry
theorem positive {r n : ℕ} {p : Profile} (h : p.hit r n) :
    0 < inner p ∧ 0 < left p ∧ 0 < right p := by sorry
/-- Six bits recording run flags and choices of binomial indices. -/
abbrev Frame := Bool × Bool × Bool × Bool × Bool × Bool
/-- Read the six bits from a profile. -/
def frame (p : Profile) : Frame :=
  (p.s, p.d, p.a, p.b, upper p.t p.v, upper p.u p.w)
theorem fold_product (p : Profile) (hp : p.valid) :
    p.t.choose (dist p.t p.v) * (p.t+p.d.toNat).choose (dist p.u p.w) = inner p := by sorry
theorem regular_lt {p q : Profile} (hp : p.valid) (hq : q.valid)
    (fr : frame p = frame q) (hd : dist p.t p.v = dist q.t q.v)
    (he : dist p.u p.w = dist q.u q.w) (hi : 1 < inner p)
    (ht : p.t < q.t) : inner p < inner q := by sorry
/-- At least one long-run count differs from one. -/
def other (p : Profile) : Prop := p.x ≠ 1 ∨ p.y ≠ 1
theorem regular {r n : ℕ} {p q : Profile} (hp : p.hit r n) (hq : q.hit r n)
    (nd : other p) (fr : frame p = frame q) (ip : 1 < inner p)
    (hi : inner p = inner q) (hd : dist p.t p.v = dist q.t q.v)
    (he : dist p.u p.w = dist q.u q.w)
    (hs : Balance.side p.x p.y p.e p.f = Balance.side q.x q.y q.e q.f) : p = q := by sorry
theorem extremes {p : Profile} (hp : p.valid) (h : ¬ 1 < inner p) :
    (p.v=0 ∨ p.v=p.t) ∧ (p.w=0 ∨ p.w=p.u) ∧ inner p=1 := by sorry
theorem flat_frame {p q : Profile} (hp : p.valid) (hq : q.valid)
    (ip : ¬ 1 < inner p) (iq : ¬ 1 < inner q) (fr : frame p = frame q) :
    (p.v=p.t ∧ q.v=q.t ∨ p.v=0 ∧ q.v=0 ∧ 0<p.t ∧ 0<q.t) ∧
    (p.w=p.u ∧ q.w=q.u ∨ p.w=0 ∧ q.w=0 ∧ 0<p.u ∧ 0<q.u) := by sorry
theorem multi_unique {x e g : ℕ} (vx : x=0 → e=0) (vg : x=0 → g=0)
    (hn : x ≠ 1) (hm : x.multichoose e = x.multichoose g) : e=g := by sorry
end Recover
end B3

-- Binary3.Flat
namespace B3.Recover
open Fold
theorem flat {r n : ℕ} {p q : Profile} (hp : p.hit r n) (hq : q.hit r n)
    (ip : ¬ 1 < inner p) (iq : ¬ 1 < inner q) (fr : frame p = frame q)
    (ht : p.t=q.t) (nd : other p) (he : left p=left q ∨ right p=right q) : p=q := by sorry
/-- All first-letter interior runs are long and the first allocation factor is nontrivial. -/
def activeX (p : Profile) := p.v=p.t ∧ 1 < left p
/-- All opposite-letter interior runs are long and the second allocation factor is nontrivial. -/
def activeY (p : Profile) := p.w=p.u ∧ 1 < right p
theorem plain {r n : ℕ} {p : Profile} (hr : 2 ≤ r) (hp : p.hit r n)
    (ip : ¬ 1 < inner p) (hx : ¬ activeX p) (hy : ¬ activeY p) :
    p.v=0 ∧ 0<p.t ∧ p.x=2 ∧ p.u=p.t+1 ∧ p.y=p.w ∧ p.f=0 ∧ p.e=r-1 := by sorry
theorem direct {r n : ℕ} {p q : Profile} (hr : 2 ≤ r) (hp : p.hit r n) (hq : q.hit r n)
    (ip : ¬ 1 < inner p) (iq : ¬ 1 < inner q) (fr : frame p = frame q)
    (ax : ¬ activeX p) (ay : ¬ activeY p) (bx : ¬ activeX q) (by' : ¬ activeY q) : p=q := by sorry
theorem inv_mass {x y e f : ℕ} (h : 1 < x.multichoose e)
    (g : x.multichoose e = y.multichoose f) (a : x=0 → e=0) (b : y=0 → f=0)
    (hd : dist (x+e-1) e = dist (y+f-1) f)
    (hs : upper (x+e-1) e = upper (y+f-1) f) : x=y := by sorry
end B3.Recover

-- Binary3.Uniform
namespace B3
/-- Count outside the two-free patterns. -/
noncomputable def remainder (r n : ℕ) := part r n Recover.other
/-- Binary digit count for positive r. -/
def width (r : ℕ) := Nat.log 2 r + 1
/-- Number of positive divisors. -/
def tau (r : ℕ) := r.divisors.card
/-- Explicit cardinality bound for the remaining profiles. -/
def budget (r : ℕ) := 128 * tau r * (width r ^ 2 + 2 * width r) + 64
namespace Recover
open Fold
/-- The six flags together with a divisor and folded indices, or a trivial selection. -/
abbrev Key (r : ℕ) := Frame ×
  ((↥r.divisors × Fin (width r) × Fin (width r) × Bool) ⊕
   (Bool × ↥r.divisors × Fin (width r) × Bool) ⊕ Unit)
theorem key_count (r : ℕ) : Nat.card (Key r) = budget r := by sorry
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
theorem recover_v1 {r n : ℕ} {p q : Profile} (hr : 2 ≤ r) (hp : p.hit r n)
    (hq : q.hit r n) (nd : other p) (h : encode_v1 hr p hp = encode_v1 hr q hq) : p=q := by sorry
end Recover
theorem upper_uniform {r : ℕ} (hr : 2 ≤ r) (n : ℕ) : remainder r n ≤ budget r := by sorry
theorem split_uniform {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    classes r n = doublePart r n + remainder r n := by sorry
end B3

-- Binary3.Divisor
namespace B3
/-- Family of single-free profiles indexed by a divisor and the first letter. -/
def fromDivisor (r n : ℕ) (s : Bool) (h : ℕ) : Profile :=
  ⟨s,true,h-1,true,true,0,1,r/h-1,n-(2*h+r/h+3)⟩
theorem divisor_profile {r n h : ℕ} (hr : 2 ≤ r) (hn : 2*h+r/h+3 ≤ n)
    (a : h ∈ r.divisors) (s : Bool) :
    (fromDivisor r n s h).hit r n ∧ (fromDivisor r n s h).t ≤ r ∧
    Single (fromDivisor r n s h) := by sorry
theorem short_divisor {r n h k : ℕ}
    (hn : 2*r+(2*k+1)*(2*k+4) ≤ (2*k+1)*n)
    (hd : h ∣ r) (a : k<h) (b : 2*k<r/h) : 2*h+r/h+3 ≤ n := by sorry
theorem scale_lower {r n k : ℕ} (hr : 2 ≤ r)
    (hn : 2*r+(2*k+1)*(2*k+4) ≤ (2*k+1)*n) :
    2*tau r ≤ singlePart r n + 6*k := by sorry
theorem divisor_lower {r n : ℕ} (hr : 2 ≤ r) (hn : 2*r+4 ≤ n) :
    2*tau r ≤ singlePart r n := by sorry
theorem uniform_scale {r n k : ℕ} (hr : 2 ≤ r)
    (hn : 2*r+(2*k+1)*(2*k+4) ≤ (2*k+1)*n) :
    2*tau r ≤ remainder r n + 6*k := by sorry
theorem diagonal_lower {r : ℕ} (h : 18 ≤ r) : 2*tau r ≤ remainder r r + 6 := by sorry
theorem uniform_count {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    classes r n = ramps r n + remainder r n ∧ remainder r n ≤ budget r ∧
    (2*r+4 ≤ n → 2*tau r ≤ remainder r n) := by sorry
/-- Single-free contribution at the start of the stable tail. -/
noncomputable def correction (r : ℕ) := singlePart r (4*r+6)
theorem correction_bounds {r : ℕ} (hr : 2 ≤ r) :
    2*tau r ≤ correction r ∧ correction r ≤ budget r := by sorry
theorem intercept_parts {r : ℕ} (hr : 2 ≤ r) :
    intercept r + ((4*r+6 : ℕ) : ℤ)*slope r =
    (ramps r (4*r+6) : ℤ) + correction r := by sorry
theorem intercept_ordinary {r : ℕ} (hr : 2 ≤ r) (h : ¬ exceptional r) :
    intercept r + 16*(r:ℤ)+20 = correction r := by sorry
theorem intercept_special {r j : ℕ} {d : Bool} (hr : 2 ≤ r) (h : j*(j+d.toNat)=r) :
    intercept r + 16*(r:ℤ)+20 + 2*(2*(j:ℤ)+3+d.toNat) = correction r := by sorry
end B3

-- Binary3.Small
namespace B3
namespace Small
theorem tau_le {r : ℕ} (hr : r ≠ 0) :
    tau r ≤ ∏ p ∈ r.primeFactors, (r.factorization p + 1) := by sorry
theorem polynomial (k : ℕ) : ∃ c : ℕ, 0<c ∧ ∀ a : ℕ, (a+1)^k ≤ c * 2^a := by sorry
theorem divisor_power (k : ℕ) : ∃ c : ℕ, ∀ r : ℕ, 2≤r → tau r ^ k ≤ c*r := by sorry
theorem crude {r : ℕ} (hr : 2 ≤ r) : budget r ≤ 448 * tau r * (width r)^2 := by sorry
theorem subpower (k : ℕ) : ∃ c : ℕ, ∀ r : ℕ, 2≤r → budget r ^ k ≤ c*r := by sorry
end Small
theorem uniform_subpower (k : ℕ) : ∃ c : ℕ, ∀ r n : ℕ, 2≤r → remainder r n ^ k ≤ c*r := by sorry
theorem diagonal : ∃ N : ℕ, ∀ r : ℕ, N ≤ r → (r < classes r r ↔ exceptional r) := by sorry
end B3

-- Binary3.Rational
namespace B3
theorem occ_total (w : List Bool) : occ [false] w + occ [true] w = w.length := by sorry
theorem same_length {w z : List Bool} (h : Same w z) : w.length = z.length := by sorry
theorem finite_profiles (r n : ℕ) : Finite {p : Profile // p.hit r n} := by sorry
theorem overlap_example : occ [false,false,false] [false,false,false,false] = 2 := by sorry
theorem multichoose_empty (e : ℕ) :
    Nat.multichoose 0 e = if e=0 then 1 else 0 := by sorry
theorem rational_minimal {r : ℕ} (hr : 2 ≤ r) (N : ℕ) (a b c d e : ℚ)
    (h : ∀ n, N ≤ n → a * classes r n + b * classes r (n+1) + c * classes r (n+2) +
      d * classes r (n+3) + e * classes r (n+4) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by sorry
theorem rational_relation {r : ℕ} (hr : 2 ≤ r) (a b c d e f : ℚ) :
    (∃ N, ∀ n, N ≤ n → a * classes r n + b * classes r (n+1) + c * classes r (n+2) +
      d * classes r (n+3) + e * classes r (n+4) + f * classes r (n+5) = 0) ↔
    a=f ∧ b=0 ∧ c= -f ∧ d= -f ∧ e=0 := by sorry
theorem constant_converse {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+6 ≤ n) (a : ℤ) :
    a*classes r n + a*classes r (n+1) + (-a)*classes r (n+3) + (-a)*classes r (n+4) =
    -(6*(slope r:ℤ))*a := by sorry
end B3

-- Binary3.Quasi
namespace B3
open Polynomial
/-- Eventual representation on each residue class by a rational polynomial of unrestricted degree. -/
def Quasi (r k : ℕ) : Prop :=
  ∃ (N : ℕ) (P : ℕ → ℚ[X]), ∀ n, N ≤ n → (classes r n : ℚ) = (P (n%k)).eval (n:ℚ)
theorem quasiperiod {r k : ℕ} (hr : 2 ≤ r) (hk : 0 < k) : Quasi r k ↔ 6 ∣ k := by sorry
end B3

-- Binary3
namespace B3
theorem inhomogeneous {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+6 ≤ n) :
    classes r (n+3) + classes r (n+4) =
    classes r n + classes r (n+1) + 6 * slope r := by sorry
theorem anchored {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+6 ≤ n) :
    classes r n + wave r (4*r+6) =
    classes r (4*r+6) + (n-(4*r+6)) * slope r + wave r n := by sorry
theorem threshold {r N : ℕ} (hr : 2 ≤ r) :
    (∀ n, N ≤ n → classes r (n+6) = classes r n + 6*slope r) ↔ 4*r+6 ≤ N := by sorry
theorem printed_table : PrintedRows := by sorry
end B3

namespace B3.Fold

/-- Strict increase on the whole positive support, including a first value of one. -/
theorem pair_pos {m n d j k : ℕ} (h : m < n) (hnz : 0 < j + k)
    (hp : 0 < m.choose j * (m+d).choose k) :
    m.choose j * (m+d).choose k < n.choose j * (n+d).choose k := by sorry

end B3.Fold

namespace B3

theorem complement_runs (q : Runs) :
    ({q with s := !q.s} : Runs).word = q.word.map Bool.not ∧
    ({q with s := !q.s} : Runs).profile = {q.profile with s := !q.s} := by sorry

theorem opening_profile :
    (Runs.mk false true 2 1 [] [0] rfl).word = word000100 ∧
    (Runs.mk false true 1 2 [] [0] rfl).word = word001000 ∧
    (Runs.mk false true 2 1 [] [0] rfl).profile = Profile.mk false true 0 true true 0 0 1 0 ∧
    (Runs.mk false true 1 2 [] [0] rfl).profile = Profile.mk false true 0 true true 0 0 1 0 ∧
    (Profile.mk false true 0 true true 0 0 1 0).size = 2 ∧
    Nat.multichoose 2 1 * Nat.multichoose 0 0 = 2 := by sorry

theorem diagonal_bonus {r j : ℕ} {d : Bool} (hr : 2 ≤ r) (h : j*(j+d.toNat)=r) :
    j*j ≤ r ∧ 2*r ≤ 2*bonus r r + 4*j + 8 ∧ (100 ≤ r → 4*j+8 < r) := by sorry

end B3
