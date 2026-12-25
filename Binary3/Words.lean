module
public import Binary3.Base

@[expose] public section

namespace B3
/-- Each entry records a run length minus one. -/
@[ext] structure Runs where
  s : Bool
  d : Bool
  left : ℕ
  right : ℕ
  xs : List ℕ
  ys : List ℕ
  ok : ys.length = xs.length + d.toNat
def long (z : ℕ) : Bool := decide (0 < z)
def longs (zs : List ℕ) := (zs.filter long).length
def extra (zs : List ℕ) := (zs.map (fun z => z - 1)).sum
def Runs.profile (q : Runs) : Profile :=
  ⟨q.s, q.d, q.xs.length, long q.left, long q.right,
   longs q.xs, longs q.ys,
   extra q.xs + (q.left - 1) + (if q.d then q.right - 1 else 0),
   extra q.ys + (if q.d then 0 else q.right - 1)⟩
def block (s : Bool) (k : ℕ) := List.replicate (k+1) s
def inside (s : Bool) : List ℕ → List ℕ → List Bool
  | x::xs, y::ys => block (!s) y ++ block s x ++ inside s xs ys
  | [], y::_ => block (!s) y
  | _, _ => []
def Runs.word (q : Runs) :=
  block q.s q.left ++ inside q.s q.xs q.ys ++ block (if q.d then q.s else !q.s) q.right
def Mixed (w : List Bool) := true ∈ w ∧ false ∈ w
def occ (u : List Bool) : List Bool → ℕ
  | [] => 0
  | b::bs => (if (b::bs).take u.length = u then 1 else 0) + occ u bs
def Same (w z : List Bool) := ∀ u : List Bool, 1 ≤ u.length → u.length ≤ 3 → occ u w = occ u z
end B3
