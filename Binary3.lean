module
public import Binary3.Denominator
public import Binary3.Example
public import Binary3.Rows
public import Binary3.Table
public import Binary3.Small
public import Binary3.Rational
public import Binary3.Quasi

@[expose] public section

namespace B3

/-- The unique primitive relation of width five, in the forward direction. -/
theorem inhomogeneous {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+6 ≤ n) :
    classes r (n+3) + classes r (n+4) =
    classes r n + classes r (n+1) + 6 * slope r := by
  have a := affine hr hn 1
  have b := affine hr hn 3
  have c := affine hr hn 4
  have h : wave r (n+3) + wave r (n+4) = wave r n + wave r (n+1) := by
    have p : (n+3-(r+4))%2 = (n+1-(r+4))%2 := by omega
    have q : (n+3-(r+5))%3 = (n-(r+5))%3 := by omega
    have u : (n+4-(r+4))%2 = (n-(r+4))%2 := by omega
    have v : (n+4-(r+5))%3 = (n+1-(r+5))%3 := by omega
    unfold wave
    rw [p,q,u,v]
    omega
  omega

/-- A single evaluation in the stable range fixes the intercept. -/
theorem anchored {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+6 ≤ n) :
    classes r n + wave r (4*r+6) =
    classes r (4*r+6) + (n-(4*r+6)) * slope r + wave r n := by
  have h := affine hr (n:=4*r+6) le_rfl (n-(4*r+6))
  rwa [Nat.add_sub_of_le hn] at h

/-- Including the first exceptional length gives the exact threshold. -/
theorem threshold {r N : ℕ} (hr : 2 ≤ r) :
    (∀ n, N ≤ n → classes r (n+6) = classes r n + 6*slope r) ↔ 4*r+6 ≤ N := by
  constructor
  · intro h
    by_contra! g
    have := h (4*r+5) (by omega)
    have := sharp hr
    omega
  · exact fun h _ hn => increment hr (h.trans hn)

theorem printed_table : PrintedRows := rows_of_anchors table_anchors

end B3
