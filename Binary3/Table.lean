module
public import Binary3.Law

@[expose] public section

/-!
A bounded count at the first stable length. The outer coordinates
describe a run profile with both excesses erased. After fixing these
coordinates the length determines one excess from the other.
-/

namespace B3
namespace Table

private def clear (p : Profile) : Profile := {p with e := 0, f := 0}

private def pick (p : Profile) : ℕ := if p.x = 1 then p.f else p.e

private def fill (p : Profile) (n k : ℕ) : Profile :=
  if p.x = 1 then {p with e := n - (clear p).len - k, f := k}
  else {p with e := k, f := n - (clear p).len - k}

private def width (p : Profile) (r n : ℕ) :=
  if p.x = 1 ∧ p.y = 1 then n+1 else if p.x = 1 ∨ p.y = 1 then r+1 else 0

private def rows : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k+1, f => rows k f + f k

private def both (f : Bool → ℕ) := f false + f true

private def ways (x e : ℕ) := if x = 1 then 1 else (x+e-1).choose e

private def fastSize (p : Profile) :=
  p.t.choose p.v * p.u.choose p.w * ways p.x p.e * ways p.y p.f

private def test (p : Profile) (r n : ℕ) : ℕ :=
  letI : Decidable p.valid := by unfold Profile.valid; infer_instance
  if p.valid ∧ p.len = n ∧ fastSize p = r then 1 else 0

private def slice (p : Profile) (r n : ℕ) :=
  rows (width p r n) (fun k => test (fill p n k) r n)

private def scan (r n : ℕ) :=
  rows (r+1) fun t => both fun d => both fun s => both fun a => both fun b =>
    rows (t+1) fun v => rows (t+d.toNat+1) fun w =>
      slice ⟨s,d,t,a,b,v,w,0,0⟩ r n

private theorem numbers (c : Profile → ℕ) {r n m : ℕ} {P : Profile → Prop} {f : ℕ → ℕ}
    (bound : ∀ p, p.hit r n → P p → c p < m)
    (step : ∀ k, k < m → part r n (fun p => P p ∧ c p = k) = f k) :
    part r n P = rows m f := by
  have h (b : ℕ) (hb : b ≤ m) : part r n (fun p => P p ∧ c p < b) = rows b f := by
    induction b with
    | zero =>
      have : IsEmpty {p : Profile // p.hit r n ∧ P p ∧ c p < 0} :=
        ⟨fun p => Nat.not_lt_zero _ p.property.2.2⟩
      exact Nat.card_of_isEmpty
    | succ b ih =>
      rw [partition r n _ (fun p => P p ∧ c p < b) (fun p => P p ∧ c p = b)
        (by intro p; rw [← and_or_left]; apply and_congr_right; intro; omega)
        (by rintro p ⟨_,h₁⟩ ⟨_,h₂⟩; omega)]
      rw [ih (by omega),step b hb,rows]
  rw [← h m le_rfl]
  unfold part
  have he : (fun p : Profile => p.hit r n ∧ P p) =
      (fun p => p.hit r n ∧ P p ∧ c p < m) := by
    funext p
    exact propext ⟨fun ⟨hp,u⟩ => ⟨hp,u,bound p hp u⟩,fun ⟨hp,u,_⟩ => ⟨hp,u⟩⟩
  rw [he]

private theorem flags (c : Profile → Bool) {r n : ℕ} {P : Profile → Prop} {f : Bool → ℕ}
    (step : ∀ b, part r n (fun p => P p ∧ c p = b) = f b) :
    part r n P = both f := by
  rw [partition r n _ (fun p => P p ∧ c p = false) (fun p => P p ∧ c p = true)
    (by intro p; cases c p <;> simp)
    (by rintro p ⟨_,h₁⟩ ⟨_,h₂⟩; simp [h₁] at h₂)]
  rw [step,step,both]

private theorem ways_eq (x e : ℕ) : ways x e = x.multichoose e := by
  unfold ways
  split
  · subst x
    exact (Nat.multichoose_one e).symm
  · exact (Nat.multichoose_eq x e).symm

private theorem fill_clear (p : Profile) (n k : ℕ) :
    clear (fill p n k) = clear p ∧ pick (fill p n k) = k := by
  unfold fill
  split <;> rename_i h
  · exact ⟨rfl,ite_eq_left h⟩
  · exact ⟨rfl,ite_eq_right h⟩

private theorem fill_pick (p : Profile) : fill (clear p) p.len (pick p) = p := by
  have h : p.len = (clear p).len + p.e + p.f := rfl
  have hx : (clear p).x = p.x := rfl
  have hc : clear (clear p) = clear p := rfl
  rw [fill,hx,hc,pick]
  split
  · have he : p.len - (clear p).len - p.f = p.e := by omega
    rw [he]
    rfl
  · have hf : p.len - (clear p).len - p.e = p.f := by omega
    rw [hf]
    rfl

private theorem cell (p : Profile) (r n k : ℕ) :
    part r n (fun q => clear q = clear p ∧ pick q = k) = test (fill p n k) r n := by
  have key (q : Profile) (h : q.hit r n) (e : clear q = clear p) (g : pick q = k) :
      q = fill p n k := by
    have a := fill_pick q
    rw [e,h.2.2,g] at a
    have b : fill (clear p) n k = fill p n k := rfl
    exact a.symm.trans b
  have hsize (q : Profile) : fastSize q = q.size := by
    simp only [Profile.size,fastSize,ways_eq]
  unfold test
  split
  · rename_i h
    rw [hsize] at h
    refine Nat.card_eq_one_iff_exists.mpr ⟨⟨fill p n k,⟨h.1,h.2.2,h.2.1⟩,fill_clear p n k⟩, ?_⟩
    rintro ⟨q,hq,e,g⟩
    exact Subtype.ext (key q hq e g)
  · rename_i h
    rw [hsize] at h
    have : IsEmpty {q : Profile // q.hit r n ∧ clear q = clear p ∧ pick q = k} := by
      refine ⟨?_⟩
      rintro ⟨q,hq,e,g⟩
      rw [← key q hq e g] at h
      exact h ⟨hq.1,hq.2.2,hq.2.1⟩
    exact Nat.card_of_isEmpty

private theorem width_bound {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+6 ≤ n) (p : Profile)
    (h : p.hit r n) (ht : p.t ≤ r) : pick p < width p r n := by
  have hlen := h.2.2
  unfold Profile.len at hlen
  obtain ⟨cx,cy⟩ := caps hr h ht
  obtain ⟨_,_,ex,ey⟩ := h.1
  have hd : p.x = 1 ∨ p.y = 1 := by
    by_contra! hh
    have := short hr h ht hh.1 hh.2
    omega
  unfold pick width
  split_ifs <;> omega

private theorem slice_card {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+6 ≤ n) (p : Profile)
    (ht : p.t ≤ r) :
    part r n (fun q => clear q = clear p) = slice p r n := by
  unfold slice
  apply numbers pick
  · intro q h e
    have ht' : q.t = p.t := by
      change (clear q).t = (clear p).t
      rw [e]
    have hw : width q r n = width p r n := by
      change width (clear q) r n = width (clear p) r n
      rw [e]
    rw [← hw]
    exact width_bound hr hn q h (ht' ▸ ht)
  · exact fun k _ => cell p r n k

private theorem scan_eq {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+6 ≤ n) :
    part r n (fun p => p.t ≤ r) = scan r n := by
  unfold scan
  apply numbers Profile.t
  · intro p _ ht
    omega
  intro t ht
  apply flags Profile.d
  intro d
  apply flags Profile.s
  intro s
  apply flags Profile.a
  intro a
  apply flags Profile.b
  intro b
  apply numbers Profile.v
  · rintro p h ⟨⟨⟨⟨⟨_,h₁⟩,_⟩,_⟩,_⟩,_⟩
    exact Nat.lt_succ_of_le (h.1.1.trans_eq h₁)
  intro v _
  apply numbers Profile.w
  · rintro p h ⟨⟨⟨⟨⟨⟨_,h₁⟩,h₂⟩,_⟩,_⟩,_⟩,_⟩
    have hw := h.1.2.1
    rw [Profile.u,h₁,h₂] at hw
    exact Nat.lt_succ_of_le hw
  intro w _
  rw [← slice_card hr hn _ (by exact Nat.le_of_lt_succ ht)]
  congr 1
  funext p
  cases p
  simp only [clear,Profile.mk.injEq]
  exact propext (by
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨⟨_,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
      exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial,trivial⟩
    · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,_,_⟩
      exact ⟨⟨⟨⟨⟨⟨⟨Nat.le_of_lt_succ ht,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩)

private theorem stable_count {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+6 ≤ n) :
    classes r n = scan r n + wave r n := by
  have bridge : classes r n = part r n (fun _ => True) := by
    rw [classes_eq hr]
    simp [count, profiles, part]
  have tail : part r n (fun p => r < p.t) = wave r n := large_count hr hn
  rw [bridge, partition r n _ (fun p => p.t ≤ r) (fun p => r < p.t)
    (by intro p; simp only [true_iff]; omega) (by intro p; omega),scan_eq hr hn,tail]

-- Each check is a separate closed reduction in the kernel.
set_option maxHeartbeats 1800000

private theorem c2 : classes 2 14 = 128 := by
  rw [stable_count (by decide) (by decide)]
  decide +kernel

private theorem c3 : classes 3 18 = 152 := by
  rw [stable_count (by decide) (by decide)]
  decide +kernel

private theorem c4 : classes 4 22 = 218 := by
  rw [stable_count (by decide) (by decide)]
  decide +kernel

private theorem c5 : classes 5 26 = 184 := by
  rw [stable_count (by decide) (by decide)]
  decide +kernel

private theorem c6 : classes 6 30 = 316 := by
  rw [stable_count (by decide) (by decide)]
  decide +kernel

end Table

/-- The five first stable values used in the examples. -/
theorem table_anchors : classes 2 14 = 128 ∧ classes 3 18 = 152 ∧
    classes 4 22 = 218 ∧ classes 5 26 = 184 ∧ classes 6 30 = 316 :=
  ⟨Table.c2,Table.c3,Table.c4,Table.c5,Table.c6⟩

end B3
