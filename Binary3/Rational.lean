module
public import Binary3.Denominator
public import Binary3.Example

@[expose] public section

namespace B3

theorem occ_total (w : List Bool) : occ [false] w + occ [true] w = w.length := by
  induction w with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [occ] <;> omega

theorem same_length {w z : List Bool} (h : Same w z) : w.length = z.length := by
  rw [← occ_total,← occ_total z,h [false] (by decide) (by decide),h [true] (by decide) (by decide)]

theorem finite_profiles (r n : ℕ) : Finite {p : Profile // p.hit r n} :=
  instFiniteProfiles r n

theorem overlap_example : occ [false,false,false] [false,false,false,false] = 2 := by decide

theorem multichoose_empty (e : ℕ) :
    Nat.multichoose 0 e = if e=0 then 1 else 0 := by cases e <;> simp

private theorem clearDenominators (L : List ℚ) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ x ∈ L, ∃ a : ℤ, (a:ℚ) = (m:ℚ)*x := by
    induction L with
    | nil => exact ⟨1,one_ne_zero,by simp⟩
    | cons a l ih =>
      obtain ⟨m,hm,h⟩ := ih
      refine ⟨m*a.den, mul_ne_zero hm a.den_pos.ne',fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl|hx
      · refine ⟨(m:ℤ)*x.num,?_⟩
        push_cast
        rw [mul_assoc,Rat.den_mul_eq_num]
      · obtain ⟨z,hz⟩ := h x hx
        refine ⟨(a.den:ℤ)*z,?_⟩
        push_cast
        rw [hz]
        ring

theorem rational_minimal {r : ℕ} (hr : 2 ≤ r) (N : ℕ) (a b c d e : ℚ)
    (h : ∀ n, N ≤ n → a * classes r n + b * classes r (n+1) + c * classes r (n+2) +
      d * classes r (n+3) + e * classes r (n+4) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  obtain ⟨m,hm,u⟩ := clearDenominators [a,b,c,d,e]
  obtain ⟨a',ha⟩ := u a (by simp)
  obtain ⟨b',hb⟩ := u b (by simp)
  obtain ⟨c',hc⟩ := u c (by simp)
  obtain ⟨d',hd⟩ := u d (by simp)
  obtain ⟨e',he⟩ := u e (by simp)
  have H := minimal_order hr N a' b' c' d' e' (by
    intro n hn
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [ha,hb,hc,hd,he]
    linarith only [congrArg (fun x : ℚ => (m:ℚ)*x) (h n hn)])
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := H
  simp [eq_comm,hm] at ha hb hc hd he
  exact ⟨ha,hb,hc,hd,he⟩

theorem rational_relation {r : ℕ} (hr : 2 ≤ r) (a b c d e f : ℚ) :
    (∃ N, ∀ n, N ≤ n → a * classes r n + b * classes r (n+1) + c * classes r (n+2) +
      d * classes r (n+3) + e * classes r (n+4) + f * classes r (n+5) = 0) ↔
    a=f ∧ b=0 ∧ c= -f ∧ d= -f ∧ e=0 := by
  have eq (n : ℕ) (hn : 4*r+6 ≤ n) :
      (classes r (n+5):ℚ) + classes r n = classes r (n+3) + (classes r (n+2):ℚ) := by
    have u := last_error hr (n:=n) (by omega)
    rw [ite_eq_right (show n≠4*r+5 by omega),add_zero] at u
    exact_mod_cast u
  constructor
  · rintro ⟨N,h⟩
    obtain ⟨ha,hb,hc,hd,he⟩ := rational_minimal hr (N+4*r+6) (a-f) b (c+f) (d+f) e (by
      intro n hn
      linarith only [h n (by omega),congrArg (fun x => f*x) (eq n (by omega))])
    exact ⟨sub_eq_zero.mp ha,hb,eq_neg_of_add_eq_zero_left hc,eq_neg_of_add_eq_zero_left hd,he⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    refine ⟨4*r+6,fun n hn => ?_⟩
    linarith only [congrArg (fun x => a*x) (eq n hn)]

theorem constant_converse {r n : ℕ} (hr : 2 ≤ r) (hn : 4*r+6 ≤ n) (a : ℤ) :
    a*classes r n + a*classes r (n+1) + (-a)*classes r (n+3) + (-a)*classes r (n+4) =
    -(6*(slope r:ℤ))*a := by
  have h : (classes r n:ℤ)+classes r (n+1)-classes r (n+3)-classes r (n+4)=
      -(6*(slope r:ℤ)) := by
    have g := affine hr hn 1
    have i := affine hr hn 3
    have j := affine hr hn 4
    have hw : wave r (n+3) + wave r (n+4) = wave r n + wave r (n+1) := by
      have p : (n+3-(r+4))%2 = (n+1-(r+4))%2 := by omega
      have q : (n+3-(r+5))%3 = (n-(r+5))%3 := by omega
      have u : (n+4-(r+4))%2 = (n-(r+4))%2 := by omega
      have v : (n+4-(r+5))%3 = (n+1-(r+5))%3 := by omega
      unfold wave
      rw [p,q,u,v]
      omega
    omega
  linarith only [congrArg (fun x => x*a) h]

end B3
