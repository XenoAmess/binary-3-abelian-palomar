module
public import Binary3.Divisor
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

namespace B3
namespace Small

theorem tau_le {r : ℕ} (hr : r ≠ 0) :
    tau r ≤ ∏ p ∈ r.primeFactors, (r.factorization p + 1) := by
  have le (d : ↥r.divisors) : d.val.factorization ≤ r.factorization :=
    (Nat.factorization_le_iff_dvd (Nat.pos_of_mem_divisors d.property).ne' hr).mpr
      (Nat.mem_divisors.mp d.property).1
  let f : ↥r.divisors → ((p : ↥r.primeFactors) → Fin (r.factorization p.val + 1)) :=
    fun d p => ⟨d.val.factorization p.val,Nat.lt_succ_of_le (le d p.val)⟩
  have hin : Function.Injective f := by
    intro d e h
    apply Subtype.ext
    apply Nat.factorization_inj (Nat.pos_of_mem_divisors d.property).ne'
      (Nat.pos_of_mem_divisors e.property).ne'
    ext p
    by_cases a : p ∈ r.primeFactors
    · exact congrArg Fin.val (congrFun h ⟨p,a⟩)
    · have z : r.factorization p = 0 := Finsupp.notMem_support_iff.mp a
      have hd := le d p
      have he := le e p
      omega
  have h := Nat.card_le_card_of_injective f hin
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,Nat.card_eq_fintype_card,Fintype.card_pi] at h
  simp only [Fintype.card_fin] at h
  rw [← Finset.prod_coe_sort]
  exact h

theorem polynomial (k : ℕ) : ∃ c : ℕ, 0<c ∧ ∀ a : ℕ, (a+1)^k ≤ c * 2^a := by
  induction k with
  | zero =>
    exact ⟨1, by decide, fun a => by simpa using (Nat.one_le_pow a 2 (by decide))⟩
  | succ k ih =>
    obtain ⟨c,hc,h⟩ := ih
    refine ⟨2^(k+1)*c,Nat.mul_pos (by positivity) hc,fun a => ?_⟩
    calc
      _ ≤ (2*(a/2+1))^(k+1) := Nat.pow_le_pow_left (by omega) _
      _ = 2^(k+1)*((a/2+1)^k*(a/2+1)) := by rw [mul_pow, pow_succ (a/2+1)]
      _ ≤ 2^(k+1)*(c*2^(a/2)*2^(a/2)) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul (h _) (Nat.lt_two_pow_self (n:=a/2)))
      _ = 2^(k+1)*c*2^(a/2+a/2) := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem divisor_power (k : ℕ) : ∃ c : ℕ, ∀ r : ℕ, 2≤r → tau r ^ k ≤ c*r := by
  obtain ⟨c,hc,h⟩ := polynomial k
  refine ⟨c^(2^k),fun r hr => ?_⟩
  have nz : r ≠ 0 := by omega
  have loc (p : ℕ) (hp : p ∈ r.primeFactors) :
      (r.factorization p+1)^k ≤ (if p < 2^k then c else 1) * p^r.factorization p := by
    split
    · have pp := (Nat.mem_primeFactors.mp hp).1.two_le
      exact (h _).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left pp _))
    · next h' =>
        rw [one_mul]
        exact (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=r.factorization p)) k).trans
          (by rw [← pow_mul, Nat.mul_comm, pow_mul]; exact Nat.pow_le_pow_left (le_of_not_gt h') _)
  have count : (r.primeFactors.filter (fun p => p < 2^k)).card ≤ 2^k := by
    apply le_trans _ (Finset.card_range (2^k)).le
    exact Finset.card_le_card (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
  have hp := Nat.pow_le_pow_left (tau_le nz) k
  rw [← Finset.prod_pow] at hp
  apply hp.trans
  apply (Finset.prod_le_prod loc).trans
  rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization nz,
    ← Finset.prod_filter (fun p => p<2^k) (fun _ => c), Finset.prod_const]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hc count)

theorem crude {r : ℕ} (hr : 2 ≤ r) : budget r ≤ 448 * tau r * (width r)^2 := by
  have a : 1 ≤ tau r := by
    exact Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩⟩
  have b : 1 ≤ width r := Nat.succ_pos _
  have c : width r ≤ width r ^ 2 := by nlinarith
  have d := Nat.mul_le_mul_left (tau r) c
  have e := Nat.le_mul_of_pos_right (tau r) (by omega : 0 < width r)
  unfold budget
  nlinarith only [a,d,e]

theorem subpower (k : ℕ) : ∃ c : ℕ, ∀ r : ℕ, 2≤r → budget r ^ k ≤ c*r := by
  obtain ⟨a,ha⟩ := divisor_power (2*k)
  obtain ⟨b,_,hb⟩ := polynomial (2*(2*k))
  let c := 448^(2*k)*a*b
  refine ⟨c+1,fun r hr => ?_⟩
  have hw : width r ^ (2*(2*k)) ≤ b*r :=
    (hb (Nat.log 2 r)).trans (Nat.mul_le_mul_left b (Nat.pow_log_le_self _ (by omega)))
  have h : (budget r^k)^2 ≤ c*r^2 := by
    rw [← pow_mul, Nat.mul_comm k 2]
    apply (Nat.pow_le_pow_left (crude hr) _).trans
    rw [mul_pow, mul_pow, ← pow_mul]
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ (ha r hr)) hw).trans
    unfold c
    exact le_of_eq (by ring)
  by_contra! g
  have hs := Nat.mul_self_lt_mul_self g
  rw [← pow_two, ← pow_two, mul_pow] at hs
  have t : c ≤ (c+1)^2 := by nlinarith
  exact (not_lt_of_ge (h.trans (Nat.mul_le_mul_right _ t))) hs

end Small

theorem uniform_subpower (k : ℕ) : ∃ c : ℕ, ∀ r n : ℕ, 2≤r → remainder r n ^ k ≤ c*r := by
  obtain ⟨c,h⟩ := Small.subpower k
  exact ⟨c,fun r n hr => (Nat.pow_le_pow_left (upper_uniform hr n) k).trans (h r hr)⟩

theorem diagonal : ∃ N : ℕ, ∀ r : ℕ, N ≤ r → (r < classes r r ↔ exceptional r) := by
  obtain ⟨c,h⟩ := uniform_subpower 2
  refine ⟨c+100,fun r hr => ?_⟩
  have hr' : 2≤r := by omega
  rw [(uniform_count hr' r).1, ramps, Nat.sub_eq_zero_of_le (show r≤2*r+3 by omega),
    Nat.sub_eq_zero_of_le (show r≤2*r+2 by omega)]
  constructor
  · intro he
    by_contra hx
    rw [no_bonus hx] at he
    have hm : r < remainder r r := by omega
    nlinarith [h r r hr',Nat.mul_lt_mul_of_pos_right hm (by omega : 0<r)]
  · intro he
    obtain ⟨⟨⟨j,d⟩,hjd⟩⟩ := (Double.root_exists r).mpr he
    change j*(j+d.toNat)=r at hjd
    rw [root_bonus hr' hjd]
    have hd : d.toNat ≤ 1 := by cases d <;> decide
    have hj : 4*j+8 < r := by
      by_cases a : j < 8
      · omega
      · nlinarith
    omega

end B3
