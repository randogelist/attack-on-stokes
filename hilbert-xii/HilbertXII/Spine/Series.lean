import Mathlib

/-! P04. Compute ordinary prime coefficients of powers of finite products. -/

noncomputable section
namespace HilbertXII.RayIdentification

open Filter
open scoped Topology

/-- An absolutely convergent Dirichlet representation on the real half-line x > 1. -/
structure Expansion (f : ℂ → ℂ) (a : ArithmeticFunction ℂ) : Prop where
  unit_coeff : a 1 = 1
  series : ∀ x : ℝ, 1 < x → LSeriesHasSum (⇑a) (x : ℂ) (f x)

namespace Expansion

variable {f g : ℂ → ℂ} {a b : ArithmeticFunction ℂ}

theorem one : Expansion (fun _ => 1) 1 := by
  refine ⟨ArithmeticFunction.one_one, ?_⟩
  intro x hx
  change LSeriesHasSum (fun n : ℕ => (1 : ArithmeticFunction ℂ) n) (x : ℂ) 1
  rw [ArithmeticFunction.one_eq_delta, LSeriesHasSum_iff]
  refine ⟨LSeriesSummable_of_bounded_of_one_lt_real (m := 1) ?_ hx, ?_⟩
  · intro n hn
    by_cases h : n = 1 <;> simp [LSeries.delta, h]
  · simp only [LSeries_delta, Pi.one_apply]

theorem mul (hf : Expansion f a) (hg : Expansion g b) :
    Expansion (fun z => f z * g z) (a * b) := by
  refine ⟨?_, fun x hx =>
    ArithmeticFunction.LSeriesHasSum_mul (hf.series x hx) (hg.series x hx)⟩
  rw [ArithmeticFunction.mul_apply_one, hf.unit_coeff, hg.unit_coeff, mul_one]

theorem pow (hf : Expansion f a) (e : ℕ) :
    Expansion (fun z => f z ^ e) (a ^ e) := by
  induction e with
  | zero => simpa only [pow_zero] using (one : Expansion (fun _ => 1) 1)
  | succ e ih => simpa only [pow_succ] using ih.mul hf

theorem prod {ι : Type*} (L : ι → ℂ → ℂ) (c : ι → ArithmeticFunction ℂ)
    (h : ∀ i, Expansion (L i) (c i)) (S : Finset ι) :
    Expansion (fun z => ∏ i ∈ S, L i z) (∏ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (one : Expansion (fun _ => 1) 1)
  | @insert i S hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

theorem finite_abscissa (hf : Expansion f a) :
    LSeries.abscissaOfAbsConv (⇑a) < ⊤ :=
  (hf.series 2 (by norm_num)).LSeriesSummable.abscissaOfAbsConv_le.trans_lt
    (EReal.coe_lt_top _)

theorem coeff_eq (hf : Expansion f a) (hg : Expansion g b) (heq : f = g)
    {n : ℕ} (hn : n ≠ 0) : a n = b n := by
  refine LSeries.eq_of_LSeries_eventually_eq hf.finite_abscissa hg.finite_abscissa ?_ hn
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact (hf.series x hx).LSeries_eq.trans
    ((congrFun heq (x : ℂ)).trans (hg.series x hx).LSeries_eq.symm)

theorem ne_zero (hf : Expansion f a) : f ≠ 0 := by
  have ht : Tendsto (fun x : ℝ => LSeries (⇑a) (x : ℂ)) atTop (𝓝 (a 1)) :=
    LSeries.tendsto_atTop hf.finite_abscissa
  intro h
  have he : (fun x : ℝ => LSeries (⇑a) (x : ℂ)) =ᶠ[atTop] (fun _ => (0 : ℂ)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (hf.series x hx).LSeries_eq.trans (congrFun h (x : ℂ))
  have hz : a 1 = 0 := tendsto_nhds_unique (ht.congr' he) tendsto_const_nhds
  exact one_ne_zero (hf.unit_coeff.symm.trans hz)

end Expansion

private theorem prime_pairs {p : ℕ} (hp : p.Prime) :
    p.divisorsAntidiagonal = {(1, p), (p, 1)} := by
  ext ⟨m, n⟩
  rw [Nat.mem_divisorsAntidiagonal, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hmn, _⟩
    change m * n = p at hmn
    rcases hp.eq_one_or_self_of_dvd m ⟨n, hmn.symm⟩ with hm | hm
    · subst m
      rw [one_mul] at hmn
      exact Or.inl (Prod.ext rfl hmn)
    · subst m
      have hn : n = 1 := mul_left_cancel₀ hp.ne_zero (hmn.trans (mul_one p).symm)
      exact Or.inr (Prod.ext rfl hn)
  · rintro (he | he) <;> rw [he] <;> simp [hp.ne_zero]

private theorem mul_at_prime {p : ℕ} (hp : p.Prime)
    {a b : ArithmeticFunction ℂ} (ha : a 1 = 1) (hb : b 1 = 1) :
    (a * b) p = a p + b p := by
  rw [ArithmeticFunction.mul_apply, prime_pairs hp]
  have hne : (1, p) ≠ (p, 1) := fun h => hp.ne_one (congrArg Prod.snd h)
  have hnot : (1, p) ∉ ({(p, 1)} : Finset (ℕ × ℕ)) := by
    simpa only [Finset.mem_singleton] using hne
  rw [Finset.sum_insert hnot, Finset.sum_singleton]
  change a 1 * b p + a p * b 1 = _
  rw [ha, hb, one_mul, mul_one, add_comm]

theorem product_prime {ι : Type*} (c : ι → ArithmeticFunction ℂ)
    (hc : ∀ i, c i 1 = 1) (S : Finset ι) {p : ℕ} (hp : p.Prime) :
    (∏ i ∈ S, c i) 1 = 1 ∧ (∏ i ∈ S, c i) p = ∑ i ∈ S, c i p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp [ArithmeticFunction.one_apply, hp.ne_one]
  | @insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact ⟨by rw [ArithmeticFunction.mul_apply_one, hc, ih.1, one_mul],
        by rw [mul_at_prime hp (hc i) ih.1, ih.2]⟩

theorem power_prime {a : ArithmeticFunction ℂ} (ha : a 1 = 1)
    (e : ℕ) {p : ℕ} (hp : p.Prime) :
    (a ^ e) 1 = 1 ∧ (a ^ e) p = (e : ℂ) * a p := by
  induction e with
  | zero => simp [ArithmeticFunction.one_apply, hp.ne_one]
  | succ e ih =>
      rw [pow_succ]
      refine ⟨by rw [ArithmeticFunction.mul_apply_one, ih.1, ha, mul_one], ?_⟩
      rw [mul_at_prime hp ih.1 ha, ih.2, Nat.cast_succ, add_mul, one_mul]

theorem powered_product_prime {ι : Type*} (c : ι → ArithmeticFunction ℂ)
    (hc : ∀ i, c i 1 = 1) (S : Finset ι) (e : ℕ) {p : ℕ} (hp : p.Prime) :
    ((∏ i ∈ S, c i) ^ e) p = (e : ℂ) * ∑ i ∈ S, c i p := by
  have h := product_prime c hc S hp
  rw [(power_prime h.1 e hp).2, h.2]

end HilbertXII.RayIdentification
end
