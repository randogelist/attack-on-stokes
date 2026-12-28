import Mathlib

/-! BX108. Exponential decay excludes a cleared polynomial identity with
nonzero constant coefficient, even if it is only asserted on large integers.
The input function is the series after subtracting its constant term. -/
noncomputable section
namespace HilbertXII.Dirichlet
open Filter Polynomial Bornology
open scoped Topology

def DyadicDecay (w : ℕ → ℂ) : Prop :=
  ∃ B : ℝ, ∀ᶠ n in atTop, ‖w n‖ ≤ B * (1 / 2 : ℝ) ^ n

theorem DyadicDecay.monomial {w : ℕ → ℂ} (h : DyadicDecay w) (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℂ) ^ k * w n) atTop (𝓝 0) := by
  obtain ⟨B, hb⟩ := h
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one k
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).const_mul B
  rw [mul_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hb] with n hn
  rw [norm_mul, norm_pow, Complex.norm_natCast, mul_left_comm B]
  exact mul_le_mul_of_nonneg_left hn (by positivity)

theorem DyadicDecay.polynomial {w : ℕ → ℂ} (h : DyadicDecay w) (p : ℂ[X]) :
    Tendsto (fun n : ℕ => p.eval (n : ℂ) * w n) atTop (𝓝 0) := by
  have ht (i : ℕ) : Tendsto (fun n : ℕ => p.coeff i * (n : ℂ) ^ i * w n)
      atTop (𝓝 0) := by
    simpa only [mul_assoc, mul_zero] using (h.monomial i).const_mul (p.coeff i)
  simpa only [eval_eq_sum_range, Finset.sum_mul, Finset.sum_const_zero] using
    (tendsto_finsetSum (f := fun (i n : ℕ) => p.coeff i * (n : ℂ) ^ i * w n)
      (a := fun _ => (0 : ℂ)) (Finset.range (p.natDegree + 1)) (fun i _ => ht i))

/-- After clearing denominators and removing the common power of w,
a polynomial dependence would have this form. -/
theorem no_reduced_relation {I : Type*} [Fintype I] {w : ℕ → ℂ}
    (h : DyadicDecay w) (p : ℂ[X]) (hp : p ≠ 0) (a : I → ℂ[X]) (d : I → ℕ) :
    ¬ Filter.Eventually (fun n : ℕ => p.eval (n : ℂ) +
      (∑ i, (a i).eval (n : ℂ) * w n ^ (d i + 1)) = 0) atTop := by
  intro he
  have hw : Tendsto w atTop (𝓝 0) := by simpa using h.monomial 0
  have ht (i : I) : Tendsto (fun n : ℕ => (a i).eval (n : ℂ) * w n ^ (d i + 1))
      atTop (𝓝 0) := by
    simpa only [pow_succ', mul_assoc, zero_mul] using
      (h.polynomial (a i)).mul (hw.pow (d i))
  have hs : Tendsto (fun n : ℕ => ∑ i, (a i).eval (n : ℂ) * w n ^ (d i + 1))
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (f := fun (i : I) (n : ℕ) => (a i).eval (n : ℂ) * w n ^ (d i + 1))
        (a := fun _ => (0 : ℂ)) Finset.univ (fun i _ => ht i))
  have hz : Tendsto (fun n : ℕ => p.eval (n : ℂ)) atTop (𝓝 0) := by
    have hh := hs.neg
    rw [neg_zero] at hh
    exact hh.congr' (he.mono fun _ hn => (eq_neg_of_add_eq_zero_left hn).symm)
  have hc : Tendsto (fun n : ℕ => (n : ℂ)) atTop (cobounded ℂ) := by
    apply tendsto_norm_atTop_iff_cobounded.mp
    simpa only [Complex.norm_natCast] using (tendsto_natCast_atTop_atTop (R := ℝ))
  have hdeg : (1 : ℂ[X]).degree ≤ p.degree := by
    rw [degree_one, degree_eq_natDegree hp]
    exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
  have ho := (Polynomial.isBigO_cobounded_of_degree_le hdeg).comp_tendsto hc
  have hzero : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, eval_one] using ho.trans_tendsto hz
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hzero)

end HilbertXII.Dirichlet
end
