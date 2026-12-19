import PreLean.Spine.Admission.PAHVRAsymptotic
import PreLean.Spine.Admission.PAHVRGrowth
import PreLean.Spine.Admission.PAHVRLogRate
import Mathlib.Data.Nat.Choose.Sum

/-!
# Binomial transform of the even AHVR responses

The transform replaces each base `point n` by `1 + point n`.
The first surviving prime power therefore gives a positive growth rate
without a normalization depending on the support of the polynomial.
-/

noncomputable section

namespace Secondgen.Admission

open Filter
open scoped Topology

def ahvrBinomial (I : Finset Index) (p : Poly) (N : ℕ) : ℂ :=
  ∑ r ∈ Finset.range (N + 1), (N.choose r : ℂ) * ahvrResponseSeq I p r

theorem ahvrBinomial_hasSum (I : Finset Index) (p : Poly) (N : ℕ) :
    HasSum (fun n => mangoldtBeta I p n * ((1 + point n : ℝ) : ℂ) ^ N)
      (ahvrBinomial I p N) := by
  have he (n : ℕ) : mangoldtBeta I p n * ((1 + point n : ℝ) : ℂ) ^ N =
      ∑ r ∈ Finset.range (N + 1), (N.choose r : ℂ) *
        (mangoldtBeta I p n * (point n : ℂ) ^ r) := by
    rw [Complex.ofReal_add, Complex.ofReal_one, add_comm (1 : ℂ), add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [one_pow, mul_one, ← mul_assoc, mul_comm _ (N.choose r : ℂ)]
  simp_rw [he]
  unfold ahvrBinomial
  apply hasSum_sum
  intro r _
  rw [ahvrResponseSeq_eq]
  exact (ahvr_even_hasSum I p r).mul_left _

theorem ahvrBinomial_growth (I : Finset Index) (p : Poly)
    (hg : ∃ i ∈ I, gradient p i ≠ 0) :
    ∃ k : ℕ, IsPrimePow (k + 1) ∧ mangoldtBeta I p k ≠ 0 ∧
      Tendsto (fun N : ℕ => ahvrBinomial I p N / ((1 + point k : ℝ) : ℂ) ^ N)
        atTop (𝓝 (mangoldtBeta I p k)) := by
  obtain ⟨k, hp, hmin, hk, _⟩ := exists_ahvr_leading_prime_power I p hg
  have hb : Summable (fun n => ‖mangoldtBeta I p n‖) := by
    apply summable_norm_iff.mpr
    simpa only [pow_zero, mul_one] using (ahvr_even_hasSum I p 0).summable
  have hx (n : ℕ) : 0 < 1 + point n :=
    add_pos_of_pos_of_nonneg zero_lt_one (point_mem n).1
  have hanti : StrictAnti (fun n => 1 + point n) := by
    intro i j hij
    exact add_lt_add_of_le_of_lt le_rfl (point_strictAnti hij)
  refine ⟨k, hp, hk, ?_⟩
  refine (gp_leading_limit_of_strictAnti (fun n => 1 + point n) hx hanti
    (mangoldtBeta I p) hb k hmin).congr' ?_
  filter_upwards with N
  rw [(ahvrBinomial_hasSum I p N).tsum_eq]

theorem ahvrBinomial_positive_log_rate (I : Finset Index) (p : Poly)
    (hg : ∃ i ∈ I, gradient p i ≠ 0) :
    ∃ k : ℕ, IsPrimePow (k + 1) ∧ 0 < Real.log (1 + point k) ∧
      Tendsto (fun N : ℕ => Real.log (1 + ‖ahvrBinomial I p N‖) / (N : ℝ))
        atTop (𝓝 (Real.log (1 + point k))) := by
  obtain ⟨k, hp, hk, ht⟩ := ahvrBinomial_growth I p hg
  have ha : 1 < 1 + point k := lt_add_of_pos_right _ (by unfold point; positivity)
  refine ⟨k, hp, Real.log_pos ha, log_rate_of_scaled_limit
    (u := fun N => ‖ahvrBinomial I p N‖) ha (norm_pos_iff.mpr hk) ?_⟩
  simpa only [norm_div, norm_pow, Complex.norm_of_nonneg (zero_lt_one.trans ha).le] using ht.norm

theorem ahvrBinomial_subexponential_iff (I : Finset Index) (p : Poly) :
    HasSubexponentialGrowth (fun n => ‖ahvrBinomial I p n‖) ↔
      ∀ i ∈ I, gradient p i = 0 := by
  constructor
  · intro h i hi
    by_contra hne
    obtain ⟨k, _, hpos, ht⟩ := ahvrBinomial_positive_log_rate I p ⟨i, hi, hne⟩
    have hz := (subexponentialGrowth_iff_log (fun n => norm_nonneg (ahvrBinomial I p n))).mp h
    exact hpos.ne' (tendsto_nhds_unique ht hz)
  · intro hg ε _
    refine Eventually.of_forall fun N => ?_
    have hz (r : ℕ) : ahvrResponseSeq I p r = 0 := by
      rw [ahvrResponseSeq_eq, PFunctional]
      exact Finset.sum_eq_zero fun i hi => by rw [hg i hi, zero_mul]
    simpa only [ahvrBinomial, hz, mul_zero, Finset.sum_const_zero, norm_zero] using
      (Real.exp_pos (ε * (N : ℝ))).le

end Secondgen.Admission
