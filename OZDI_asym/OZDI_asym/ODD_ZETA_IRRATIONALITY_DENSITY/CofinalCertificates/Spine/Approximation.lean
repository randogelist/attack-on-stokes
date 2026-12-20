import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.Monomial
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.UnitInterval
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.MetricSpace.Cauchy

/-! Polynomial approximation of the reciprocal fractional part in real L². -/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

open Filter MeasureTheory Set
open scoped Topology

def PolyApprox (p : ℕ → (ℕ →₀ ℝ)) : Prop :=
  Tendsto (fun i => ∫ t in (0 : ℝ)..1, (polyVal (p i) t - fractInv t)^2) atTop (𝓝 0)

abbrev μ₀ : Measure ℝ :=
  Measure.restrict (volume : Measure ℝ) (Set.Ioc (0 : ℝ) 1)

theorem fractInv_memLp : MemLp fractInv 2 μ₀ :=
  (memLp_two_iff_integrable_sq fractInv_measurable.aestronglyMeasurable).mpr
    fractInv_interval.1

theorem polyVal_memLp (p : ℕ →₀ ℝ) : MemLp (polyVal p) 2 μ₀ :=
  (memLp_two_iff_integrable_sq (continuous_polyVal p).aestronglyMeasurable).mpr
    (((continuous_polyVal p).pow 2).intervalIntegrable (μ := volume) 0 1).1

theorem unit_sq_norm {f : ℝ → ℝ} (hf : MemLp f 2 μ₀) :
    (∫ x in (0 : ℝ)..1, f x ^ 2) = ‖hf.toLp f‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, Real.inner_apply, sq]

theorem unit_sq_dist {f g : ℝ → ℝ} (hf : MemLp f 2 μ₀) (hg : MemLp g 2 μ₀) :
    (∫ x in (0 : ℝ)..1, (f x - g x)^2) = dist (hf.toLp f) (hg.toLp g) ^ 2 := by
  rw [dist_eq_norm, ← MemLp.toLp_sub hf hg]
  exact unit_sq_norm (hf.sub hg)

theorem poly_tendsto (p : ℕ → (ℕ →₀ ℝ)) (h : PolyApprox p) :
    Tendsto (fun i => (polyVal_memLp (p i)).toLp (polyVal (p i))) atTop
      (𝓝 (fractInv_memLp.toLp fractInv)) := by
  unfold PolyApprox at h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.eventually (gt_mem_nhds (pow_pos hε 2))] with i hi
  change (∫ t in (0 : ℝ)..1, (polyVal (p i) t - fractInv t)^2) < ε^2 at hi
  rw [unit_sq_dist (polyVal_memLp (p i)) fractInv_memLp] at hi
  exact lt_of_not_ge fun hge => (not_le_of_gt hi) (pow_le_pow_left₀ hε.le hge 2)

theorem poly_cauchy (p : ℕ → (ℕ →₀ ℝ)) (h : PolyApprox p) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ j ≥ i,
      (∫ t in (0 : ℝ)..1, (polyVal (p j) t - polyVal (p i) t)^2) ≤ ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (poly_tendsto p h).cauchySeq
    (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  filter_upwards [eventually_ge_atTop N] with i hi
  intro j hj
  rw [unit_sq_dist (polyVal_memLp (p j)) (polyVal_memLp (p i))]
  exact (pow_le_pow_left₀ dist_nonneg (hN j (hi.trans hj) i hi).le 2).trans_eq
    (Real.sq_sqrt hε.le)

theorem poly_energy (p : ℕ → (ℕ →₀ ℝ)) (h : PolyApprox p) :
    Tendsto (fun j => ∫ t in (0 : ℝ)..1, (polyVal (p j) t)^2)
      atTop (𝓝 (∫ t in (0 : ℝ)..1, (fractInv t)^2)) := by
  rw [unit_sq_norm fractInv_memLp]
  apply ((poly_tendsto p h).norm.pow 2).congr'
  exact Eventually.of_forall fun j => (unit_sq_norm (polyVal_memLp (p j))).symm

private theorem unit_poly_near (ε : ℝ) (hε : 0 < ε) :
    ∃ p : ℕ →₀ ℝ, dist ((polyVal_memLp p).toLp (polyVal p))
      (fractInv_memLp.toLp fractInv) ≤ ε := by
  letI : Measure.WeaklyRegular μ₀ :=
    Measure.WeaklyRegular.restrict_of_measure_ne_top measure_Ioc_lt_top.ne
  have hf : MemLp fractInv (ENNReal.ofReal (2 : ℝ)) μ₀ := by
    simpa using fractInv_memLp
  have hδ := half_pos hε
  obtain ⟨g, hg, hmg⟩ := MemLp.exists_boundedContinuous_integral_rpow_sub_le
    (p := 2) (by norm_num) hf (pow_pos hδ 2)
  have hg' : MemLp g 2 μ₀ := by simpa using hmg
  have hfg : dist (fractInv_memLp.toLp fractInv) (hg'.toLp g) ≤ ε / 2 := by
    refine le_of_sq_le_sq ?_ hδ.le
    rw [← unit_sq_dist fractInv_memLp hg', intervalIntegral.integral_of_le zero_le_one]
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hg
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 1 g
    g.continuous.continuousOn (ε / 2) hδ
  let p : ℕ →₀ ℝ := q.toFinsupp.coeff
  have he (x : ℝ) : polyVal p x = q.eval x := by
    simp only [p, polyVal, Polynomial.eval_eq_sum, Polynomial.sum_def,
      Polynomial.support_toFinsupp, Polynomial.toFinsupp_apply]
  have hpg : dist ((polyVal_memLp p).toLp (polyVal p)) (hg'.toLp g) ≤ ε / 2 := by
    refine le_of_sq_le_sq ?_ hδ.le
    rw [← unit_sq_dist (polyVal_memLp p) hg']
    have hi : IntervalIntegrable (fun x => (polyVal p x - g x)^2) volume 0 1 :=
      (((continuous_polyVal p).sub g.continuous).pow 2).intervalIntegrable 0 1
    calc
      _ ≤ ∫ _ in (0 : ℝ)..1, (ε / 2)^2 := by
        apply intervalIntegral.integral_mono_on zero_le_one hi intervalIntegrable_const
        intro x hx
        rw [he x, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hq x hx).le 2
      _ = _ := by rw [intervalIntegral.integral_const, sub_zero, one_smul]
  refine ⟨p, (dist_triangle_right _ _ (hg'.toLp g)).trans ?_⟩
  exact (add_le_add hpg hfg).trans_eq (add_halves ε)

/-- Real polynomials exist with the required mean-square convergence. -/
theorem exists_polyApprox : ∃ p, PolyApprox p := by
  choose p hp using fun i => unit_poly_near (tolerance i) (tolerance_pos i)
  have ht : Tendsto (fun i => (polyVal_memLp (p i)).toLp (polyVal (p i))) atTop
      (𝓝 (fractInv_memLp.toLp fractInv)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [tolerance_tendsto.eventually (gt_mem_nhds hε)] with i hi
    exact (hp i).trans_lt hi
  have hs := (tendsto_iff_dist_tendsto_zero.mp ht).pow 2
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
  refine ⟨p, ?_⟩
  unfold PolyApprox
  apply hs.congr'
  exact Eventually.of_forall fun i => (unit_sq_dist (polyVal_memLp (p i)) fractInv_memLp).symm

end PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

end
