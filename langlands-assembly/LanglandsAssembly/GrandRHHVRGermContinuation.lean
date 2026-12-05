import LanglandsAssembly.GrandRHAxiomTransport
import LanglandsAssembly.NativeEndpoints
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace LanglandsAssembly.GrandRHHVRGermContinuation

open GrandRHArithmeticSkeleton GrandRHAxiomTransport

/-!
# Direct zero exclusion from the actual squared-coordinate HVR germ

Independent of the prime-Laguerre, weighted-L2 and Taylor-coefficient
receivers. The compact-interval resolvent argument is adapted from the
retained historical HVR source

  Hilber-Vector-Resolvent-Theory@29249c8ff158e97b20475320323206a29626e3b5
  RH_HilbertLimit/TwoRoutes/ResolventAnalytic.lean

and the finite analytic-order argument from the already work-checked
AHVRPNTSharpCutoffClosure. The measure now lives on Real with full mass on
[0,1], as in NativeEndpoints.HVRPositiveResolvent.

No RH, Grand RH, or universal automorphic HVR endpoint is asserted.
The actual origin germ and square factorization remain exact hypotheses.
The holomorphic continuation, ODE identity, and zero exclusion are proof
targets, not additional analytic providers.
-/

def stieltjesDenominator (k : ℝ) (y : ℂ) (q : ℝ) : ℂ :=
  1 + (k : ℂ) * (q : ℂ) * y

def stieltjesDomain (k : ℝ) : Set ℂ :=
  {y | ∀ q ∈ Icc (0 : ℝ) 1, stieltjesDenominator k y q ≠ 0}

def stieltjesKernel (k : ℝ) (y : ℂ) (q : ℝ) : ℂ :=
  (stieltjesDenominator k y q)⁻¹

def stieltjesKernelDerivative (k : ℝ) (y : ℂ) (q : ℝ) : ℂ :=
  -((k : ℂ) * (q : ℂ)) / stieltjesDenominator k y q ^ 2

def stieltjes (H : HVRPositiveResolvent) (y : ℂ) : ℂ :=
  (H.actualKappa : ℂ) *
    ∫ q : ℝ, stieltjesKernel H.actualKappa y q ∂H.sigma

theorem stieltjesDenominator_re (k : ℝ) (y : ℂ) (q : ℝ) :
    (stieltjesDenominator k y q).re = 1 + k * q * y.re := by
  simp [stieltjesDenominator, Complex.add_re, Complex.mul_re, Complex.mul_im]

theorem stieltjesDenominator_im (k : ℝ) (y : ℂ) (q : ℝ) :
    (stieltjesDenominator k y q).im = k * q * y.im := by
  simp [stieltjesDenominator, Complex.add_im, Complex.mul_re, Complex.mul_im]

/-- The common denominator domain is exactly the slit plane, including
the origin. The full interval [0,1] is used even if the measure has smaller
support. -/
theorem STIELTJES_DOMAIN_IFF (k : ℝ) (hk : 0 < k) (y : ℂ) :
    y ∈ stieltjesDomain k ↔ -(k⁻¹) < y.re ∨ y.im ≠ 0 := by
  constructor
  · intro hy
    by_cases him : y.im = 0
    · left
      by_contra hbad
      have hre : y.re ≤ -(k⁻¹) := le_of_not_gt hbad
      have hmul := mul_le_mul_of_nonneg_left hre hk.le
      rw [mul_neg, mul_inv_cancel₀ hk.ne'] at hmul
      have hd : 1 ≤ -(k * y.re) := by linarith
      have hdpos : 0 < -(k * y.re) := by linarith
      let q : ℝ := 1 / (-(k * y.re))
      have hq : q ∈ Icc (0 : ℝ) 1 := by
        exact ⟨div_nonneg zero_le_one hdpos.le,
          (div_le_iff₀ hdpos).2 (by simpa only [one_mul] using hd)⟩
      have hqmul : (-(k * y.re)) * q = 1 := by
        dsimp [q]
        field_simp [hdpos.ne'] <;> ring
      have hzero : stieltjesDenominator k y q = 0 := by
        apply Complex.ext
        · rw [stieltjesDenominator_re, Complex.zero_re]
          nlinarith only [hqmul]
        · rw [stieltjesDenominator_im, Complex.zero_im, him, mul_zero]
      exact hy q hq hzero
    · exact Or.inr him
  · intro hy q hq hzero
    have hr := congrArg Complex.re hzero
    have hi := congrArg Complex.im hzero
    rw [stieltjesDenominator_re, Complex.zero_re] at hr
    rw [stieltjesDenominator_im, Complex.zero_im] at hi
    rcases hy with hre | him
    · have hky := mul_lt_mul_of_pos_left hre hk
      rw [mul_neg, mul_inv_cancel₀ hk.ne'] at hky
      by_cases hy0 : 0 ≤ y.re
      · nlinarith only [hr, mul_nonneg (mul_nonneg hk.le hq.1) hy0]
      · have hkyr : k * y.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk.le
          (le_of_not_ge hy0)
        have hprod := mul_le_mul_of_nonpos_left hq.2 hkyr
        rw [mul_one] at hprod
        nlinarith only [hr, hky, hprod]
    · have hq0 : q ≠ 0 := by
        intro hqzero
        simp [hqzero] at hr
      exact him ((mul_eq_zero.mp hi).resolve_left (mul_ne_zero hk.ne' hq0))

theorem stieltjesDomain_zero (k : ℝ) : (0 : ℂ) ∈ stieltjesDomain k := by
  intro q hq
  simp [stieltjesDenominator]

theorem stieltjesDomain_starConvex (k : ℝ) :
    StarConvex ℝ (0 : ℂ) (stieltjesDomain k) := by
  intro y hy a b ha hb hab q hq
  have hb1 : b ≤ 1 := by linarith
  have hqb : q * b ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hq.1 hb, by
      calc
        q * b ≤ q * 1 := mul_le_mul_of_nonneg_left hb1 hq.1
        _ = q := mul_one _
        _ ≤ 1 := hq.2⟩
  have he : stieltjesDenominator k (a • (0 : ℂ) + b • y) q =
      stieltjesDenominator k y (q * b) := by
    simp only [stieltjesDenominator, smul_zero, zero_add, Complex.real_smul,
      Complex.ofReal_mul]
    ring
  rw [he]
  exact hy (q * b) hqb

theorem stieltjesDomain_preconnected (k : ℝ) :
    IsPreconnected (stieltjesDomain k) :=
  ((stieltjesDomain_starConvex k).isPathConnected
    (stieltjesDomain_zero k)).isConnected.isPreconnected

theorem stieltjesDomain_open (k : ℝ) (hk : 0 < k) :
    IsOpen (stieltjesDomain k) := by
  have he : stieltjesDomain k =
      {y : ℂ | -(k⁻¹) < y.re} ∪ {y : ℂ | y.im ≠ 0} := by
    ext y
    exact STIELTJES_DOMAIN_IFF k hk y
  rw [he]
  exact (isOpen_lt continuous_const Complex.continuous_re).union
    ((isClosed_singleton : IsClosed ({0} : Set ℝ)).isOpen_compl.preimage
      Complex.continuous_im)

/-- A positive denominator bound uniform on the compact q-interval and
on a sufficiently small complex neighborhood. Adapted from the historical
compact-interval resolvent, now with q a real variable. -/
theorem exists_stieltjes_local_lower_bound {k : ℝ} (hk : 0 < k)
    {y₀ : ℂ} (hy₀ : y₀ ∈ stieltjesDomain k) :
    ∃ c > 0, ∃ ε > 0, ∀ y ∈ Metric.ball y₀ ε, ∀ q ∈ Icc (0 : ℝ) 1,
      c ≤ ‖stieltjesDenominator k y q‖ := by
  have hcont : Continuous (fun q : ℝ => ‖stieltjesDenominator k y₀ q‖) := by
    unfold stieltjesDenominator
    fun_prop
  obtain ⟨a, ha, hbound⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_forall_le'
      hcont.continuousOn (fun q hq => norm_pos_iff.mpr (hy₀ q hq))
  refine ⟨a / 2, by positivity, a / (2 * k), by positivity, ?_⟩
  intro y hy q hq
  have hdist : ‖y - y₀‖ < a / (2 * k) := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hy
  have hvar : k * ‖y - y₀‖ < a / 2 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * k)).mp hdist
    nlinarith
  have hsub : ‖stieltjesDenominator k y₀ q - stieltjesDenominator k y q‖ ≤
      k * ‖y - y₀‖ := by
    have he : stieltjesDenominator k y₀ q - stieltjesDenominator k y q =
        (k : ℂ) * (q : ℂ) * (y₀ - y) := by
      unfold stieltjesDenominator
      ring
    rw [he]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk,
      abs_of_nonneg hq.1, norm_sub_rev]
    calc
      _ ≤ (k * 1) * ‖y - y₀‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hq.2 hk.le) (norm_nonneg _)
      _ = _ := by ring
  have htri := norm_le_norm_sub_add (stieltjesDenominator k y₀ q)
    (stieltjesDenominator k y q)
  have hb := hbound q hq
  linarith

private theorem stieltjesKernel_measurable (k : ℝ) (y : ℂ) :
    Measurable (stieltjesKernel k y) := by
  unfold stieltjesKernel stieltjesDenominator
  fun_prop

private theorem stieltjesKernelDerivative_measurable (k : ℝ) (y : ℂ) :
    Measurable (stieltjesKernelDerivative k y) := by
  unfold stieltjesKernelDerivative stieltjesDenominator
  fun_prop

private theorem stieltjesKernel_norm_le {k c q : ℝ} {y : ℂ} (hc : 0 < c)
    (hd : c ≤ ‖stieltjesDenominator k y q‖) :
    ‖stieltjesKernel k y q‖ ≤ 1 / c := by
  rw [stieltjesKernel, norm_inv, ← one_div]
  exact div_le_div_of_nonneg_left zero_le_one hc hd

private theorem stieltjesDerivative_norm_le {k c q : ℝ} {y : ℂ}
    (hk : 0 < k) (hc : 0 < c) (hq : q ∈ Icc (0 : ℝ) 1)
    (hd : c ≤ ‖stieltjesDenominator k y q‖) :
    ‖stieltjesKernelDerivative k y q‖ ≤ k / c ^ 2 := by
  unfold stieltjesKernelDerivative
  simp only [norm_div, norm_neg, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hk, abs_of_nonneg hq.1]
  calc
    _ ≤ k / ‖stieltjesDenominator k y q‖ ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hq.2 hk.le
    _ ≤ _ := div_le_div_of_nonneg_left hk.le (pow_pos hc 2)
      (pow_le_pow_left₀ hc.le hd 2)

private theorem hasDerivAt_stieltjesKernel (k : ℝ) (y : ℂ) (q : ℝ)
    (hy : stieltjesDenominator k y q ≠ 0) :
    HasDerivAt (fun z => stieltjesKernel k z q)
      (stieltjesKernelDerivative k y q) y := by
  have hd : HasDerivAt (fun z : ℂ => stieltjesDenominator k z q)
      ((k : ℂ) * (q : ℂ)) y := by
    unfold stieltjesDenominator
    simpa only [mul_one] using
      (((hasDerivAt_id y).const_mul ((k : ℂ) * (q : ℂ))).const_add 1)
  exact hd.inv hy

private theorem support_ae (H : HVRPositiveResolvent) :
    ∀ᵐ q ∂H.sigma, q ∈ Icc (0 : ℝ) 1 := by
  letI : IsProbabilityMeasure H.sigma := H.probability
  exact (mem_ae_iff_prob_eq_one (μ := H.sigma) measurableSet_Icc).2
    H.support_on_unit_interval

/-- Differentiate the literal measure resolvent on the common denominator
domain. Compact support gives the integrable constant majorant. -/
theorem hasDerivAt_stieltjesIntegral (H : HVRPositiveResolvent) {y : ℂ}
    (hy : y ∈ stieltjesDomain H.actualKappa) :
    HasDerivAt (fun z => ∫ q : ℝ, stieltjesKernel H.actualKappa z q ∂H.sigma)
      (∫ q : ℝ, stieltjesKernelDerivative H.actualKappa y q ∂H.sigma) y := by
  letI : IsProbabilityMeasure H.sigma := H.probability
  let k := H.actualKappa
  have hk : 0 < k := H.actualKappa_pos
  obtain ⟨c, hc, ε, hε, hbound⟩ := exists_stieltjes_local_lower_bound hk hy
  have hae := support_ae H
  have hcenter : y ∈ Metric.ball y ε := Metric.mem_ball_self hε
  have hint : Integrable (stieltjesKernel k y) H.sigma :=
    (integrable_const (1 / c)).mono'
      (stieltjesKernel_measurable k y).aestronglyMeasurable
      (hae.mono (fun q hq =>
        stieltjesKernel_norm_le hc (hbound y hcenter q hq)))
  have hmeas : ∀ᶠ z in 𝓝 y,
      AEStronglyMeasurable (stieltjesKernel k z) H.sigma :=
    Filter.Eventually.of_forall (fun z =>
      (stieltjesKernel_measurable k z).aestronglyMeasurable)
  have hmeas' : AEStronglyMeasurable (stieltjesKernelDerivative k y) H.sigma :=
    (stieltjesKernelDerivative_measurable k y).aestronglyMeasurable
  have hb : ∀ᵐ q ∂H.sigma, ∀ z ∈ Metric.ball y ε,
      ‖stieltjesKernelDerivative k z q‖ ≤ k / c ^ 2 :=
    hae.mono (fun q hq z hz =>
      stieltjesDerivative_norm_le hk hc hq (hbound z hz q hq))
  have hd : ∀ᵐ q ∂H.sigma, ∀ z ∈ Metric.ball y ε,
      HasDerivAt (fun w => stieltjesKernel k w q)
        (stieltjesKernelDerivative k z q) z :=
    hae.mono (fun q hq z hz =>
      hasDerivAt_stieltjesKernel k z q
        (norm_pos_iff.mp (hc.trans_le (hbound z hz q hq))))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := H.sigma) (F := stieltjesKernel k)
    (F' := stieltjesKernelDerivative k) (bound := fun _ => k / c ^ 2)
    (Metric.ball_mem_nhds y hε) hmeas hint hmeas' hb
    (integrable_const _) hd).2

theorem STIELTJES_ANALYTIC_ON_DOMAIN (H : HVRPositiveResolvent) :
    AnalyticOnNhd ℂ (stieltjes H) (stieltjesDomain H.actualKappa) := by
  intro y hy
  unfold stieltjes
  apply analyticAt_const.mul
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [(stieltjesDomain_open H.actualKappa H.actualKappa_pos).mem_nhds hy]
    with z hz
  exact (hasDerivAt_stieltjesIntegral H hz).differentiableAt

/-- Exact matching of the existing endpoint to the literal integral. The
registry germ is reused, not replaced by an axiom about a new function. -/
theorem ACTUAL_STIELTJES_GERM_OF_HVR_ALIGNMENT
    (H : HVRPositiveResolvent) (Θ : ℂ → ℂ)
    (hTheta : (fun y => deriv Θ y / Θ y) =ᶠ[𝓝 (0 : ℂ)] H.actualLogDerivative)
    (hR : H.resolvent =ᶠ[𝓝 (0 : ℂ)] stieltjes H) :
    (fun y => deriv Θ y / Θ y) =ᶠ[𝓝 (0 : ℂ)] stieltjes H :=
  hTheta.trans (H.germ.trans hR)

/-- Identity continuation acts on the entire ODE defect, so no
nonvanishing away from the origin is presumed. -/
theorem HVR_GERM_CONTINUES_ODE
    (H : HVRPositiveResolvent) (Θ : ℂ → ℂ)
    (hΘ : Differentiable ℂ Θ) (h0 : Θ 0 ≠ 0)
    (hgerm : (fun y => deriv Θ y / Θ y) =ᶠ[𝓝 (0 : ℂ)] stieltjes H) :
    EqOn (deriv Θ) (stieltjes H * Θ) (stieltjesDomain H.actualKappa) := by
  have ha : AnalyticOnNhd ℂ Θ (stieltjesDomain H.actualKappa) :=
    fun y _ => hΘ.analyticAt y
  have hd : AnalyticOnNhd ℂ (deriv Θ) (stieltjesDomain H.actualKappa) :=
    fun y _ => (hΘ.analyticAt y).deriv
  have hopen : IsOpen {y : ℂ | Θ y ≠ 0} :=
    (isClosed_singleton : IsClosed ({0} : Set ℂ)).isOpen_compl.preimage
      hΘ.continuous
  have hne : ∀ᶠ y in 𝓝 (0 : ℂ), Θ y ≠ 0 := hopen.mem_nhds h0
  have hlocal : deriv Θ =ᶠ[𝓝 (0 : ℂ)] stieltjes H * Θ := by
    filter_upwards [hgerm, hne] with y hy hny
    change deriv Θ y = stieltjes H y * Θ y
    exact (div_eq_iff hny).mp hy
  exact hd.eqOn_of_preconnected_of_eventuallyEq
    ((STIELTJES_ANALYTIC_ON_DOMAIN H).mul ha)
    (stieltjesDomain_preconnected H.actualKappa)
    (stieltjesDomain_zero _) hlocal

private theorem entireOrder_finite (Θ : ℂ → ℂ) (hΘ : Differentiable ℂ Θ)
    (h0 : Θ 0 ≠ 0) (y : ℂ) : analyticOrderAt Θ y ≠ ⊤ := by
  intro htop
  have ha : AnalyticOnNhd ℂ Θ univ := fun z _ => hΘ.analyticAt z
  have hz := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ y) (analyticOrderAt_eq_top.mp htop)
  exact h0 (hz (Set.mem_univ (0 : ℂ)))

/-- The analytic order of Theta' is one less than that of Theta at a
finite-order zero. The continued analytic ODE therefore excludes zeros
on the entire slit domain. -/
theorem HVR_GERM_EXCLUDES_DOMAIN_ZEROS
    (H : HVRPositiveResolvent) (Θ : ℂ → ℂ)
    (hΘ : Differentiable ℂ Θ) (h0 : Θ 0 ≠ 0)
    (hgerm : (fun y => deriv Θ y / Θ y) =ᶠ[𝓝 (0 : ℂ)] stieltjes H) :
    ∀ y ∈ stieltjesDomain H.actualKappa, Θ y ≠ 0 := by
  have heq := HVR_GERM_CONTINUES_ODE H Θ hΘ h0 hgerm
  intro y hy hzero
  have hev : stieltjes H * Θ =ᶠ[𝓝 y] deriv Θ :=
    Filter.eventually_of_mem
      ((stieltjesDomain_open H.actualKappa H.actualKappa_pos).mem_nhds hy)
      (fun z hz => (heq hz).symm)
  have hOrd := analyticOrderAt_congr hev
  have ha := hΘ.analyticAt y
  have hdrop : analyticOrderAt (deriv Θ) y + 1 = analyticOrderAt Θ y := by
    simpa only [hzero, sub_zero] using ha.analyticOrderAt_deriv_add_one
  rw [← hOrd, analyticOrderAt_mul (STIELTJES_ANALYTIC_ON_DOMAIN H y hy) ha] at hdrop
  have hfFinite := entireOrder_finite Θ hΘ h0 y
  have hhFinite : analyticOrderAt (stieltjes H) y ≠ ⊤ := by
    intro htop
    have he : (⊤ : ℕ∞) = analyticOrderAt Θ y := by simpa [htop] using hdrop
    exact hfFinite he.symm
  have hsFinite : analyticOrderAt (stieltjes H) y + analyticOrderAt Θ y ≠ ⊤ := by
    intro ht
    exact (ENat.add_eq_top.mp ht).elim hhFinite hfFinite
  have hn := congrArg ENat.toNat hdrop
  rw [ENat.toNat_add hsFinite (by simp : (1 : ℕ∞) ≠ ⊤),
    ENat.toNat_add hhFinite hfFinite] at hn
  change (analyticOrderAt (stieltjes H) y).toNat + (analyticOrderAt Θ y).toNat + 1 =
    (analyticOrderAt Θ y).toNat at hn
  omega

theorem HVR_GERM_LOGDERIV_ON_DOMAIN
    (H : HVRPositiveResolvent) (Θ : ℂ → ℂ)
    (hΘ : Differentiable ℂ Θ) (h0 : Θ 0 ≠ 0)
    (hgerm : (fun y => deriv Θ y / Θ y) =ᶠ[𝓝 (0 : ℂ)] stieltjes H)
    {y : ℂ} (hy : y ∈ stieltjesDomain H.actualKappa) :
    deriv Θ y / Θ y = stieltjes H y :=
  (div_eq_iff (HVR_GERM_EXCLUDES_DOMAIN_ZEROS H Θ hΘ h0 hgerm y hy)).2
    (HVR_GERM_CONTINUES_ODE H Θ hΘ h0 hgerm hy)

/-- Off-axis zero in the s-plane cannot map to the excluded negative
real slit. No functional equation or reflection premise is needed here. -/
theorem centeredSquare_mem_domain_of_offline (k : ℝ) (hk : 0 < k)
    (s : ℂ) (hs : s.re ≠ (1 : ℝ) / 2) :
    (s - (1 / 2 : ℂ)) ^ 2 ∈ stieltjesDomain k := by
  let z := s - (1 / 2 : ℂ)
  have hz : z.re ≠ 0 := by
    dsimp [z]
    simp only [Complex.sub_re, Complex.div_ofReal_re, Complex.one_re]
    norm_num
    intro h
    exact hs (by linarith)
  change z ^ 2 ∈ stieltjesDomain k
  apply (STIELTJES_DOMAIN_IFF k hk _).2
  by_cases hi : z.im = 0
  · left
    have hre : (z ^ 2).re = z.re * z.re := by
      rw [pow_two, Complex.mul_re, hi, mul_zero, sub_zero]
    rw [hre]
    have hn := inv_pos.mpr hk
    nlinarith only [sq_nonneg z.re, hn]
  · right
    rw [pow_two, Complex.mul_im]
    intro hzero
    have he : 2 * (z.re * z.im) = 0 := by linear_combination hzero
    exact (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (mul_ne_zero hz hi)) he

/-- Central zeros are accounted for by the explicit power y^m. -/
theorem SQUARED_HVR_GERM_TO_COMPLETED_ZERO_LINE
    (H : HVRPositiveResolvent) (F Θ : ℂ → ℂ) (m : ℕ)
    (hΘ : Differentiable ℂ Θ) (h0 : Θ 0 ≠ 0)
    (hSquare : ∀ s, F s = (s - (1 / 2 : ℂ)) ^ (2 * m) *
      Θ ((s - (1 / 2 : ℂ)) ^ 2))
    (hgerm : (fun y => deriv Θ y / Θ y) =ᶠ[𝓝 (0 : ℂ)] stieltjes H) :
    ∀ s : ℂ, F s = 0 → s.re = (1 : ℝ) / 2 := by
  intro s hs
  by_contra hbad
  have hy := centeredSquare_mem_domain_of_offline H.actualKappa H.actualKappa_pos s hbad
  have hThetaNonzero := HVR_GERM_EXCLUDES_DOMAIN_ZEROS H Θ hΘ h0 hgerm _ hy
  have hs0 : s - (1 / 2 : ℂ) ≠ 0 := by
    intro h
    have h' := congrArg Complex.re (sub_eq_zero.mp h)
    norm_num at h'
    exact hbad h'
  rw [hSquare s] at hs
  exact (mul_ne_zero (pow_ne_zero _ hs0) hThetaNonzero) hs

/-- The minimal actual-function HVR package. Unlike the earlier polynomial
readout, this does not contain coefficient, tail, multiplier or obstruction
fields. A datumwise endpoint must actually be identified with the
completed function; a principal endpoint alone supplies no family lift. -/
structure AutomorphicHVRSquaredGerm (A : AutomorphicData) (C : CompletedData A) where
  endpoint : A.Datum → HVRPositiveResolvent
  theta : A.Datum → ℂ → ℂ
  centralOrder : A.Datum → ℕ
  thetaEntire : ∀ D, Differentiable ℂ (theta D)
  thetaOriginNonzero : ∀ D, theta D 0 ≠ 0
  exactSquare : ∀ D s, C.completion D s =
    (s - (1 / 2 : ℂ)) ^ (2 * centralOrder D) * theta D ((s - (1 / 2 : ℂ)) ^ 2)
  actualGerm : ∀ D, (fun y => deriv (theta D) y / theta D y) =ᶠ[𝓝 (0 : ℂ)]
    stieltjes (endpoint D)

theorem GRAND_RH_COMPLETED_FROM_HVR_SQUARED_GERM
    (A : AutomorphicData) (C : CompletedData A) (L : AutomorphicHVRSquaredGerm A C) :
    GRAND_RH_COMPLETED C := by
  intro D s hs
  exact SQUARED_HVR_GERM_TO_COMPLETED_ZERO_LINE (L.endpoint D) (C.completion D)
    (L.theta D) (L.centralOrder D) (L.thetaEntire D) (L.thetaOriginNonzero D)
    (L.exactSquare D) (L.actualGerm D) s hs

theorem GRAND_RH_ON_FROM_HVR_SQUARED_GERM
    (A : AutomorphicData) (C : CompletedData A) (U : CompletedAutomorphicUniverse)
    (coverage : ExactCompletedCoverage C U) (L : AutomorphicHVRSquaredGerm A C) :
    GRAND_RH_COMPLETED_ON U :=
  completedRH_on_of_coverage C U coverage (GRAND_RH_COMPLETED_FROM_HVR_SQUARED_GERM A C L)

/-- For non-self-dual data the receiver can work with an entire paired
completion. The pair must actually preserve every original zero. -/
structure GermPairZeroCoverage {A : AutomorphicData} (C : CompletedData A)
    (U : CompletedAutomorphicUniverse) where
  encode : ∀ (K : U.base.NumberField) (n : ℕ), 0 < n → U.base.Cuspidal K n → A.Datum
  preserveZero : ∀ (K : U.base.NumberField) (n : ℕ) (hn : 0 < n)
    (π : U.base.Cuspidal K n) (ρ : ℂ), U.completion K n π ρ = 0 →
      C.completion (encode K n hn π) ρ = 0

theorem GRAND_RH_ON_FROM_HVR_PAIRED_SQUARED_GERM
    (A : AutomorphicData) (C : CompletedData A) (U : CompletedAutomorphicUniverse)
    (coverage : GermPairZeroCoverage C U) (L : AutomorphicHVRSquaredGerm A C) :
    GRAND_RH_COMPLETED_ON U := by
  intro K n hn π ρ hz
  exact GRAND_RH_COMPLETED_FROM_HVR_SQUARED_GERM A C L
    (coverage.encode K n hn π) ρ (coverage.preserveZero K n hn π ρ hz)

#print axioms STIELTJES_ANALYTIC_ON_DOMAIN
#print axioms HVR_GERM_CONTINUES_ODE
#print axioms HVR_GERM_EXCLUDES_DOMAIN_ZEROS
#print axioms GRAND_RH_COMPLETED_FROM_HVR_SQUARED_GERM
#print axioms GRAND_RH_ON_FROM_HVR_PAIRED_SQUARED_GERM

end LanglandsAssembly.GrandRHHVRGermContinuation
