import ZETA7_GDMRH_CONDITIONAL.Spine.AHVRLiteral
import ZETA7_GDMRH_CONDITIONAL.Spine.PoissonCentered
import Mathlib.Analysis.Normed.Group.Tannery

/-!
BX-01/BX-02. Exact AHVR determinant positivity, Poisson identity and
actual analytic multiplicity. Donor derivative/fiber proofs adapted
from AHVRCharacter, AHVRPrimeIdentification and AHVRPrimeZeros.
No global RH or GRH admission is invoked.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Topology BigOperators

namespace AHVR.Character
variable {N : ℕ} [NeZero N]

theorem amplitude_pos_of_witness {χ : DirichletCharacter ℂ N}
    {ι : Type} {γ : ι → ℝ} (w : AHVR.CharacterWitness χ ι γ)
    (τ : ℝ) {a : ℝ} (ha : 0 < a) :
    0 < amplitude χ τ a := by
  rw [w.determinant τ a ha]
  exact AHVR.diagonalProduct_pos w.referenceSummable τ ha

theorem completion_ne_zero_at_point_of_witness {χ : DirichletCharacter ℂ N}
    {ι : Type} {γ : ι → ℝ} (w : AHVR.CharacterWitness χ ι γ)
    (τ : ℝ) {a : ℝ} (ha : 0 < a) :
    completion χ (point τ a) ≠ 0 := by
  intro hz
  have hp := amplitude_pos_of_witness w τ ha
  unfold amplitude at hp
  rw [hz, Complex.normSq_zero, zero_div] at hp
  exact (lt_irrefl (0 : ℝ)) hp

private theorem point_eq_add (τ a : ℝ) :
    point τ a = (⟨1 / 2, τ⟩ : ℂ) + (a : ℂ) := by
  apply Complex.ext <;> simp [point]

/-- The horizontal derivative of the normalized squared modulus is its actual
arithmetic logarithmic response times the amplitude. -/
theorem amplitude_hasDerivAt_of_witness
    (χ : DirichletCharacter ℂ N) {ι : Type} {γ : ι → ℝ}
    (w : AHVR.CharacterWitness χ ι γ) (τ : ℝ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (amplitude χ τ)
      (2 * (deriv (completion χ) (point τ a) / completion χ (point τ a)).re *
        amplitude χ τ a) a := by
  let f := completion χ
  let d := deriv f (point τ a)
  let z := f (point τ a)
  let D := Complex.normSq (f (point τ 1))
  have hd : HasDerivAt (fun t : ℝ => f (point τ t)) d a := by
    have shift : HasDerivAt (fun w : ℂ => (⟨1 / 2, τ⟩ : ℂ) + w) 1 (a : ℂ) :=
      (hasDerivAt_id (a : ℂ)).const_add _
    have fc := ((completion_differentiable χ)
      ((⟨1 / 2, τ⟩ : ℂ) + (a : ℂ))).hasDerivAt.comp (a : ℂ) shift
    simpa only [d, f, point_eq_add, Function.comp_apply, mul_one, one_mul] using fc.comp_ofReal
  have hre : HasDerivAt (fun t : ℝ => (f (point τ t)).re) d.re a :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt a hd
  have him : HasDerivAt (fun t : ℝ => (f (point τ t)).im) d.im a :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt a hd
  have cal : HasDerivAt (amplitude χ τ)
      ((d.re * z.re + z.re * d.re + (d.im * z.im + z.im * d.im)) / D) a :=
    ((hre.mul hre).add (him.mul him)).div_const D
  have hz : Complex.normSq z ≠ 0 :=
    (Complex.normSq_pos.mpr (completion_ne_zero_at_point_of_witness w τ ha)).ne'
  have hD : D ≠ 0 :=
    (Complex.normSq_pos.mpr (completion_ne_zero_at_point_of_witness w τ zero_lt_one)).ne'
  apply cal.congr_deriv
  change _ = 2 * (d / z).re * (Complex.normSq z / D)
  rw [Complex.div_re]
  field_simp [hz, hD] <;> ring


end AHVR.Character

namespace Zeta7GDMRH
open LanglandsAssembly.AHVRPNTSharpCutoff

theorem completion_nonzero_of_witness {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} {ι : Type} {γ : ι → ℝ}
    (w : AHVR.CharacterWitness χ ι γ) (s : ℂ) (hs : s ∈ rightDomain) :
    completion χ s ≠ 0 := by
  have hr : (1 / 2 : ℝ) < s.re := hs
  have hp : AHVR.Character.point s.im (s.re - 1 / 2) = s := by
    apply Complex.ext
    · change 1 / 2 + (s.re - 1 / 2) = s.re
      ring
    · rfl
  have hn := AHVR.Character.completion_ne_zero_at_point_of_witness
    w s.im (sub_pos.mpr hr)
  rw [hp, AHVR.Character.completion_eq_sharp] at hn
  exact hn

def ActualOccurrencePoisson {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {ι : Type} (γ : ι → ℝ) : Prop :=
  ∀ τ a : ℝ, 0 < a →
    HasSum (fun i => a / ((τ - γ i)^2 + a^2))
      (actualCompletedResponse χ (point a τ)).re

theorem occurrencePoisson_of_witness {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} {ι : Type} {γ : ι → ℝ}
    (w : AHVR.CharacterWitness χ ι γ) : ActualOccurrencePoisson χ γ := by
  intro t a ha
  have hd := AHVR.diagonalProduct_hasDerivAt w.referenceSummable t ha
  have hev : AHVR.Character.amplitude χ t =ᶠ[𝓝 a]
      AHVR.diagonalProduct γ t := by
    filter_upwards [Ioi_mem_nhds ha] with x hx
    exact w.determinant t x hx
  have hd' := hd.congr_of_eventuallyEq hev
  have he := (AHVR.Character.amplitude_hasDerivAt_of_witness χ w t ha).unique hd'
  rw [← w.determinant t a ha] at he
  have hpos := AHVR.Character.amplitude_pos_of_witness w t ha
  have he' : (2 * (actualCompletedResponse χ (point a t)).re) *
      AHVR.Character.amplitude χ t a =
      (2 * a * AHVR.resolventTrace γ t a) * AHVR.Character.amplitude χ t a := by
    rw [mul_comm (2 * a * AHVR.resolventTrace γ t a)]
    simpa only [AHVR.Character.completion_eq_sharp, actualCompletedResponse,
      AHVR.Character.point, point] using he
  have hc := mul_right_cancel₀ hpos.ne' he'
  have hv : (actualCompletedResponse χ (point a t)).re =
      a * AHVR.resolventTrace γ t a := by linarith
  rw [hv]
  unfold AHVR.resolventTrace
  apply ((AHVR.resolventWeight_summable w.referenceSummable t ha).hasSum.mul_left a).congr_fun
  intro i
  simp [AHVR.resolventWeight, sub_sq_comm (γ i) t, div_eq_mul_inv]

private theorem completion_order_finite_of_witness {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} {ι : Type} {γ : ι → ℝ}
    (w : AHVR.CharacterWitness χ ι γ) (z : ℂ) :
    analyticOrderAt (completion χ) z ≠ ⊤ := by
  intro h
  have hA : AnalyticOnNhd ℂ (completion χ) (Set.univ : Set ℂ) :=
    fun s _ => (completion_differentiable χ).analyticAt s
  have hz := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ z) (analyticOrderAt_eq_top.mp h)
  exact completion_nonzero_of_witness w 2 (by norm_num [rightDomain])
    (hz (mem_univ (2 : ℂ)))

private theorem scaled_logDeriv_tendsto
    (F : ℂ → ℂ) (z : ℂ) (hF : AnalyticAt ℂ F z) (hfinite : analyticOrderAt F z ≠ ⊤) :
    Tendsto (fun w : ℂ => (w - z) * logDeriv F w) (𝓝[≠] z)
      (𝓝 (analyticOrderNatAt F z : ℂ)) := by
  let m := analyticOrderNatAt F z
  obtain ⟨g, hg, hg0, heq⟩ := hF.analyticOrderAt_ne_top.mp hfinite
  have hfac : F =ᶠ[𝓝 z] fun w : ℂ => (w - z) ^ m * g w := by
    simpa only [smul_eq_mul, m] using heq
  have hgcont : ContinuousAt (logDeriv g) z := hg.deriv.continuousAt.div hg.continuousAt hg0
  have hcont : ContinuousAt
      (fun w : ℂ => (m : ℂ) + (w - z) * logDeriv g w) z :=
    continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hgcont)
  have hlim : Tendsto (fun w : ℂ => (m : ℂ) + (w - z) * logDeriv g w)
      (𝓝[≠] z) (𝓝 (m : ℂ)) := by
    simpa only [sub_self, zero_mul, add_zero] using hcont.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] z ≤ 𝓝 z)
  apply hlim.congr'
  filter_upwards [(logDeriv_congr_nhds hfac).filter_mono nhdsWithin_le_nhds,
      hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      (hg.continuousAt.eventually_ne hg0).filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin (a := z) (s := {z}ᶜ)] with w hw hgw hgwn hne
  have hwz : w - z ≠ 0 := sub_ne_zero.mpr (show w ≠ z from hne)
  have hbase : HasDerivAt (fun u : ℂ => u - z) 1 w := (hasDerivAt_id w).sub_const z
  have hpow : DifferentiableAt ℂ (fun u : ℂ => (u - z) ^ m) w :=
    hbase.differentiableAt.pow m
  have hlogbase : logDeriv (fun u : ℂ => u - z) w = 1 / (w - z) := by
    rw [logDeriv_apply, hbase.deriv]
  rw [hw, logDeriv_mul (f := fun u : ℂ => (u - z) ^ m) (g := g) w
    (pow_ne_zero m hwz) hgwn hpow hgw.differentiableAt,
    logDeriv_fun_pow hbase.differentiableAt m, hlogbase]
  field_simp [hwz] <;> ring


theorem point_eq_criticalPoint_add (a t : ℝ) :
    point a t = criticalPoint t + (a : ℂ) := by
  apply Complex.ext <;> simp [point, criticalPoint, Complex.mul_re, Complex.mul_im]

theorem actualResponse_scaled_tendsto_of_witness
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {ι : Type} {γ : ι → ℝ} (w : AHVR.CharacterWitness χ ι γ) (t : ℝ) :
    Tendsto (fun a : ℝ => a * (actualCompletedResponse χ (point a t)).re)
      (𝓝[>] 0) (𝓝 (LanglandsAssembly.AHVRPNTSharpCutoff.multiplicity χ t : ℝ)) := by
  let z := criticalPoint t
  have hc : Continuous (fun a : ℝ => z + (a : ℂ)) :=
    continuous_const.add Complex.continuous_ofReal
  have hpath : Tendsto (fun a : ℝ => z + (a : ℂ)) (𝓝[>] 0) (𝓝[≠] z) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (hc.tendsto 0).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    · filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with a ha
      change z + (a : ℂ) ≠ z
      simpa using (Complex.ofReal_ne_zero.mpr (show 0 < a from ha).ne')
  have hh := (scaled_logDeriv_tendsto (completion χ) z
    ((completion_differentiable χ).analyticAt z)
    (completion_order_finite_of_witness w z)).comp hpath
  have hre := (Complex.continuous_re.tendsto _).comp hh
  simpa [Function.comp_def, z, point_eq_criticalPoint_add, actualCompletedResponse, logDeriv_apply,
    LanglandsAssembly.AHVRPNTSharpCutoff.multiplicity, Complex.mul_re] using hre


theorem poisson_fiber_tendsto_of_witness
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {ι : Type} {γ : ι → ℝ} (w : AHVR.CharacterWitness χ ι γ)
    (h : ActualOccurrencePoisson χ γ) (t : ℝ) :
    Tendsto (fun a : ℝ => a * (actualCompletedResponse χ (point a t)).re) (𝓝[>] 0)
      (𝓝 (∑' i, if γ i = t then (1 : ℝ) else 0)) := by
  classical
  let K (a : ℝ) (i : ι) := a^2 / ((t - γ i)^2 + a^2)
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  have hsmall : ∀ᶠ a : ℝ in 𝓝[>] 0, a < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have hlim (i : ι) : Tendsto (fun a => K a i) (𝓝[>] 0)
      (𝓝 (if γ i = t then (1 : ℝ) else 0)) := by
    by_cases hi : γ i = t
    · rw [if_pos hi]
      apply tendsto_const_nhds.congr'
      filter_upwards [hpos] with a ha
      simp [K, hi, ha.ne']
    · rw [if_neg hi]
      have hne : t - γ i ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
      have hden : (t - γ i)^2 + (0 : ℝ)^2 ≠ 0 := by simp [hne]
      have hc : ContinuousAt (fun a : ℝ => K a i) 0 :=
        (by fun_prop : ContinuousAt (fun a : ℝ => a^2) 0).div (by fun_prop) hden
      exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa [K] using hc.tendsto)
  have hbound : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ i, ‖K a i‖ ≤ AHVR.resolventWeight (γ i) t 1 := by
    filter_upwards [hpos, hsmall] with a ha ha1 i
    have hd : 0 < (t - γ i)^2 + a^2 := by positivity
    have he : 0 < (t - γ i)^2 + 1 := by positivity
    have ha2 : a^2 ≤ 1 := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1.le)]
    have hprod := mul_le_mul_of_nonneg_right ha2 (sq_nonneg (t - γ i))
    rw [show ‖K a i‖ = K a i by apply Real.norm_of_nonneg; dsimp [K]; positivity]
    simp only [K, AHVR.resolventWeight, one_pow, sub_sq_comm (γ i) t]
    rw [div_le_div_iff₀ hd he]
    nlinarith only [hprod]
  have hb := tendsto_tsum_of_dominated_convergence
      (AHVR.resolventWeight_summable w.referenceSummable t zero_lt_one) hlim hbound
  apply hb.congr'
  filter_upwards [hpos] with a ha
  rw [← (h t a ha).tsum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro i
  dsimp [K]
  ring


theorem actual_multiplicity_eq_fiber_of_witness {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} {ι : Type} {γ : ι → ℝ}
    (w : AHVR.CharacterWitness χ ι γ) (t : ℝ) :
    (LanglandsAssembly.AHVRPNTSharpCutoff.multiplicity χ t : ℝ) = ∑' i, if γ i = t then (1 : ℝ) else 0 :=
  tendsto_nhds_unique (actualResponse_scaled_tendsto_of_witness w t)
    (poisson_fiber_tendsto_of_witness w (occurrencePoisson_of_witness w) t)

theorem actualMultiplicityPoisson_of_fullAHVR
    (hA : AHVR.ArithmeticHilbertVectorResolvent)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) :
    ActualMultiplicityPoisson χ := by
  obtain ⟨ι, γ, w⟩ := hA q χ hp
  exact actualMultiplicityPoisson_of_occurrenceFibers χ γ
    (occurrencePoisson_of_witness w) (actual_multiplicity_eq_fiber_of_witness w)

theorem completion_nonzero_of_fullAHVR
    (hA : AHVR.ArithmeticHilbertVectorResolvent)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) :
    ∀ s ∈ rightDomain, completion χ s ≠ 0 := by
  obtain ⟨ι, γ, w⟩ := hA q χ hp
  exact completion_nonzero_of_witness w

theorem completedResponse_centered_of_fullAHVR
    (hA : AHVR.ArithmeticHilbertVectorResolvent)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) :
    ∀ s ∈ rightDomain,
      HasSum (fun t : ℝ => (LanglandsAssembly.AHVRPNTSharpCutoff.multiplicity χ t : ℂ) *
        ((s - criticalPoint t)⁻¹ - ((2 : ℂ) - criticalPoint t)⁻¹))
        (actualCompletedResponse χ s - actualCompletedResponse χ 2) :=
  completedResponse_centered_of_actualPoisson χ
    (completion_nonzero_of_fullAHVR hA χ hp)
    (actualMultiplicityPoisson_of_fullAHVR hA χ hp)

end Zeta7GDMRH
