import AHVRCharacterCompletion
import AHVRChart
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.LogDerivEqOrderDivAddAnalytic
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! The statistic on the zero side uses zeros of the specified entire
completion itself. Compactly supported tests restrict its sum to finitely
many ordinates. The factor `analyticOrderNatAt` includes central and
multiple zeros without choosing an enumeration. -/

noncomputable section

open Filter Set
open scoped Topology CompactlySupported

namespace AHVR.PrimeReconstruction

variable {q : ℕ} [NeZero q]

/-- The point at ordinate `t` on the critical line. -/
def criticalPoint (t : ℝ) : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I

@[simp] theorem criticalPoint_im (t : ℝ) : (criticalPoint t).im = t := by
  simp [criticalPoint, Complex.mul_im]

theorem criticalPoint_continuous : Continuous criticalPoint := by
  unfold criticalPoint
  fun_prop

/-- Analytic multiplicity of the actual completed function on the line.
This is zero at every nonzero value of the completion. -/
def multiplicity (χ : DirichletCharacter ℂ q) (t : ℝ) : ℕ :=
  analyticOrderNatAt (Character.completion χ) (criticalPoint t)

private theorem completion_analyticOn (χ : DirichletCharacter ℂ q) :
    AnalyticOnNhd ℂ (Character.completion χ) univ :=
  fun z _ => (Character.completion_differentiable χ).analyticAt z

private theorem completion_not_eqOn_zero (χ : DirichletCharacter ℂ q) :
    ¬ EqOn (Character.completion χ) 0 univ := by
  intro h
  exact Character.completion_one_ne_zero χ (h (mem_univ 1))

theorem completion_order_finite (χ : DirichletCharacter ℂ q) (z : ℂ) :
    analyticOrderAt (Character.completion χ) z ≠ ⊤ := by
  intro h
  apply completion_not_eqOn_zero χ
  exact (completion_analyticOn χ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ z) (analyticOrderAt_eq_top.mp h)

theorem multiplicity_pos_iff (χ : DirichletCharacter ℂ q) (t : ℝ) :
    0 < multiplicity χ t ↔ Character.completion χ (criticalPoint t) = 0 := by
  change 0 < analyticOrderNatAt _ _ ↔ _
  constructor
  · intro h
    exact apply_eq_zero_of_analyticOrderNatAt_ne_zero h.ne'
  · intro hz
    apply Nat.pos_of_ne_zero
    intro hzero
    have horder := ((Character.completion_differentiable χ).analyticAt
      (criticalPoint t)).analyticOrderAt_ne_zero.mpr hz
    apply horder
    rw [← Nat.cast_analyticOrderNatAt (completion_order_finite χ (criticalPoint t)), hzero] <;> simp

/-- Finiteness holds for any compact set of ordinates, using the analytic
identity principle and a nonzero value of the completion at 1. -/
theorem finite_zeros_on_compact (χ : DirichletCharacter ℂ q) {K : Set ℝ}
    (hK : IsCompact K) :
    {t : ℝ | t ∈ K ∧ Character.completion χ (criticalPoint t) = 0}.Finite := by
  let V : Set ℂ := criticalPoint '' K
  let U : Set ℂ := {z | Character.completion χ z ≠ 0}
  have hV : IsCompact V := hK.image criticalPoint_continuous
  have hU : U ∈ codiscreteWithin (univ : Set ℂ) :=
    ((completion_analyticOn χ).eqOn_zero_or_eventually_ne_zero_of_preconnected
      isPreconnected_univ).resolve_left (completion_not_eqOn_zero χ)
  have hfin : (V \ U).Finite :=
    hV.finite_sdiff_of_mem_codiscreteWithin ((Filter.codiscreteWithin_mono (subset_univ V)) hU)
  apply (hfin.image Complex.im).subset
  rintro t ⟨ht, hz⟩
  refine ⟨criticalPoint t, ⟨mem_image_of_mem _ ht, ?_⟩, criticalPoint_im t⟩
  exact fun hne => hne hz

/-- Integral of a compactly supported real test against the multiplicity
counting measure of the critical-line zeros. -/
def zeroStatistic (χ : DirichletCharacter ℂ q) (f : C_c(ℝ, ℝ)) : ℝ :=
  ∑' t : ℝ, (multiplicity χ t : ℝ) * f t

theorem finite_zeroStatistic_support (χ : DirichletCharacter ℂ q)
    (f : C_c(ℝ, ℝ)) :
    (Function.support (fun t : ℝ => (multiplicity χ t : ℝ) * f t)).Finite := by
  apply (finite_zeros_on_compact χ f.hasCompactSupport).subset
  intro t ht
  change (multiplicity χ t : ℝ) * f t ≠ 0 at ht
  refine ⟨subset_tsupport (f : ℝ → ℝ) (right_ne_zero_of_mul ht), ?_⟩
  apply (multiplicity_pos_iff χ t).mp
  apply Nat.pos_of_ne_zero
  intro hz
  exact ht (by simp [hz])

theorem zeroStatistic_summable (χ : DirichletCharacter ℂ q) (f : C_c(ℝ, ℝ)) :
    Summable (fun t : ℝ => (multiplicity χ t : ℝ) * f t) :=
  summable_of_hasFiniteSupport (finite_zeroStatistic_support χ f)

/-- Near an isolated zero, the scaled logarithmic derivative tends to its
analytic order. The regular factor of the analytic function contributes zero. -/
private theorem scaled_logDeriv_tendsto
    (F : ℂ → ℂ) (z : ℂ) (hF : AnalyticAt ℂ F z) (hfinite : analyticOrderAt F z ≠ ⊤) :
    Tendsto (fun w : ℂ => (w - z) * logDeriv F w) (𝓝[≠] z)
      (𝓝 (analyticOrderNatAt F z : ℂ)) := by
  obtain ⟨g, hg, hlocal⟩ := GlobalTheory.logDeriv_eq_order_div_add_analytic F z hF
    (fun h => hfinite (analyticOrderAt_eq_top.mpr h))
  have hcont : ContinuousAt (fun w : ℂ => (analyticOrderNatAt F z : ℂ) + (w - z) * g w) z :=
    continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hg.continuousAt)
  apply (show Tendsto _ (𝓝[≠] z) (𝓝 (analyticOrderNatAt F z : ℂ)) from by
    simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] z ≤ 𝓝 z)).congr'
  filter_upwards [hlocal, self_mem_nhdsWithin] with w hw hne
  rw [logDeriv_apply, hw.2]
  field_simp [sub_ne_zero.mpr (show w ≠ z from hne)] <;> ring

theorem chart_eq_criticalPoint_add (a t : ℝ) :
    chart a t = criticalPoint t + (a : ℂ) := by
  apply Complex.ext <;> simp [chart, criticalPoint, Complex.mul_re, Complex.mul_im]

/-- A single horizontal residue determines the actual ordinate multiplicity
and vanishes at heights which are not zeros. -/
theorem characterResponse_scaled_tendsto (χ : DirichletCharacter ℂ q) (t : ℝ) :
    Tendsto (fun a : ℝ => a * (characterResponse χ (chart a t)).re)
      (𝓝[>] 0) (𝓝 (multiplicity χ t : ℝ)) := by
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
  have hh := (scaled_logDeriv_tendsto (Character.completion χ) z
    ((Character.completion_differentiable χ).analyticAt z)
    (completion_order_finite χ z)).comp hpath
  have hre := (Complex.continuous_re.tendsto _).comp hh
  simpa [Function.comp_def, z, chart_eq_criticalPoint_add, characterResponse, logDeriv_apply,
    multiplicity, Complex.mul_re] using hre

end AHVR.PrimeReconstruction
