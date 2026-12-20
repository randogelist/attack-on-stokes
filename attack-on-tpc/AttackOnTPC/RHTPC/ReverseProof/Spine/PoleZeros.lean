import AttackOnTPC.RHTPC.Spine.MellinRates
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Zeta zeros in the right half of the critical strip

Reflection turns a failure of mathlib's RH into a zero in this half-strip.
The closed-disk finiteness proof applies to arbitrary complex centers.
-/
set_option autoImplicit false
noncomputable section
namespace AttackOnTPC.RHTPC
open Complex

def rightZeros : Set ℂ := {z | 1/2 < z.re ∧ z ≠ 1 ∧ riemannZeta z = 0}

theorem rightZeros_nonempty (hf : ¬ _root_.RiemannHypothesis) : rightZeros.Nonempty := by
  by_contra he
  have halfPlane (s : ℂ) (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 :=
    fun hz => he ⟨s, hs, hs1, hz⟩
  apply hf
  intro s hz htriv hsOne
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num [riemannZeta_zero] at hz
  have hGamma : Gammaℝ s ≠ 0 := by
    intro hg
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hg
    cases n with
    | zero => exact hs0 (by simpa using hn)
    | succ n =>
        apply htriv
        refine ⟨n, ?_⟩
        simpa only [Nat.cast_succ, neg_mul] using hn
  have hcomp : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hs0] at hz
    simpa only [zero_mul] using (div_eq_iff hGamma).mp hz
  have hreflect : riemannZeta (1 - s) = 0 := by
    rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr hsOne.symm),
      completedRiemannZeta_one_sub, hcomp, zero_div]
  apply le_antisymm
  · exact le_of_not_gt fun hright => halfPlane s hright hsOne hz
  · apply le_of_not_gt
    intro hleft
    exact halfPlane (1 - s) (by
      rw [Complex.sub_re, Complex.one_re]
      linarith) (by intro eq; apply hs0; exact sub_eq_self.mp eq) hreflect

theorem rightZeros_re_lt (z : ℂ) (hz : z ∈ rightZeros) : z.re < 1 :=
  lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hz.2.2

theorem rightZeros_re_le (z : ℂ) (hz : z ∈ rightZeros) : z.re ≤ 1 :=
  (rightZeros_re_lt z hz).le

theorem rightZeros_disk_finite (c : ℂ) (r : ℝ) :
    {z : ℂ | z ∈ rightZeros ∧ ‖c - z‖ ≤ r}.Finite := by
  apply (isCompact_closedBall c r).inter_riemannZetaZeros_finite.subset
  rintro z ⟨hz, hr⟩
  exact ⟨Metric.mem_closedBall.mpr (by rw [dist_comm, dist_eq_norm]; exact hr),
    mem_riemannZetaZeros.mpr hz.2.2⟩

theorem rightZeros_finite (a : ℝ) (r : ℝ) :
    {z : ℂ | z ∈ rightZeros ∧ ‖(a : ℂ) - z‖ ≤ r}.Finite :=
  rightZeros_disk_finite a r

open Filter Topology MeasureTheory Asymptotics Set

/-! The fractional part in the Euler summation formula is nonnegative.
Using its Mellin transform avoids a conditional sum on the real strip. -/

private def zFrac (x : ℝ) : ℂ := ((x - (⌊x⌋₊ : ℝ) : ℝ) : ℂ)
private def zTail := (Ioi (1 : ℝ)).indicator zFrac

private lemma zTail_bound (x : ℝ) : ‖zTail x‖ ≤ 1 := by
  by_cases hx : x ∈ Ioi (1 : ℝ)
  · have hn := zero_le_one.trans (le_of_lt (mem_Ioi.mp hx))
    rw [zTail, indicator_of_mem hx, zFrac, norm_real, Real.norm_of_nonneg
      (sub_nonneg.mpr (Nat.floor_le hn))]
    linarith only [Nat.lt_floor_add_one x]
  · rw [zTail, indicator_of_notMem hx, norm_zero]
    exact zero_le_one

private lemma zTail_loc : LocallyIntegrableOn zTail (Ioi 0) := by
  have hm : Measurable zTail := by
    unfold zTail
    refine Measurable.indicator ?_ measurableSet_Ioi
    unfold zFrac
    have hc : Measurable (fun n : ℕ => (n : ℝ)) :=
      continuous_of_discreteTopology.measurable
    exact Complex.continuous_ofReal.measurable.comp
      (measurable_id.sub (hc.comp Nat.measurable_floor))
  exact (locallyIntegrableOn_const (1 : ℝ)).mono hm.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa using zTail_bound x)

private lemma zTail_top : zTail =O[atTop] fun x : ℝ => x ^ (-(0 : ℝ)) :=
  isBigO_of_le _ fun x => by simpa using zTail_bound x

private lemma zTail_bot (b : ℝ) : zTail =O[𝓝[>] 0] fun x : ℝ => x ^ (-b) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))]
    with x hx
  have he : x ∉ Ioi (1 : ℝ) := not_lt.mpr (le_of_lt (mem_Iio.mp hx))
  rw [zTail, indicator_of_notMem he, norm_zero, one_mul]
  exact norm_nonneg _

private def fracMellin (s : ℂ) : ℂ := mellin zTail (-s)

private lemma fracMellin_diff {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ fracMellin s := by
  have hd := mellin_differentiableAt_of_isBigO_rpow (s := -s) zTail_loc zTail_top
    (by simpa using hs) (zTail_bot ((-s).re - 1)) (by linarith)
  exact hd.comp s (differentiableAt_id.neg)

private lemma fracMellin_integrable {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ)^(-s-1) * zFrac x) (Ioi 1) := by
  have h := mellinConvergent_of_isBigO_rpow (s := -s) zTail_loc zTail_top
    (by simpa using hs) (zTail_bot ((-s).re - 1)) (by linarith)
  have hsub : Ioi (1 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  unfold MellinConvergent at h
  exact (h.mono_set hsub).congr_fun
    (fun x hx => by
      change ((x : ℂ)^(-s-1)) * zTail x = _
      rw [zTail, indicator_of_mem hx]) measurableSet_Ioi

private lemma fracMellin_eq (s : ℂ) :
    fracMellin s = ∫ x : ℝ in Ioi 1, (x : ℂ)^(-s-1) * zFrac x := by
  have hsub : Ioi (1 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  simp_rw [fracMellin, mellin, zTail, ← indicator_smul, smul_eq_mul,
    integral_indicator measurableSet_Ioi, Measure.restrict_restrict_of_subset hsub]

private lemma zeta_count_integral {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * ∫ x : ℝ in Ioi 1, (⌊x⌋₊ : ℂ) * (x : ℂ)^(-s-1) := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (1 : ℕ → ℂ) k) =O[atTop]
      fun n => (n : ℝ) ^ (1 : ℝ) := by
    refine isBigO_of_le _ fun n => ?_
    simp [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
  rw [← LSeries_one_eq_riemannZeta hs,
    LSeries_eq_mul_integral _ zero_le_one hs (LSeriesSummable_one_iff.mpr hs) hO]
  rw [show -(s + 1) = -s - 1 by ring]
  simp [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]

private lemma regular_zeta_at {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s = (s-1) * riemannZeta s := by
  rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
    DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]

private lemma euler_on_right {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s = s * (1 - (s-1) * fracMellin s) := by
  have h1 : s ≠ 1 := by intro h; rw [h, one_re] at hs; exact lt_irrefl _ hs
  have hm : (-s).re < -1 := by rwa [neg_re, neg_lt_neg_iff]
  have hi : (s-1) * (∫ x : ℝ in Ioi 1, (x : ℂ)^(-s)) = 1 := by
    rw [integral_Ioi_cpow_of_lt hm zero_lt_one, ofReal_one, one_cpow,
      show -s+1 = -(s-1) by ring, neg_div_neg_eq, mul_div_cancel₀ _ (sub_ne_zero.mpr h1)]
  have he : (∫ x : ℝ in Ioi 1, (⌊x⌋₊ : ℂ) * (x : ℂ)^(-s-1)) =
      (∫ x : ℝ in Ioi 1, (x : ℂ)^(-s)) - fracMellin s := by
    rw [fracMellin_eq, ← integral_sub (integrableOn_Ioi_cpow_of_lt hm zero_lt_one)
      (fracMellin_integrable (zero_lt_one.trans hs))]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans (mem_Ioi.mp hx)).ne'
    rw [zFrac, ofReal_sub, ofReal_natCast, cpow_sub _ _ hx0, cpow_one]
    field_simp
    <;> ring
  rw [regular_zeta_at h1, zeta_count_integral hs, he]
  linear_combination s * hi

private lemma euler_on_strip {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s = s * (1 - (s-1) * fracMellin s) := by
  let V := {z : ℂ | 0 < z.re}
  have ho : IsOpen V := isOpen_lt continuous_const continuous_re
  have hc : Convex ℝ V := convex_halfSpace_gt
    Complex.reLm.isLinear 0
  have hd : DifferentiableOn ℂ (fun z : ℂ => z * (1 - (z-1) * fracMellin z)) V := by
    intro z hz
    have hId : DifferentiableAt ℂ (fun w : ℂ => w) z := differentiableAt_id
    have hOne : DifferentiableAt ℂ (fun _ : ℂ => (1 : ℂ)) z := differentiableAt_const 1
    exact (hId.mul (hOne.sub ((hId.sub hOne).mul
      (fracMellin_diff (s := z) hz)))).differentiableWithinAt
  have hf : DifferentiableOn ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) V :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).differentiableOn
  refine (hf.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (hd.analyticOnNhd ho) hc.isPreconnected (z₀ := 2) (by change 0 < (2 : ℂ).re; norm_num)
    ?_ (show s ∈ V from hs)
  have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 2 :=
    (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp)
  exact eventually_of_mem hV fun z hz => euler_on_right (s := z) hz

theorem rightZeros_im_ne (z : ℂ) (hz : z ∈ rightZeros) : z.im ≠ 0 := by
  intro hi
  have h0 := hz.1
  have hp : 0 < z.re := by linarith
  have hz1 := rightZeros_re_lt z hz
  have hEq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hi]
  let g (x : ℝ) := x ^ (-z.re-1) * (x - (⌊x⌋₊ : ℝ))
  have hg : 0 ≤ ∫ x : ℝ in Ioi 1, g x := by
    refine setIntegral_nonneg measurableSet_Ioi fun x hx => ?_
    have hn := zero_le_one.trans (mem_Ioi.mp hx).le
    exact mul_nonneg (Real.rpow_nonneg hn _) (sub_nonneg.mpr (Nat.floor_le hn))
  have he : fracMellin z = ((∫ x : ℝ in Ioi 1, g x : ℝ) : ℂ) := by
    rw [fracMellin_eq, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hn := zero_le_one.trans (mem_Ioi.mp hx).le
    have hw : ((x ^ (-z.re - 1) : ℝ) : ℂ) = (x : ℂ)^(-z-1) := by
      rw [ofReal_cpow hn, ofReal_sub, ofReal_neg, ofReal_one, ← hEq]
    simp only [g, ofReal_mul, hw, zFrac]
  have heq := euler_on_strip hp
  rw [regular_zeta_at hz.2.1, hz.2.2, mul_zero, he] at heq
  have hne : z ≠ 0 := by intro h; rw [h, zero_re] at hp; exact lt_irrefl _ hp
  have hb : 1 - (z-1) * ((∫ x : ℝ in Ioi 1, g x : ℝ) : ℂ) = 0 :=
    (mul_eq_zero.mp heq.symm).resolve_left hne
  have h := congrArg Complex.re hb
  simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, zero_re] at h
  linarith only [h, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz1.le) hg]

end AttackOnTPC.RHTPC
