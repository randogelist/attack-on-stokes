import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

open MeasureTheory Set
open scoped ENNReal

namespace Measureman

/-- A continuous inverse Fourier norm cannot cross the bootstrap threshold
when the energy inequality bounds it by its initial value up to any time
on which the threshold holds. -/
theorem inverseNorm_le_initial {A : ℝ → ℝ} {T threshold : ℝ}
    (hA : ContinuousOn A (Icc 0 T))
    (hsmall : A 0 < threshold)
    (hbound : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, A s ≤ threshold) → A t ≤ A 0) :
    ∀ t ∈ Icc 0 T, A t ≤ A 0 := by
  have hits (t : ℝ) (ht : t ∈ Icc 0 T) (hcross : threshold ≤ A t) :
      ∃ s ∈ Icc 0 t, A s = threshold :=
    intermediate_value_Icc ht.1 (hA.mono fun _ hs => ⟨hs.1, hs.2.trans ht.2⟩)
      ⟨hsmall.le, hcross⟩
  have hbelow (t : ℝ) (ht : t ∈ Icc 0 T) : A t < threshold := by
    by_contra! hcross
    let level := Icc (0 : ℝ) T ∩ A ⁻¹' ({threshold} : Set ℝ)
    have hclosed : IsClosed level :=
      hA.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hc : IsCompact level :=
      isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
    obtain ⟨u, hu, heq⟩ := hits t ht hcross
    have hne : level.Nonempty := ⟨u, ⟨⟨hu.1, hu.2.trans ht.2⟩, heq⟩⟩
    obtain ⟨first, hfirst⟩ := hc.exists_isLeast hne
    have hmem : first ∈ Icc 0 T := hfirst.1.1
    have hlevel : A first = threshold := hfirst.1.2
    have hsafe (s : ℝ) (hs : s ∈ Icc 0 first) : A s ≤ threshold := by
      by_contra! habove
      obtain ⟨v, hv, hva⟩ := hits s ⟨hs.1, hs.2.trans hmem.2⟩ habove.le
      have hvfirst : first ≤ v :=
        hfirst.2 ⟨⟨hv.1, hv.2.trans (hs.2.trans hmem.2)⟩, hva⟩
      have hsf : s = first := le_antisymm hs.2 (hvfirst.trans hv.2)
      exact (ne_of_gt habove) (hsf ▸ hlevel)
    exact (not_le_of_gt hsmall) (hlevel ▸ hbound first hmem hsafe)
  intro t ht
  exact hbound t ht fun s hs => (hbelow s ⟨hs.1, hs.2.trans ht.2⟩).le

/-- The Duhamel energy inequality and pointwise Fourier interpolation
imply the uniform inverse-norm and integrated dissipation bound. -/
theorem inverseNorm_dissipation {A B D : ℝ → ℝ} {T viscosity C : ℝ}
    (hA : ContinuousOn A (Icc 0 T)) (hC : 0 ≤ C)
    (hsmall : C * A 0 < viscosity)
    (hD : ∀ s ∈ Icc 0 T, 0 ≤ D s)
    (hinterp : ∀ s ∈ Icc 0 T, B s ^ 2 ≤ A s * D s)
    (hDint : ∀ t ∈ Icc 0 T, IntervalIntegrable D volume 0 t)
    (hBint : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s => B s ^ 2) volume 0 t)
    (henergy : ∀ t ∈ Icc 0 T,
      A t + viscosity * (∫ s in 0..t, D s) ≤ A 0 + C * (∫ s in 0..t, B s ^ 2)) :
    ∀ t ∈ Icc 0 T, A t + (viscosity - C * A 0) * (∫ s in 0..t, D s) ≤ A 0 := by
  let threshold := A 0 + (viscosity - C * A 0) / (2 * (C + 1))
  have hden : 0 < 2 * (C + 1) := by linarith
  have hdifference : 0 < viscosity - C * A 0 := sub_pos.mpr hsmall
  have hthreshold : A 0 < threshold :=
    lt_add_of_pos_right _ (div_pos hdifference hden)
  have hcThreshold : C * threshold ≤ viscosity := by
    have hcfrac : C * ((viscosity - C * A 0) / (2 * (C + 1))) ≤
        viscosity - C * A 0 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hden).mpr
      rw [mul_comm (viscosity - C * A 0)]
      exact
        (mul_le_mul_of_nonneg_right (by linarith) hdifference.le)
    dsimp [threshold]
    rw [mul_add]
    linarith
  have bound (t : ℝ) (ht : t ∈ Icc 0 T) (M : ℝ) (hM : ∀ s ∈ Icc 0 t, A s ≤ M) :
      A t + (viscosity - C * M) * (∫ s in 0..t, D s) ≤ A 0 := by
    have hint : (∫ s in 0..t, B s ^ 2) ≤ M * (∫ s in 0..t, D s) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on ht.1 (hBint t ht) ((hDint t ht).const_mul M)
        fun s hs => (hinterp s ⟨hs.1, hs.2.trans ht.2⟩).trans
          (mul_le_mul_of_nonneg_right (hM s hs) (hD s ⟨hs.1, hs.2.trans ht.2⟩))
    have hmul := mul_le_mul_of_nonneg_left hint hC
    have hineq := henergy t ht
    nlinarith only [hineq, hmul]
  have hA0 := inverseNorm_le_initial hA hthreshold fun t ht hbelow => by
    have hnonneg : 0 ≤ ∫ s in 0..t, D s :=
      intervalIntegral.integral_nonneg ht.1 fun s hs => hD s ⟨hs.1, hs.2.trans ht.2⟩
    have habsorb := bound t ht threshold hbelow
    linarith [mul_nonneg (sub_nonneg.mpr hcThreshold) hnonneg]
  exact fun t ht => bound t ht (A 0) fun s hs => hA0 s ⟨hs.1, hs.2.trans ht.2⟩

/-- The dissipative estimate controls the time integral of the squared
unweighted Fourier mass on the same interval. -/
theorem inverseNorm_squaredMass_budget {A B D : ℝ → ℝ} {T viscosity C : ℝ}
    (hA : ContinuousOn A (Icc 0 T)) (hC : 0 ≤ C)
    (hsmall : C * A 0 < viscosity)
    (hnonneg : ∀ s ∈ Icc 0 T, 0 ≤ A s ∧ 0 ≤ D s)
    (hinterp : ∀ s ∈ Icc 0 T, B s ^ 2 ≤ A s * D s)
    (hDint : ∀ t ∈ Icc 0 T, IntervalIntegrable D volume 0 t)
    (hBint : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s => B s ^ 2) volume 0 t)
    (henergy : ∀ t ∈ Icc 0 T,
      A t + viscosity * (∫ s in 0..t, D s) ≤ A 0 + C * (∫ s in 0..t, B s ^ 2)) :
    ∀ t ∈ Icc 0 T, (∫ s in 0..t, B s ^ 2) ≤ A 0 ^ 2 / (viscosity - C * A 0) := by
  have hδ := sub_pos.mpr hsmall
  have hdiss := inverseNorm_dissipation hA hC hsmall (fun s hs => (hnonneg s hs).2)
    hinterp hDint hBint henergy
  have hD_nonneg (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ ∫ s in 0..t, D s :=
    intervalIntegral.integral_nonneg ht.1
      (fun s hs => (hnonneg s ⟨hs.1, hs.2.trans ht.2⟩).2)
  have hA_le (t : ℝ) (ht : t ∈ Icc 0 T) : A t ≤ A 0 :=
    (le_add_of_nonneg_right (mul_nonneg hδ.le (hD_nonneg t ht))).trans (hdiss t ht)
  intro t ht
  have hmass : (∫ s in 0..t, B s ^ 2) ≤ A 0 * (∫ s in 0..t, D s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht.1 (hBint t ht) ((hDint t ht).const_mul _) ?_
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    exact (hinterp s hsT).trans (mul_le_mul_of_nonneg_right (hA_le s hsT) (hnonneg s hsT).2)
  have hD_le : (∫ s in 0..t, D s) ≤ A 0 / (viscosity - C * A 0) := by
    apply (le_div_iff₀ hδ).2
    rw [mul_comm]
    linarith [hdiss t ht, (hnonneg t ht).1]
  calc
    _ ≤ A 0 * (∫ s in 0..t, D s) := hmass
    _ ≤ A 0 * (A 0 / (viscosity - C * A 0)) := mul_le_mul_of_nonneg_left hD_le (hnonneg 0 ⟨le_rfl, ht.1.trans ht.2⟩).1
    _ = _ := by rw [← mul_div_assoc, pow_two]

/-- The integrated energy balance majorizes the inverse norm by a continuous
function. This gives the small-data bounds even for representatives whose
reciprocal-frequency mass has only been shown finite at each time. -/
theorem inverseNorm_budget_of_integrated_energy {A B D : ℝ → ℝ} {T viscosity C : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hsmall : C * A 0 < viscosity)
    (hnonneg : ∀ s ∈ Icc 0 T, 0 ≤ A s ∧ 0 ≤ D s)
    (hinterp : ∀ s ∈ Icc 0 T, B s ^ 2 ≤ A s * D s)
    (hDint : ∀ t ∈ Icc 0 T, IntervalIntegrable D volume 0 t)
    (hBint : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s => B s ^ 2) volume 0 t)
    (henergy : ∀ t ∈ Icc 0 T,
      A t + viscosity * (∫ s in 0..t, D s) ≤ A 0 + C * (∫ s in 0..t, B s ^ 2)) :
    ∀ t ∈ Icc 0 T,
      A t + (viscosity - C * A 0) * (∫ s in 0..t, D s) ≤ A 0 ∧
      (∫ s in 0..t, B s ^ 2) ≤ A 0 ^ 2 / (viscosity - C * A 0) := by
  let M (t : ℝ) := A 0 + C * (∫ s in 0..t, B s ^ 2) - viscosity * ∫ s in 0..t, D s
  have hM0 : M 0 = A 0 := by simp [M]
  have hM (t : ℝ) (ht : t ∈ Icc 0 T) : A t ≤ M t := by
    exact le_sub_iff_add_le.mpr (henergy t ht)
  have hc {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 T) :
      ContinuousOn (fun t => ∫ s in 0..t, g s) (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using
      (intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc)
  have hcont : ContinuousOn M (Icc 0 T) :=
    (continuousOn_const.add (continuousOn_const.mul (hc (hBint T ⟨hT, le_rfl⟩)))).sub
      (continuousOn_const.mul (hc (hDint T ⟨hT, le_rfl⟩)))
  have he (t : ℝ) (_ : t ∈ Icc 0 T) :
      M t + viscosity * (∫ s in 0..t, D s) ≤ M 0 + C * (∫ s in 0..t, B s ^ 2) := by
    rw [hM0]; simp [M]
  have hi (s : ℝ) (hs : s ∈ Icc 0 T) : B s ^ 2 ≤ M s * D s :=
    (hinterp s hs).trans (mul_le_mul_of_nonneg_right (hM s hs) (hnonneg s hs).2)
  have hsm : C * M 0 < viscosity := hM0 ▸ hsmall
  have hd := inverseNorm_dissipation hcont hC hsm (fun s hs => (hnonneg s hs).2)
    hi hDint hBint he
  have hb := inverseNorm_squaredMass_budget hcont hC hsm
    (fun s hs => ⟨(hnonneg s hs).1.trans (hM s hs), (hnonneg s hs).2⟩) hi hDint hBint he
  rw [hM0] at hd hb
  intro t ht
  exact ⟨(add_le_add_left (hM t ht) _).trans (hd t ht), hb t ht⟩

/-- Convert the extended-real Fourier energy estimate to a finite inverse
mass and the small-data bounds on a compact existence interval. -/
theorem inverseNorm_budget_of_lintegral_energy {A : ℝ → ℝ≥0∞} {B D : ℝ → ℝ}
    {T viscosity C : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ viscosity) (hC : 0 ≤ C)
    (hinit : A 0 ≠ ⊤) (hsmall : C * (A 0).toReal < viscosity)
    (hB : ContinuousOn B (Icc 0 T)) (hD : ContinuousOn D (Icc 0 T))
    (hD₀ : ∀ t ∈ Icc 0 T, 0 ≤ D t)
    (hinterp : ∀ t ∈ Icc 0 T, A t ≠ ⊤ → B t ^ 2 ≤ (A t).toReal * D t)
    (henergy : ∀ t ∈ Icc 0 T,
      A t + ENNReal.ofReal viscosity * (∫⁻ s in Ioc 0 t, ENNReal.ofReal (D s)) ≤
      A 0 + ENNReal.ofReal C * (∫⁻ s in Ioc 0 t, (ENNReal.ofReal (B s)) ^ 2))
    (hB₀ : ∀ t ∈ Icc 0 T, 0 ≤ B t) :
    ∀ t ∈ Icc 0 T, A t ≠ ⊤ ∧
      (A t).toReal + (viscosity - C * (A 0).toReal) * (∫ s in 0..t, D s) ≤ (A 0).toReal ∧
      (∫ s in 0..t, B s ^ 2) ≤ (A 0).toReal ^ 2 / (viscosity - C * (A 0).toReal) := by
  have restrict {t : ℝ} (ht : t ∈ Icc 0 T) : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have timeInt {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) (t : ℝ) (ht : t ∈ Icc 0 T) :
      IntervalIntegrable g volume 0 t := (hg.mono (restrict ht)).intervalIntegrable
  have convertInt {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T))
      (h₀ : ∀ s ∈ Icc 0 T, 0 ≤ g s) (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫⁻ s in Ioc 0 t, ENNReal.ofReal (g s)) = ENNReal.ofReal (∫ s in 0..t, g s) := by
    rw [intervalIntegral.integral_of_le ht.1]
    apply (ofReal_integral_eq_lintegral_ofReal ((timeInt hg t ht).1) _).symm
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact h₀ s ⟨hs.1.le, hs.2.trans ht.2⟩
  have hraw (t : ℝ) (ht : t ∈ Icc 0 T) :
      A t + ENNReal.ofReal viscosity * ENNReal.ofReal (∫ s in 0..t, D s) ≤
      A 0 + ENNReal.ofReal C * ENNReal.ofReal (∫ s in 0..t, B s ^ 2) := by
    rw [← convertInt hD hD₀ t ht,
      ← convertInt (g := fun s => B s ^ 2) (hB.pow 2) (fun s _ => sq_nonneg (B s)) t ht]
    apply (henergy t ht).trans_eq
    congr 2
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (ENNReal.ofReal_pow (hB₀ s ⟨hs.1.le, hs.2.trans ht.2⟩) 2).symm
  have hfinite (t : ℝ) (ht : t ∈ Icc 0 T) : A t ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hinit, ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩) (le_self_add.trans (hraw t ht))
  have hre (t : ℝ) (ht : t ∈ Icc 0 T) := (ENNReal.toReal_le_toReal
    (ENNReal.add_ne_top.mpr ⟨hfinite t ht, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩)
    (ENNReal.add_ne_top.mpr ⟨hinit, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩)).mpr (hraw t ht)
  have he (t : ℝ) (ht : t ∈ Icc 0 T) :
      (A t).toReal + viscosity * (∫ s in 0..t, D s) ≤
      (A 0).toReal + C * (∫ s in 0..t, B s ^ 2) := by
    have d := intervalIntegral.integral_nonneg (μ := volume) ht.1
      (fun s hs => hD₀ s ⟨hs.1, hs.2.trans ht.2⟩)
    have b := intervalIntegral.integral_nonneg (μ := volume) ht.1 (fun s _ => sq_nonneg (B s))
    simpa only [ENNReal.toReal_add (hfinite t ht) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
      ENNReal.toReal_add hinit (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hν, ENNReal.toReal_ofReal hC,
      ENNReal.toReal_ofReal d, ENNReal.toReal_ofReal b] using hre t ht
  have bound := inverseNorm_budget_of_integrated_energy (A := fun s => (A s).toReal)
    hT hC hsmall (fun s hs => ⟨ENNReal.toReal_nonneg, hD₀ s hs⟩)
    (fun s hs => hinterp s hs (hfinite s hs)) (timeInt hD) (timeInt (hB.pow 2)) he
  exact fun t ht => ⟨hfinite t ht, bound t ht⟩

/-- Cauchy–Schwarz with reciprocal frequency weights. Counting measure
gives the lattice estimate and Lebesgue measure the Euclidean estimate. -/
theorem inverseNorm_interpolation_ae {F : Type*} [MeasurableSpace F] (μ : Measure F)
    {amplitude radius : F → ℝ} (ha : ∀ x, 0 ≤ amplitude x) (hr₀ : ∀ x, 0 ≤ radius x) (hr : ∀ᵐ x ∂μ, 0 < radius x)
    (hlow : AEStronglyMeasurable (fun x => Real.sqrt (amplitude x / radius x)) μ)
    (hhigh : AEStronglyMeasurable (fun x => Real.sqrt (amplitude x * radius x)) μ)
    (hlowInt : Integrable (fun x => amplitude x / radius x) μ)
    (hhighInt : Integrable (fun x => amplitude x * radius x) μ) :
    (∫ x, amplitude x ∂μ) ^ 2 ≤
      (∫ x, amplitude x / radius x ∂μ) * (∫ x, amplitude x * radius x ∂μ) := by
  let f := fun x => Real.sqrt (amplitude x / radius x)
  let g := fun x => Real.sqrt (amplitude x * radius x)
  have hf (x : F) : f x ^ 2 = amplitude x / radius x :=
    Real.sq_sqrt (div_nonneg (ha x) (hr₀ x))
  have hg (x : F) : g x ^ 2 = amplitude x * radius x :=
    Real.sq_sqrt (mul_nonneg (ha x) (hr₀ x))
  have hfg : (fun x => f x * g x) =ᵐ[μ] amplitude := by
    filter_upwards [hr] with x hx
    dsimp [f, g]
    rw [← Real.sqrt_mul (div_nonneg (ha x) (hr₀ x))]
    rw [show amplitude x / radius x * (amplitude x * radius x) = amplitude x ^ 2 by
      field_simp [ne_of_gt hx]]
    exact (Real.sqrt_sq (ha x))
  have hfLp : MemLp f 2 μ := (memLp_two_iff_integrable_sq (f := f) hlow).mpr (by simpa only [hf] using hlowInt)
  have hgLp : MemLp g 2 μ := (memLp_two_iff_integrable_sq (f := g) hhigh).mpr (by simpa only [hg] using hhighInt)
  have hc : (2 : ℝ).HolderConjugate 2 := by constructor <;> norm_num
  have hle := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (f := f) (g := g) hc
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg (amplitude x / radius x))
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg (amplitude x * radius x))
    (by simpa using hfLp) (by simpa using hgLp)
  have hsqrt : (∫ x, amplitude x ∂μ) ≤
      Real.sqrt (∫ x, amplitude x / radius x ∂μ) *
        Real.sqrt (∫ x, amplitude x * radius x ∂μ) := by
    rw [integral_congr_ae hfg] at hle
    simp only [Real.rpow_two] at hle
    simpa only [hf, hg, Real.sqrt_eq_rpow] using hle
  have hsq := pow_le_pow_left₀ (integral_nonneg ha) hsqrt 2
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun x => div_nonneg (ha x) (hr₀ x)),
    Real.sq_sqrt (integral_nonneg fun x => mul_nonneg (ha x) (hr₀ x))] at hsq
  exact hsq

/-- Pointwise positive radii satisfy the same interpolation bound. -/
theorem inverseNorm_interpolation {F : Type*} [MeasurableSpace F] (μ : Measure F)
    {amplitude radius : F → ℝ} (ha : ∀ x, 0 ≤ amplitude x) (hr : ∀ x, 0 < radius x)
    (hlow : AEStronglyMeasurable (fun x => Real.sqrt (amplitude x / radius x)) μ)
    (hhigh : AEStronglyMeasurable (fun x => Real.sqrt (amplitude x * radius x)) μ)
    (hlowInt : Integrable (fun x => amplitude x / radius x) μ)
    (hhighInt : Integrable (fun x => amplitude x * radius x) μ) :
    (∫ x, amplitude x ∂μ) ^ 2 ≤
      (∫ x, amplitude x / radius x ∂μ) * (∫ x, amplitude x * radius x ∂μ) :=
  inverseNorm_interpolation_ae μ ha (fun x => (hr x).le) (Filter.Eventually.of_forall hr)
    hlow hhigh hlowInt hhighInt

/-- A coefficient trajectory satisfying the forced heat ODE on the
interior obeys Duhamel's formula, with continuous endpoint traces. -/
theorem heatMode_duhamel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u forcing : ℝ → E} {q start finish : ℝ}
    (htime : start ≤ finish) (hu : ContinuousOn u (Icc start finish))
    (hf : ContinuousOn forcing (Icc start finish))
    (hode : ∀ τ ∈ Ioo start finish, HasDerivAt u (forcing τ - q • u τ) τ) :
    u finish = Real.exp (q * (start - finish)) • u start +
      ∫ τ in start..finish, Real.exp (q * (τ - finish)) • forcing τ := by
  let factor (τ : ℝ) := Real.exp (q * (τ - finish))
  have hfactor : Continuous factor := by dsimp [factor]; fun_prop
  have hderiv (τ : ℝ) (hτ : τ ∈ Ioo start finish) :
      HasDerivAt (fun t => factor t • u t) (factor τ • forcing τ) τ := by
    have hexp : HasDerivAt factor (q * factor τ) τ := by
      simpa [factor, mul_comm] using (((hasDerivAt_id τ).sub_const finish).const_mul q).exp
    have hh := hexp.smul (hode τ hτ)
    rw [smul_sub, smul_smul, mul_comm (factor τ) q, sub_add_cancel] at hh
    exact hh
  have hfi : IntervalIntegrable (fun τ => factor τ • forcing τ) volume start finish := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le htime]
    exact hfactor.continuousOn.smul hf
  have hint :
      (∫ τ in start..finish, factor τ • forcing τ) =
        factor finish • u finish - factor start • u start :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htime
      (hfactor.continuousOn.smul hu) hderiv hfi
  have hfinish : factor finish = 1 := by simp [factor]
  rw [hfinish, one_smul] at hint
  change u finish = factor start • u start + ∫ τ in start..finish, factor τ • forcing τ
  rw [hint]
  abel

/-- The coefficient Duhamel formula bounds the final amplitude by
the heat-damped initial amplitude and the nonnegative forcing response. -/
theorem heatMode_duhamel_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u forcing : ℝ → E} {q start finish : ℝ}
    (htime : start ≤ finish) (hu : ContinuousOn u (Icc start finish))
    (hf : ContinuousOn forcing (Icc start finish))
    (hode : ∀ τ ∈ Ioo start finish, HasDerivAt u (forcing τ - q • u τ) τ) :
    ‖u finish‖ ≤ Real.exp (q * (start - finish)) * ‖u start‖ +
      ∫ τ in start..finish, Real.exp (q * (τ - finish)) * ‖forcing τ‖ := by
  let response (τ : ℝ) := Real.exp (q * (τ - finish))
  rw [heatMode_duhamel htime hu hf hode]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  · have hh := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun τ => response τ • forcing τ) htime
    simpa only [response, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] using hh

/-- The dissipated fraction of a heat mode plus its final-time fraction
is one, including a forcing contribution started at any intermediate time. -/
theorem heatMode_remaining_add_dissipated (q start finish : ℝ) :
    Real.exp (q * (start - finish)) +
      q * (∫ τ in start..finish, Real.exp (q * (τ - finish))) = 1 := by
  have derivative (τ : ℝ) :
      HasDerivAt (fun x => Real.exp (q * (x - finish)))
        (q * Real.exp (q * (τ - finish))) τ := by
    simpa [mul_comm] using (((hasDerivAt_id τ).sub_const finish).const_mul q).exp
  have hintegral :
      (∫ τ in start..finish, q * Real.exp (q * (τ - finish))) =
        Real.exp (q * (finish - finish)) - Real.exp (q * (start - finish)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ => derivative τ)
      ((show Continuous (fun τ => q * Real.exp (q * (τ - finish))) by fun_prop).intervalIntegrable _ _)
  rw [← intervalIntegral.integral_const_mul, hintegral]
  simp

/-- The heat-mode balance in nonnegative Lebesgue integral form, ready
for Tonelli's theorem. -/
theorem heatMode_lintegral_balance {q start finish : ℝ} (hq : 0 ≤ q)
    (htime : start ≤ finish) :
    ENNReal.ofReal (Real.exp (q * (start - finish))) +
      ENNReal.ofReal q *
        (∫⁻ τ in Ioc start finish, ENNReal.ofReal (Real.exp (q * (start - τ)))) = 1 := by
  let kernel := fun τ : ℝ => Real.exp (q * (start - τ))
  have hk : Continuous kernel := by dsimp [kernel]; fun_prop
  have hint : Integrable kernel (volume.restrict (Ioc start finish)) :=
    (hk.intervalIntegrable start finish).1
  have hnonneg : ∀ τ, 0 ≤ kernel τ := fun _ => (Real.exp_pos _).le
  have hmass : 0 ≤ ∫ τ in Ioc start finish, kernel τ := integral_nonneg hnonneg
  have hreflect : (∫ τ in start..finish, kernel τ) =
      ∫ τ in start..finish, Real.exp (q * (τ - finish)) := by
    change (∫ τ in start..finish, (fun x => Real.exp (q * x)) (start - τ)) =
      ∫ τ in start..finish, (fun x => Real.exp (q * x)) (τ - finish)
    rw [intervalIntegral.integral_comp_sub_left (f := fun x => Real.exp (q * x)),
      intervalIntegral.integral_comp_sub_right (f := fun x => Real.exp (q * x)),
      sub_self, sub_self]
  have hbalance : kernel finish + q * (∫ τ in Ioc start finish, kernel τ) = 1 := by
    rw [← intervalIntegral.integral_of_le htime, hreflect]
    exact heatMode_remaining_add_dissipated q start finish
  have hlin : ENNReal.ofReal (∫ τ in Ioc start finish, kernel τ) =
      ∫⁻ τ in Ioc start finish, ENNReal.ofReal (kernel τ) :=
    ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnonneg)
  change ENNReal.ofReal (kernel finish) + ENNReal.ofReal q *
    (∫⁻ τ in Ioc start finish, ENNReal.ofReal (kernel τ)) = 1
  rw [← hlin, ← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_add (hnonneg _) (mul_nonneg hq hmass),
    hbalance, ENNReal.ofReal_one]

/-- Tonelli on the time triangle: a forcing contribution at time r
is integrated only over later dissipation times τ. The outer measure
can already be restricted to the lifespan interval. -/
theorem forcingTimeTriangle (time : Measure ℝ) [SFinite time]
    (kernel : ℝ × ℝ → ℝ≥0∞) (hkernel : Measurable kernel) :
    (∫⁻ τ, ∫⁻ r in Iio τ, kernel (τ, r) ∂time ∂time) =
      ∫⁻ r, ∫⁻ τ in Ioi r, kernel (τ, r) ∂time ∂time := by
  let triangle : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have htriangle : MeasurableSet triangle := measurableSet_lt measurable_snd measurable_fst
  let integrand := triangle.indicator kernel
  have hi : Measurable integrand := hkernel.indicator htriangle
  calc
    (∫⁻ τ, ∫⁻ r in Iio τ, kernel (τ, r) ∂time ∂time) =
        ∫⁻ τ, ∫⁻ r, integrand (τ, r) ∂time ∂time := by
      apply lintegral_congr
      intro τ
      rw [← lintegral_indicator measurableSet_Iio]
      apply lintegral_congr
      intro r
      simp [integrand, triangle, Set.indicator_apply]
    _ = ∫⁻ r, ∫⁻ τ, integrand (τ, r) ∂time ∂time :=
      lintegral_lintegral_swap hi.aemeasurable
    _ = ∫⁻ r, ∫⁻ τ in Ioi r, kernel (τ, r) ∂time ∂time := by
      apply lintegral_congr
      intro r
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro τ
      simp [integrand, triangle, Set.indicator_apply]

/-- Final heat response plus integrated dissipation accounts for the
entire nonnegative forcing of one frequency. -/
theorem forcing_heat_balance {q start finish : ℝ} (hq : 0 ≤ q)
    (forcing : ℝ → ℝ≥0∞) (hf : Measurable forcing) :
    (∫⁻ r in Ioc start finish, ENNReal.ofReal (Real.exp (q * (r - finish))) * forcing r) +
      (∫⁻ τ in Ioc start finish, ∫⁻ r in Iio τ,
        ENNReal.ofReal q * ENNReal.ofReal (Real.exp (q * (r - τ))) * forcing r
          ∂(volume.restrict (Ioc start finish))) =
          ∫⁻ r in Ioc start finish, forcing r := by
  let time := volume.restrict (Ioc start finish)
  let response (τ r : ℝ) := ENNReal.ofReal (Real.exp (q * (r - τ)))
  let kernel (p : ℝ × ℝ) := ENNReal.ofReal q * response p.1 p.2 * forcing p.2
  have hk : Measurable kernel := by
    exact (measurable_const.mul (show Measurable (fun p : ℝ × ℝ => response p.1 p.2) by
      dsimp [response]; fun_prop)).mul (hf.comp measurable_snd)
  change (∫⁻ r, response finish r * forcing r ∂time) +
    (∫⁻ τ, ∫⁻ r in Iio τ, kernel (τ, r) ∂time ∂time) = ∫⁻ r, forcing r ∂time
  rw [forcingTimeTriangle time kernel hk]
  have hfinal : Measurable (fun r => response finish r * forcing r) := by
    exact (show Measurable (response finish) by dsimp [response]; fun_prop).mul hf
  rw [← lintegral_add_left hfinal]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc start finish) measurableSet_Ioc]
    with r hr
  have hsets : Ioi r ∩ Ioc start finish = Ioc r finish := by
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.2.2⟩,
      fun hx => ⟨hx.1, hr.1.trans hx.1, hx.2⟩⟩
  have hrestrict : time.restrict (Ioi r) = volume.restrict (Ioc r finish) := by
    rw [Measure.restrict_restrict measurableSet_Ioi, hsets]
  have hresponse : Measurable (fun τ => response τ r) := by dsimp [response]; fun_prop
  have hbalance : response finish r + ENNReal.ofReal q *
      (∫⁻ τ in Ioc r finish, response τ r) = 1 := by
    simpa only [response] using
      heatMode_lintegral_balance hq hr.2
  rw [hrestrict]
  simp only [kernel]
  have hfactor :
      (∫⁻ τ in Ioc r finish, ENNReal.ofReal q * response τ r * forcing r) =
        (ENNReal.ofReal q * (∫⁻ τ in Ioc r finish, response τ r)) * forcing r :=
    (lintegral_mul_const (forcing r) (show Measurable (fun τ =>
        ENNReal.ofReal q * response τ r) from measurable_const.mul hresponse)).trans
      (congrArg (· * forcing r) (lintegral_const_mul _ hresponse))
  rw [hfactor, ← add_mul, hbalance, one_mul]

/-- A nonnegative Duhamel majorant gives final amplitude plus
dissipation bounded by initial amplitude plus accumulated forcing. -/
theorem heatMode_dissipation_le_ae {q start finish : ℝ} (hq : 0 ≤ q)
    (htime : start ≤ finish) (initial : ℝ≥0∞) (u forcing : ℝ → ℝ≥0∞)
    (hf : Measurable forcing)
    (hfinish : u finish ≤
      ENNReal.ofReal (Real.exp (q * (start - finish))) * initial +
        ∫⁻ r in Ioc start finish, ENNReal.ofReal (Real.exp (q * (r - finish))) * forcing r)
    (hdom : ∀ᵐ τ ∂(volume.restrict (Ioc start finish)), u τ ≤
      ENNReal.ofReal (Real.exp (q * (start - τ))) * initial +
        ∫⁻ r in Ioc start τ, ENNReal.ofReal (Real.exp (q * (r - τ))) * forcing r) :
    u finish + (∫⁻ τ in Ioc start finish, ENNReal.ofReal q * u τ) ≤
      initial + ∫⁻ r in Ioc start finish, forcing r := by
  let time := volume.restrict (Ioc start finish)
  let rate := ENNReal.ofReal q
  let response (τ r : ℝ) := ENNReal.ofReal (Real.exp (q * (r - τ)))
  let heat (τ : ℝ) := response τ start * initial
  let load (τ : ℝ) := ∫⁻ r in Ioc start τ, response τ r * forcing r
  let kernel (τ r : ℝ) := rate * response τ r * forcing r
  have hheat : Measurable (fun τ => rate * heat τ) := by
    exact measurable_const.mul ((show Measurable (fun τ => response τ start) by
      dsimp [response]; fun_prop).mul_const _)
  have hI : heat finish + (∫⁻ τ, rate * heat τ ∂time) = initial := by
    have hresponse : Measurable (fun τ => response τ start) := by dsimp [response]; fun_prop
    have hscaled : Measurable (fun τ => rate * response τ start) :=
      measurable_const.mul hresponse
    have hfactor :
        (∫⁻ τ, rate * heat τ ∂time) =
          (rate * (∫⁻ τ, response τ start ∂time)) * initial := by
      simp only [heat, ← mul_assoc]
      exact (lintegral_mul_const initial hscaled).trans
        (congrArg (· * initial) (lintegral_const_mul rate hresponse))
    rw [hfactor]
    change response finish start * initial + _ = _
    rw [← add_mul]
    exact (congrArg (· * initial) (heatMode_lintegral_balance hq htime)).trans (one_mul _)
  have hF : load finish + (∫⁻ τ, rate * load τ ∂time) = ∫⁻ r, forcing r ∂time := by
    have hchange : (∫⁻ τ, rate * load τ ∂time) =
        ∫⁻ τ, ∫⁻ r in Iio τ, kernel τ r ∂time ∂time := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc start finish) measurableSet_Ioc]
        with τ hτ
      have hset : Iio τ ∩ Ioc start finish = Ioo start τ := by
        ext r
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans hτ.2⟩⟩
      have hrestrict : time.restrict (Iio τ) = volume.restrict (Ioc start τ) := by
        rw [Measure.restrict_restrict measurableSet_Iio, hset]
        exact Measure.restrict_congr_set Ioo_ae_eq_Ioc
      rw [hrestrict]
      have hmeas : Measurable (fun r => response τ r * forcing r) :=
        (show Measurable (response τ) by dsimp [response]; fun_prop).mul hf
      have hh := lintegral_const_mul (μ := volume.restrict (Ioc start τ)) rate hmeas
      simpa only [load, kernel, mul_assoc] using hh.symm
    rw [hchange]
    exact forcing_heat_balance hq forcing hf
  have hD : (∫⁻ τ, rate * u τ ∂time) ≤
      (∫⁻ τ, rate * heat τ ∂time) + (∫⁻ τ, rate * load τ ∂time) := by
    rw [← lintegral_add_left hheat]
    apply lintegral_mono_ae
    filter_upwards [hdom] with τ hh
    rw [← mul_add]
    gcongr
  change u finish + (∫⁻ τ, rate * u τ ∂time) ≤ initial + ∫⁻ r, forcing r ∂time
  calc
    _ ≤ (heat finish + load finish) +
        ((∫⁻ τ, rate * heat τ ∂time) + (∫⁻ τ, rate * load τ ∂time)) :=
      add_le_add hfinish hD
    _ = _ := by
      rw [← hI, ← hF]
      ac_rfl

theorem heatMode_dissipation_le {q start finish : ℝ} (hq : 0 ≤ q)
    (htime : start ≤ finish) (initial : ℝ≥0∞) (u forcing : ℝ → ℝ≥0∞)
    (hf : Measurable forcing)
    (hdom : ∀ τ ∈ Icc start finish, u τ ≤
      ENNReal.ofReal (Real.exp (q * (start - τ))) * initial +
        ∫⁻ r in Ioc start τ, ENNReal.ofReal (Real.exp (q * (r - τ))) * forcing r) :
    u finish + (∫⁻ τ in Ioc start finish, ENNReal.ofReal q * u τ) ≤
      initial + ∫⁻ r in Ioc start finish, forcing r := by
  apply heatMode_dissipation_le_ae hq htime initial u forcing hf (hdom finish ⟨htime, le_rfl⟩)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hdom t (Ioc_subset_Icc_self ht)

/-- The dissipative estimate for the actual norm of a forced
coefficient trajectory, obtained directly from its heat ODE. -/
theorem heatMode_dissipation_of_ode {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {u forcing : ℝ → E} {q start finish : ℝ}
    (hq : 0 ≤ q) (htime : start ≤ finish)
    (hu : ContinuousOn u (Icc start finish))
    (hf : ContinuousOn forcing (Icc start finish)) (hm : Measurable forcing)
    (hode : ∀ τ ∈ Ioo start finish, HasDerivAt u (forcing τ - q • u τ) τ) :
    ENNReal.ofReal ‖u finish‖ +
      (∫⁻ τ in Ioc start finish, ENNReal.ofReal q * ENNReal.ofReal ‖u τ‖) ≤
      ENNReal.ofReal ‖u start‖ + ∫⁻ r in Ioc start finish, ENNReal.ofReal ‖forcing r‖ := by
  apply heatMode_dissipation_le hq htime _ _ _ hm.norm.ennreal_ofReal
  intro τ hτ
  have hsub : Icc start τ ⊆ Icc start finish := fun _ h => ⟨h.1, h.2.trans hτ.2⟩
  have hsub' : Ioo start τ ⊆ Ioo start finish := fun _ h => ⟨h.1, h.2.trans_le hτ.2⟩
  have hnorm := heatMode_duhamel_norm_le hτ.1 (hu.mono hsub) (hf.mono hsub)
    (fun s hs => hode s (hsub' hs))
  let response (r : ℝ) : ℝ := Real.exp (q * (r - τ)) * ‖forcing r‖
  have hresp : ContinuousOn response (Icc start τ) :=
    (show Continuous (fun r : ℝ => Real.exp (q * (r - τ))) by fun_prop).continuousOn.mul
      (hf.mono hsub).norm
  have hpos (r : ℝ) : 0 ≤ response r := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hint : Integrable response (volume.restrict (Ioc start τ)) := by
    have hh : IntervalIntegrable response volume start τ :=
      ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hτ.1])
    exact hh.1
  have hconvert : ENNReal.ofReal (∫ r in start..τ, response r) =
      ∫⁻ r in Ioc start τ, ENNReal.ofReal (Real.exp (q * (r - τ))) * ENNReal.ofReal ‖forcing r‖ := by
    rw [intervalIntegral.integral_of_le hτ.1,
      ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hpos)]
    exact lintegral_congr fun r => ENNReal.ofReal_mul (Real.exp_pos _).le
  have hnonneg : 0 ≤ ∫ r in start..τ, response r :=
    intervalIntegral.integral_nonneg_of_forall hτ.1 hpos
  have hh := ENNReal.ofReal_le_ofReal hnorm
  rw [ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hnonneg,
    ENNReal.ofReal_mul (Real.exp_pos _).le, hconvert] at hh
  exact hh

/-- Integrating the heat-mode estimate against the inverse frequency
weight yields the total inverse norm and first-order dissipation. -/
theorem inverseNorm_integrated_dissipation_ae {F : Type*} [MeasurableSpace F]
    (μ : Measure F) [SFinite μ] (time : Measure ℝ) [SFinite time]
    (ν : ℝ≥0∞) {radius : F → ℝ≥0∞} (hr : Measurable radius) (hfinite : ∀ x, radius x ≠ ⊤)
    (amplitude forcing : ℝ × F → ℝ≥0∞)
    (ha : Measurable amplitude) (hf : Measurable forcing) (start finish : ℝ)
    (hmode : ∀ᵐ x ∂μ, amplitude (finish, x) +
        (∫⁻ t, (ν * radius x ^ 2) * amplitude (t, x) ∂time) ≤
          amplitude (start, x) + ∫⁻ t, forcing (t, x) ∂time) :
    (∫⁻ x, amplitude (finish, x) / radius x ∂μ) +
        (∫⁻ t, ∫⁻ x, ν * (radius x * amplitude (t, x)) ∂μ ∂time) ≤
      (∫⁻ x, amplitude (start, x) / radius x ∂μ) +
        (∫⁻ t, ∫⁻ x, forcing (t, x) / radius x ∂μ ∂time) := by
  let D (t : ℝ) (x : F) := ν * (radius x * amplitude (t, x))
  let N (t : ℝ) (x : F) := forcing (t, x) / radius x
  have hD : Measurable (Function.uncurry D) :=
    measurable_const.mul ((hr.comp measurable_snd).mul ha)
  have hN : Measurable (Function.uncurry N) := hf.div (hr.comp measurable_snd)
  have hendpoint (t : ℝ) : Measurable (fun x => amplitude (t, x) / radius x) :=
    (ha.comp (measurable_const.prodMk measurable_id)).div hr
  change (∫⁻ x, amplitude (finish, x) / radius x ∂μ) +
        (∫⁻ t, ∫⁻ x, D t x ∂μ ∂time) ≤
      (∫⁻ x, amplitude (start, x) / radius x ∂μ) +
        (∫⁻ t, ∫⁻ x, N t x ∂μ ∂time)
  rw [lintegral_lintegral_swap hD.aemeasurable, lintegral_lintegral_swap hN.aemeasurable,
    ← lintegral_add_left (hendpoint finish), ← lintegral_add_left (hendpoint start)]
  apply lintegral_mono_ae
  filter_upwards [hmode] with x hx
  have hsliceA : Measurable (fun t => (ν * radius x ^ 2) * amplitude (t, x)) :=
    measurable_const.mul (ha.comp (measurable_id.prodMk measurable_const))
  have hsliceF : Measurable (fun t => forcing (t, x)) :=
    hf.comp (measurable_id.prodMk measurable_const)
  have heqD :
      (radius x)⁻¹ * (∫⁻ t, (ν * radius x ^ 2) * amplitude (t, x) ∂time) =
        ∫⁻ t, D t x ∂time := by
    rw [← lintegral_const_mul _ hsliceA]
    apply lintegral_congr
    intro t
    by_cases hz : radius x = 0
    · simp [D, hz]
    · have hcancel := ENNReal.inv_mul_cancel hz (hfinite x)
      calc
        _ = ((radius x)⁻¹ * radius x) * (ν * (radius x * amplitude (t, x))) := by
          rw [pow_two]
          ac_rfl
        _ = _ := by rw [hcancel, one_mul]
  have heqN : (radius x)⁻¹ * (∫⁻ t, forcing (t, x) ∂time) = ∫⁻ t, N t x ∂time := by
    rw [← lintegral_const_mul _ hsliceF]
    apply lintegral_congr
    intro t
    simp [N, div_eq_mul_inv, mul_comm]
  have hscaled :
      (radius x)⁻¹ * (amplitude (finish, x) +
        (∫⁻ t, (ν * radius x ^ 2) * amplitude (t, x) ∂time)) ≤
      (radius x)⁻¹ * (amplitude (start, x) + ∫⁻ t, forcing (t, x) ∂time) := by
    exact mul_le_mul_of_nonneg_left hx bot_le
  rw [mul_add, mul_add, heqD, heqN] at hscaled
  simpa only [div_eq_mul_inv, mul_comm ((radius x)⁻¹)] using hscaled

theorem inverseNorm_integrated_dissipation {F : Type*} [MeasurableSpace F]
    (μ : Measure F) [SFinite μ] (time : Measure ℝ) [SFinite time]
    (ν : ℝ≥0∞) {radius : F → ℝ≥0∞} (hr : Measurable radius) (hfinite : ∀ x, radius x ≠ ⊤)
    (amplitude forcing : ℝ × F → ℝ≥0∞)
    (ha : Measurable amplitude) (hf : Measurable forcing) (start finish : ℝ)
    (hmode : ∀ x, amplitude (finish, x) +
        (∫⁻ t, (ν * radius x ^ 2) * amplitude (t, x) ∂time) ≤
          amplitude (start, x) + ∫⁻ t, forcing (t, x) ∂time) :
    (∫⁻ x, amplitude (finish, x) / radius x ∂μ) +
        (∫⁻ t, ∫⁻ x, ν * (radius x * amplitude (t, x)) ∂μ ∂time) ≤
      (∫⁻ x, amplitude (start, x) / radius x ∂μ) +
        (∫⁻ t, ∫⁻ x, forcing (t, x) / radius x ∂μ ∂time) :=
  inverseNorm_integrated_dissipation_ae μ time ν hr hfinite amplitude forcing ha hf start finish
    (Filter.Eventually.of_forall hmode)

/-- The nonnegative convolution has the product of the two L¹ masses
for any translation-invariant frequency measure. -/
theorem convolution_mass {F : Type*} [MeasurableSpace F] [AddGroup F]
    [MeasurableAdd₂ F] [MeasurableNeg F] (μ : Measure F)
    [SFinite μ] [μ.IsAddRightInvariant] {f g : F → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, ∫⁻ y, f y * g (x - y) ∂μ ∂μ) =
      (∫⁻ x, f x ∂μ) * (∫⁻ x, g x ∂μ) := by
  have hjoint : Measurable (fun p : F × F => f p.2 * g (p.1 - p.2)) :=
    (hf.comp measurable_snd).mul (hg.comp (measurable_fst.sub measurable_snd))
  calc
    (∫⁻ x, ∫⁻ y, f y * g (x - y) ∂μ ∂μ) =
      ∫⁻ y, ∫⁻ x, f y * g (x - y) ∂μ ∂μ :=
      lintegral_lintegral_swap hjoint.aemeasurable
    _ = ∫⁻ y, f y * (∫⁻ x, g x ∂μ) ∂μ := by
      apply lintegral_congr
      intro y
      have hy := measurePreserving_sub_right μ y
      exact (lintegral_const_mul (f y) (hg.comp hy.measurable)).trans
        (congrArg (f y * ·) (hy.lintegral_comp hg))
    _ = (∫⁻ x, f x ∂μ) * (∫⁻ x, g x ∂μ) :=
      lintegral_mul_const _ hf

private theorem sqrtENNReal_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = x := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-- Young's L¹–L² convolution bound in nonnegative integral form.
It works for both frequency measures and requires no finite-mass
assumptions until the final bound is applied. -/
theorem convolution_square_mass_le {F : Type*} [MeasurableSpace F] [AddGroup F]
    [MeasurableAdd₂ F] [MeasurableNeg F] (μ : Measure F)
    [SFinite μ] [μ.IsAddRightInvariant] {f g : F → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, (∫⁻ y, f y * g (x - y) ∂μ) ^ 2 ∂μ) ≤
      (∫⁻ x, f x ∂μ) ^ 2 * (∫⁻ x, g x ^ 2 ∂μ) := by
  have hc : (2 : ℝ).HolderConjugate 2 := by constructor <;> norm_num
  have hpoint (x : F) : (∫⁻ y, f y * g (x - y) ∂μ) ^ 2 ≤
      (∫⁻ y, f y ∂μ) * (∫⁻ y, f y * g (x - y) ^ 2 ∂μ) := by
    let a (y : F) := f y ^ (1 / 2 : ℝ)
    let b (y : F) := a y * g (x - y)
    have ha : Measurable a := ENNReal.continuous_rpow_const.measurable.comp hf
    have hb : Measurable b := ha.mul (hg.comp (measurable_const.sub measurable_id))
    have ha_sq (y : F) : a y ^ (2 : ℕ) = f y := sqrtENNReal_sq _
    have hb_sq (y : F) : b y ^ (2 : ℕ) = f y * g (x - y) ^ 2 := by
      change (a y * g (x - y)) ^ (2 : ℕ) = _
      rw [mul_pow, ha_sq]
    have hab (y : F) : (a * b) y = f y * g (x - y) := by
      change a y * (a y * g (x - y)) = _
      rw [← mul_assoc, ← pow_two, ha_sq]
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc ha.aemeasurable hb.aemeasurable
    simp only [hab, ENNReal.rpow_two, ha_sq, hb_sq] at h
    have hsq := pow_le_pow_left' h 2
    simpa only [mul_pow, sqrtENNReal_sq] using hsq
  have hjoint : Measurable (fun p : F × F => f p.2 * (g (p.1 - p.2)) ^ (2 : ℕ)) :=
    (hf.comp measurable_snd).mul ((hg.comp (measurable_fst.sub measurable_snd)).pow_const _)
  calc
    (∫⁻ x, (∫⁻ y, f y * g (x - y) ∂μ) ^ 2 ∂μ) ≤
        ∫⁻ x, (∫⁻ y, f y ∂μ) * (∫⁻ y, f y * g (x - y) ^ 2 ∂μ) ∂μ :=
      lintegral_mono hpoint
    _ = (∫⁻ x, f x ∂μ) ^ 2 * (∫⁻ x, g x ^ 2 ∂μ) := by
      rw [lintegral_const_mul _ (Measurable.lintegral_prod_right' hjoint)]
      have hm := convolution_mass μ hf (hg.pow_const (2 : ℕ))
      rw [hm, ← mul_assoc, ← pow_two]

/-- An output-radius factor in the projected forcing cancels the inverse
weight. The zero mode contributes zero under the same pointwise bound. -/
theorem inverseNorm_forcing_bound {F : Type*} [MeasurableSpace F] [AddGroup F]
    [MeasurableAdd₂ F] [MeasurableNeg F] (μ : Measure F)
    [SFinite μ] [μ.IsAddRightInvariant] {amplitude radius forcing : F → ℝ≥0∞}
    (ha : Measurable amplitude) (hr : ∀ x, radius x ≠ ⊤) (C : ℝ≥0∞)
    (hpoint : ∀ x, forcing x ≤
      (C * ∫⁻ y, amplitude y * amplitude (x - y) ∂μ) * radius x) :
    (∫⁻ x, forcing x / radius x ∂μ) ≤ C * (∫⁻ x, amplitude x ∂μ) ^ 2 := by
  let conv (x : F) := ∫⁻ y, amplitude y * amplitude (x - y) ∂μ
  have hc : Measurable conv := by
    exact Measurable.lintegral_prod_right'
      ((ha.comp measurable_snd).mul (ha.comp (measurable_fst.sub measurable_snd)))
  calc
    (∫⁻ x, forcing x / radius x ∂μ) ≤ ∫⁻ x, C * conv x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hz : radius x = 0
      · have hfzero : forcing x = 0 := le_antisymm (by simpa [hz] using hpoint x) bot_le
        simp [hz, hfzero]
      · exact (ENNReal.div_le_iff hz (hr x)).mpr (hpoint x)
    _ = C * (∫⁻ x, amplitude x ∂μ) ^ 2 := by
      rw [lintegral_const_mul _ hc]
      dsimp [conv]
      rw [convolution_mass μ ha ha, pow_two]

/-- The frequency-integrated heat inequality and the projected
convolution estimate give the inverse-norm energy inequality. -/
theorem inverseNorm_energy_of_convolution {F : Type*} [MeasurableSpace F] [AddGroup F]
    [MeasurableAdd₂ F] [MeasurableNeg F] (μ : Measure F)
    [SFinite μ] [μ.IsAddRightInvariant] (time : Measure ℝ) [SFinite time]
    (ν C : ℝ≥0∞) {radius : F → ℝ≥0∞}
    (hr : Measurable radius) (hfinite : ∀ x, radius x ≠ ⊤)
    (amplitude forcing : ℝ × F → ℝ≥0∞)
    (ha : Measurable amplitude) (hf : Measurable forcing) (start finish : ℝ)
    (hmode : ∀ x, amplitude (finish, x) +
        (∫⁻ t, (ν * radius x ^ 2) * amplitude (t, x) ∂time) ≤
          amplitude (start, x) + ∫⁻ t, forcing (t, x) ∂time)
    (hprojected : ∀ t x, forcing (t, x) ≤
      (C * ∫⁻ y, amplitude (t, y) * amplitude (t, x - y) ∂μ) * radius x) :
    (∫⁻ x, amplitude (finish, x) / radius x ∂μ) +
        ν * (∫⁻ t, ∫⁻ x, radius x * amplitude (t, x) ∂μ ∂time) ≤
      (∫⁻ x, amplitude (start, x) / radius x ∂μ) +
        C * (∫⁻ t, (∫⁻ x, amplitude (t, x) ∂μ) ^ 2 ∂time) := by
  let D (t : ℝ) := ∫⁻ x, radius x * amplitude (t, x) ∂μ
  let Q (t : ℝ) := (∫⁻ x, amplitude (t, x) ∂μ) ^ (2 : ℕ)
  have hD : Measurable D :=
    Measurable.lintegral_prod_right' ((hr.comp measurable_snd).mul ha)
  have hQ : Measurable Q := (Measurable.lintegral_prod_right' ha).pow_const _
  have hforce :
      (∫⁻ t, ∫⁻ x, forcing (t, x) / radius x ∂μ ∂time) ≤ C * ∫⁻ t, Q t ∂time := by
    rw [← lintegral_const_mul C hQ]
    apply lintegral_mono
    intro t
    exact inverseNorm_forcing_bound μ
      (ha.comp (measurable_const.prodMk measurable_id)) hfinite C (hprojected t)
  have hheat := inverseNorm_integrated_dissipation μ time ν hr hfinite
    amplitude forcing ha hf start finish hmode
  have hpull : (∫⁻ t, ∫⁻ x, ν * (radius x * amplitude (t, x)) ∂μ ∂time) =
      ν * ∫⁻ t, D t ∂time := by
    rw [← lintegral_const_mul ν hD]
    apply lintegral_congr
    intro t
    exact lintegral_const_mul ν (hr.mul (ha.comp (measurable_const.prodMk measurable_id)))
  rw [hpull] at hheat
  exact hheat.trans (add_le_add_right hforce _)

/-- The nonnegative inverse-norm energy estimate follows directly
from the heat ODE on each Fourier coefficient and the projected
convolution estimate, with the time interval fixed consistently. -/
theorem inverseNorm_energy_of_fourier_ode {F E : Type*}
    [MeasurableSpace F] [AddGroup F] [MeasurableAdd₂ F] [MeasurableNeg F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure F) [SFinite μ] [μ.IsAddRightInvariant]
    {start finish ν : ℝ} (htime : start ≤ finish) (hν : 0 ≤ ν)
    (C : ℝ≥0∞) {radius : F → ℝ} (hr : Measurable radius) (hr0 : ∀ x, 0 ≤ radius x)
    (u forcing : ℝ × F → E) (hu : Measurable u) (hf : Measurable forcing)
    (huc : ∀ x, ContinuousOn (fun t => u (t, x)) (Icc start finish))
    (hfc : ∀ x, ContinuousOn (fun t => forcing (t, x)) (Icc start finish))
    (hode : ∀ x, ∀ t ∈ Ioo start finish,
      HasDerivAt (fun τ => u (τ, x)) (forcing (t, x) - (ν * radius x ^ 2) • u (t, x)) t)
    (hprojected : ∀ t x, ENNReal.ofReal ‖forcing (t, x)‖ ≤
      (C * ∫⁻ y, ENNReal.ofReal ‖u (t, y)‖ * ENNReal.ofReal ‖u (t, x - y)‖ ∂μ) *
        ENNReal.ofReal (radius x)) :
    (∫⁻ x, ENNReal.ofReal ‖u (finish, x)‖ / ENNReal.ofReal (radius x) ∂μ) +
        ENNReal.ofReal ν * (∫⁻ t in Ioc start finish,
          ∫⁻ x, ENNReal.ofReal (radius x) * ENNReal.ofReal ‖u (t, x)‖ ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal ‖u (start, x)‖ / ENNReal.ofReal (radius x) ∂μ) +
        C * (∫⁻ t in Ioc start finish, (∫⁻ x, ENNReal.ofReal ‖u (t, x)‖ ∂μ) ^ 2) := by
  refine inverseNorm_energy_of_convolution μ (volume.restrict (Ioc start finish))
    (ENNReal.ofReal ν) C hr.ennreal_ofReal (fun _ => ENNReal.ofReal_ne_top)
    (fun p => ENNReal.ofReal ‖u p‖) (fun p => ENNReal.ofReal ‖forcing p‖)
    hu.norm.ennreal_ofReal hf.norm.ennreal_ofReal start finish ?_ hprojected
  intro x
  have hm : Measurable (fun t => forcing (t, x)) :=
    hf.comp (measurable_id.prodMk measurable_const)
  have hh := heatMode_dissipation_of_ode (mul_nonneg hν (sq_nonneg (radius x))) htime
    (huc x) (hfc x) hm (hode x)
  simpa only [ENNReal.ofReal_mul hν, ENNReal.ofReal_pow (hr0 x)] using hh

/-- Square-integrable Fourier amplitudes give an integrable product
at each output frequency. Reflection and translation preserve the
frequency measure. -/
theorem integrable_convolutionAmplitude {F E : Type*} [MeasurableSpace F]
    [AddGroup F] [MeasurableAdd₂ F] [MeasurableNeg F] [NormedAddCommGroup E]
    (μ : Measure F) [μ.IsNegInvariant] [μ.IsAddLeftInvariant]
    {f g : F → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (ξ : F) :
    Integrable (fun y => ‖f y‖ * ‖g (ξ - y)‖) μ := by
  have hshift := hg.comp_measurePreserving (μ.measurePreserving_sub_left ξ)
  exact hf.norm.integrable_mul hshift.norm

theorem integrable_torus_convolutionAmplitude {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] {f g : (Fin d → ℤ) → E}
    (hf : MemLp f 2 Measure.count) (hg : MemLp g 2 Measure.count) (ξ : Fin d → ℤ) :
    Integrable (fun y => ‖f y‖ * ‖g (ξ - y)‖) Measure.count :=
  integrable_convolutionAmplitude Measure.count hf hg ξ

theorem integrable_euclidean_convolutionAmplitude {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] {f g : (Fin d → ℝ) → E}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (ξ : Fin d → ℝ) :
    Integrable (fun y => ‖f y‖ * ‖g (ξ - y)‖) volume :=
  integrable_convolutionAmplitude volume hf hg ξ

/-- The orthogonal projection of a Fourier divergence convolution costs
at most one output-frequency norm. Taking the subspace perpendicular
to the output frequency gives the Leray multiplier. -/
theorem norm_projectedDivergence {F E 𝕜 : Type*} [MeasurableSpace F]
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedSpace ℝ E]
    (μ : Measure F) (K : Submodule 𝕜 E) [K.HasOrthogonalProjection]
    (frequency : E) (left right : F → E)
    (hprod : Integrable (fun y => ‖left y‖ * ‖right y‖) μ) :
    ‖K.orthogonalProjectionOnto (∫ y, inner 𝕜 frequency (left y) • right y ∂μ)‖ ≤
      ‖frequency‖ * (∫ y, ‖left y‖ * ‖right y‖ ∂μ) := by
  let integrand := fun y => inner 𝕜 frequency (left y) • right y
  calc
    ‖K.orthogonalProjectionOnto (∫ y, integrand y ∂μ)‖ ≤ ‖∫ y, integrand y ∂μ‖ :=
      K.norm_orthogonalProjectionOnto_apply_le _
    _ ≤ ∫ y, ‖integrand y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖frequency‖ * (‖left y‖ * ‖right y‖) ∂μ := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (hprod.const_mul _) (Filter.Eventually.of_forall fun y => ?_)
      change ‖integrand y‖ ≤ ‖frequency‖ * (‖left y‖ * ‖right y‖)
      rw [show ‖integrand y‖ = ‖inner 𝕜 frequency (left y)‖ * ‖right y‖ from norm_smul _ _,
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
    _ = ‖frequency‖ * (∫ y, ‖left y‖ * ‖right y‖ ∂μ) := integral_const_mul _ _

/-- The inhomogeneous Sobolev weight at the output is bounded by the
sum of the weights at the two input frequencies, up to 2^m. -/
theorem sobolevWeight_split {F : Type*} [SeminormedAddCommGroup F] (m : ℕ) (x y : F) :
    (1 + ‖x‖) ^ m ≤ (2 : ℝ) ^ m * ((1 + ‖y‖) ^ m + (1 + ‖x - y‖) ^ m) := by
  let L : ℝ := 1 + ‖y‖
  let R : ℝ := 1 + ‖x - y‖
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have htriangle : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
    calc
      ‖x‖ = ‖y + (x - y)‖ := by rw [add_comm, sub_add_cancel]
      _ ≤ ‖y‖ + ‖x - y‖ := norm_add_le _ _
  have hx : 1 + ‖x‖ ≤ 2 * max L R := by
    have hl : L ≤ max L R := le_max_left _ _
    have hr : R ≤ max L R := le_max_right _ _
    dsimp [L, R] at hl hr
    linarith
  have hsplit : (max L R) ^ m ≤ L ^ m + R ^ m := by
    rcases le_total L R with h | h
    · rw [max_eq_right h]
      linarith [pow_nonneg hL m]
    · rw [max_eq_left h]
      linarith [pow_nonneg hR m]
  calc
    (1 + ‖x‖) ^ m ≤ (2 * max L R) ^ m := pow_le_pow_left₀ (by positivity) hx _
    _ = (2 : ℝ) ^ m * (max L R) ^ m := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ m * (L ^ m + R ^ m) := mul_le_mul_of_nonneg_left hsplit (by positivity)

/-- The frequency-split weight bounds the weighted convolution by the
sum of two convolutions, each with only one weighted input. -/
theorem weighted_convolution_pair_le {F : Type*} [SeminormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (μ : Measure F) {a b : F → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) (m : ℕ) (x : F) :
    let w (y : F) := ENNReal.ofReal ((1 + ‖y‖) ^ m)
    w x * (∫⁻ y, a y * b (x - y) ∂μ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ m) *
        ((∫⁻ y, (w y * a y) * b (x - y) ∂μ) +
          (∫⁻ y, a y * (w (x - y) * b (x - y)) ∂μ)) := by
  let w (y : F) := ENNReal.ofReal ((1 + ‖y‖) ^ m)
  let C := ENNReal.ofReal ((2 : ℝ) ^ m)
  change w x * (∫⁻ y, a y * b (x - y) ∂μ) ≤ C *
    ((∫⁻ y, (w y * a y) * b (x - y) ∂μ) +
      (∫⁻ y, a y * (w (x - y) * b (x - y)) ∂μ))
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hx : Measurable (fun y : F => x - y) :=
    (continuous_const.sub continuous_id).measurable
  have hleft : Measurable (fun y => (w y * a y) * b (x - y)) :=
    (hw.mul ha).mul (hb.comp hx)
  have hright : Measurable (fun y => a y * (w (x - y) * b (x - y))) :=
    ha.mul ((hw.mul hb).comp hx)
  have hprod : Measurable (fun y => a y * b (x - y)) := ha.mul (hb.comp hx)
  have hsum : Measurable (fun y => (w y * a y) * b (x - y) + a y * (w (x - y) * b (x - y))) :=
    hleft.add hright
  rw [← lintegral_const_mul _ hprod, ← lintegral_add_left hleft,
    ← lintegral_const_mul _ hsum]
  apply lintegral_mono
  intro y
  have hsplit : w x ≤ C * (w y + w (x - y)) := by
    dsimp [w, C]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (sobolevWeight_split m x y)
  calc
    w x * (a y * b (x - y)) ≤ C * (w y + w (x - y)) * (a y * b (x - y)) :=
      by gcongr
    _ = C * ((w y * a y) * b (x - y) + a y * (w (x - y) * b (x - y))) := by
      rw [mul_assoc, add_mul, ← mul_assoc (w y)]
      congr 2
      ac_rfl

theorem weighted_convolution_le {F : Type*} [SeminormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (μ : Measure F) {a : F → ℝ≥0∞} (ha : Measurable a) (m : ℕ) (x : F) :
    let w (y : F) := ENNReal.ofReal ((1 + ‖y‖) ^ m)
    w x * (∫⁻ y, a y * a (x - y) ∂μ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ m) *
        ((∫⁻ y, (w y * a y) * a (x - y) ∂μ) +
          (∫⁻ y, a y * (w (x - y) * a (x - y)) ∂μ)) :=
  weighted_convolution_pair_le μ ha ha m x

/-- The weighted convolution of one amplitude with itself is square
integrable under the corresponding L¹ and weighted L² hypotheses. -/
theorem weighted_convolution_square_mass_le {F : Type*} [SeminormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (μ : Measure F) [SFinite μ] [μ.IsNegInvariant] [μ.IsAddLeftInvariant]
    [μ.IsAddRightInvariant] {a : F → ℝ≥0∞} (ha : Measurable a) (m : ℕ) :
    let w (y : F) := ENNReal.ofReal ((1 + ‖y‖) ^ m)
    (∫⁻ x, (w x * (∫⁻ y, a y * a (x - y) ∂μ)) ^ 2 ∂μ) ≤
      (ENNReal.ofReal ((2 : ℝ) ^ m) * 2) ^ 2 *
        ((∫⁻ x, a x ∂μ) ^ 2 * (∫⁻ x, (w x * a x) ^ 2 ∂μ)) := by
  let w (y : F) := ENNReal.ofReal ((1 + ‖y‖) ^ m)
  let C := ENNReal.ofReal ((2 : ℝ) ^ m)
  let v (y : F) := w y * a y
  let convolution (x : F) := ∫⁻ y, a y * v (x - y) ∂μ
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hv : Measurable v := hw.mul ha
  have hconv : Measurable convolution := by
    exact Measurable.lintegral_prod_right'
      ((ha.comp measurable_snd).mul (hv.comp (measurable_fst.sub measurable_snd)))
  have hswap (x : F) : (∫⁻ y, v y * a (x - y) ∂μ) = convolution x := by
    have hm : Measurable (fun y => v y * a (x - y)) :=
      hv.mul (ha.comp (measurable_const.sub measurable_id))
    rw [← (μ.measurePreserving_sub_left x).lintegral_comp hm]
    apply lintegral_congr
    intro y
    change v (x - y) * a (x - (x - y)) = a y * v (x - y)
    rw [sub_sub_cancel, mul_comm]
  have hpoint (x : F) : w x * (∫⁻ y, a y * a (x - y) ∂μ) ≤
      (C * 2) * convolution x := by
    have h := weighted_convolution_le μ ha m x
    change w x * (∫⁻ y, a y * a (x - y) ∂μ) ≤
      C * ((∫⁻ y, v y * a (x - y) ∂μ) + convolution x) at h
    rw [hswap, ← two_mul, ← mul_assoc] at h
    exact h
  change (∫⁻ x, (w x * (∫⁻ y, a y * a (x - y) ∂μ)) ^ 2 ∂μ) ≤
    (C * 2) ^ 2 * ((∫⁻ x, a x ∂μ) ^ 2 * (∫⁻ x, v x ^ 2 ∂μ))
  calc
    _ ≤ ∫⁻ x, ((C * 2) * convolution x) ^ 2 ∂μ :=
      lintegral_mono fun x => pow_le_pow_left' (hpoint x) 2
    _ = (C * 2) ^ 2 * (∫⁻ x, convolution x ^ 2 ∂μ) := by
      simp only [mul_pow]
      exact lintegral_const_mul _ (hconv.pow_const (2 : ℕ))
    _ ≤ _ := by
      gcongr
      exact convolution_square_mass_le μ ha hv

/-- The weighted convolution of two amplitudes has a mixed square-mass
bound with one weighted input and one integrable input in each term. -/
theorem weighted_convolution_pair_square_mass_le {F : Type*} [SeminormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (μ : Measure F) [SFinite μ] [μ.IsNegInvariant] [μ.IsAddLeftInvariant]
    [μ.IsAddRightInvariant] {a b : F → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) (m : ℕ) :
    let w (y : F) := ENNReal.ofReal ((1 + ‖y‖) ^ m)
    (∫⁻ x, (w x * (∫⁻ y, a y * b (x - y) ∂μ)) ^ 2 ∂μ) ≤
      (ENNReal.ofReal ((2 : ℝ) ^ m) * 2) ^ 2 *
        ((∫⁻ x, b x ∂μ) ^ 2 * (∫⁻ x, (w x * a x) ^ 2 ∂μ) +
          (∫⁻ x, a x ∂μ) ^ 2 * (∫⁻ x, (w x * b x) ^ 2 ∂μ)) := by
  dsimp only
  let w (y : F) := ENNReal.ofReal ((1 + ‖y‖) ^ m)
  let C := ENNReal.ofReal ((2 : ℝ) ^ m)
  let L (x : F) := ∫⁻ y, b y * (w (x - y) * a (x - y)) ∂μ
  let R (x : F) := ∫⁻ y, a y * (w (x - y) * b (x - y)) ∂μ
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hwa := hw.mul ha
  have hwb := hw.mul hb
  have hL : Measurable L := Measurable.lintegral_prod_right'
    ((hb.comp measurable_snd).mul (hwa.comp (measurable_fst.sub measurable_snd)))
  have hR : Measurable R := Measurable.lintegral_prod_right'
    ((ha.comp measurable_snd).mul (hwb.comp (measurable_fst.sub measurable_snd)))
  have hswap (x : F) : (∫⁻ y, (w y * a y) * b (x - y) ∂μ) = L x := by
    have hm : Measurable (fun y => (w y * a y) * b (x - y)) :=
      hwa.mul (hb.comp (measurable_const.sub measurable_id))
    rw [← (μ.measurePreserving_sub_left x).lintegral_comp hm]
    apply lintegral_congr
    intro y
    change (w (x - y) * a (x - y)) * b (x - (x - y)) = b y * (w (x - y) * a (x - y))
    rw [sub_sub_cancel, mul_comm]
  have hsquare (u v : ℝ≥0∞) : (C * (u + v)) ^ 2 ≤ (C * 2) ^ 2 * (u ^ 2 + v ^ 2) := by
    have hsum : u + v ≤ 2 * max u v := by
      rw [two_mul]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)
    have hmax : max u v ^ 2 ≤ u ^ 2 + v ^ 2 := by
      rcases le_total u v with h | h
      · rw [max_eq_right h]
        exact le_add_left (le_refl _)
      · rw [max_eq_left h]
        exact le_add_right (le_refl _)
    calc
      _ ≤ (C * (2 * max u v)) ^ 2 := by gcongr
      _ = (C * 2) ^ 2 * max u v ^ 2 := by rw [← mul_assoc, mul_pow]
      _ ≤ _ := by gcongr
  change (∫⁻ x, (w x * (∫⁻ y, a y * b (x - y) ∂μ)) ^ 2 ∂μ) ≤ (C * 2) ^ 2 * _
  calc
    _ ≤ ∫⁻ x, (C * 2) ^ 2 * (L x ^ 2 + R x ^ 2) ∂μ := by
      apply lintegral_mono
      intro x
      have hh := weighted_convolution_pair_le μ ha hb m x
      change w x * (∫⁻ y, a y * b (x - y) ∂μ) ≤
        C * ((∫⁻ y, (w y * a y) * b (x - y) ∂μ) + R x) at hh
      rw [hswap] at hh
      exact (pow_le_pow_left' hh 2).trans (hsquare (L x) (R x))
    _ = (C * 2) ^ 2 * ((∫⁻ x, L x ^ 2 ∂μ) + ∫⁻ x, R x ^ 2 ∂μ) := by
      have hm : Measurable (fun x => L x ^ 2 + R x ^ 2) :=
        (hL.pow_const (2 : ℕ)).add (hR.pow_const (2 : ℕ))
      rw [lintegral_const_mul _ hm,
        lintegral_add_left (f := fun x => L x ^ 2) (hL.pow_const (2 : ℕ))]
    _ ≤ _ := by
      gcongr
      · exact convolution_square_mass_le μ hb hwa
      · exact convolution_square_mass_le μ ha hwb

/-- The nonnegative Bochner convolution of an L¹ amplitude lies in
weighted L² when the amplitude does and each convolution fiber is integrable. -/
theorem memLp_weighted_convolution_pair {F : Type*} [SeminormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (μ : Measure F) [SFinite μ] [μ.IsNegInvariant] [μ.IsAddLeftInvariant]
    [μ.IsAddRightInvariant] {a b : F → ℝ} (ha : Measurable a) (hb : Measurable b)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (ha₁ : Integrable a μ) (hb₁ : Integrable b μ) (m : ℕ)
    (ha₂ : MemLp (fun x => (1 + ‖x‖) ^ m * a x) 2 μ)
    (hb₂ : MemLp (fun x => (1 + ‖x‖) ^ m * b x) 2 μ)
    (hfiber : ∀ x, Integrable (fun y => a y * b (x - y)) μ) :
    MemLp (fun x => (1 + ‖x‖) ^ m * (∫ y, a y * b (x - y) ∂μ)) 2 μ := by
  let w (x : F) : ℝ := (1 + ‖x‖) ^ m
  let aNN (x : F) := ENNReal.ofReal (a x)
  let bNN (x : F) := ENNReal.ofReal (b x)
  let c (x : F) := ∫⁻ y, aNN y * bNN (x - y) ∂μ
  have hw0 (x : F) : 0 ≤ w x := by dsimp [w]; positivity
  have hw : Measurable w := by dsimp [w]; fun_prop
  have haNN : Measurable aNN := ha.ennreal_ofReal
  have hbNN : Measurable bNN := hb.ennreal_ofReal
  have hc : Measurable c := Measurable.lintegral_prod_right'
    ((haNN.comp measurable_snd).mul (hbNN.comp (measurable_fst.sub measurable_snd)))
  have hconv (x : F) : ENNReal.ofReal (∫ y, a y * b (x - y) ∂μ) = c x := by
    rw [ofReal_integral_eq_lintegral_ofReal (hfiber x)
      (Filter.Eventually.of_forall fun y => mul_nonneg (ha0 y) (hb0 (x - y)))]
    exact lintegral_congr fun y => ENNReal.ofReal_mul (ha0 y)
  have hcReal (x : F) : (c x).toReal = ∫ y, a y * b (x - y) ∂μ := by
    rw [← hconv, ENNReal.toReal_ofReal (integral_nonneg fun y => mul_nonneg (ha0 y) (hb0 (x - y)))]
  have hmass₁ {g : F → ℝ} (hg : Integrable g μ) (hg₀ : ∀ x, 0 ≤ g x) :
      (∫⁻ x, ENNReal.ofReal (g x) ∂μ) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall hg₀)]
    exact ENNReal.ofReal_lt_top
  have hmass₂ {g : F → ℝ} (hg : MemLp (fun x => w x * g x) 2 μ) (hg₀ : ∀ x, 0 ≤ g x) :
      (∫⁻ x, (ENNReal.ofReal (w x) * ENNReal.ofReal (g x)) ^ 2 ∂μ) < ⊤ := by
    have hh := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by simp)).mp hg.2
    rw [ENNReal.toReal_ofNat] at hh
    simp only [ENNReal.rpow_two] at hh
    convert hh using 1
    apply lintegral_congr
    intro x
    change (ENNReal.ofReal (w x) * ENNReal.ofReal (g x)) ^ (2 : ℕ) = ‖w x * g x‖ₑ ^ (2 : ℕ)
    rw [Real.enorm_eq_ofReal (mul_nonneg (hw0 x) (hg₀ x)), ENNReal.ofReal_mul (hw0 x)]
  refine ⟨?_, ?_⟩
  · have hm : Measurable (fun x => w x * (c x).toReal) := hw.mul hc.ennreal_toReal
    simpa only [hcReal] using hm.aestronglyMeasurable (μ := μ)
  · apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by simp)).mpr
    have hbound := weighted_convolution_pair_square_mass_le μ haNN hbNN m
    have hconstant : (ENNReal.ofReal ((2 : ℝ) ^ m) * 2) ^ (2 : ℕ) < ⊤ :=
      ENNReal.pow_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp))
    have hfinite := ENNReal.mul_lt_top hconstant
      (ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top (ENNReal.pow_lt_top (n := 2) (hmass₁ hb₁ hb0)) (hmass₂ ha₂ ha0),
          ENNReal.mul_lt_top (ENNReal.pow_lt_top (n := 2) (hmass₁ ha₁ ha0)) (hmass₂ hb₂ hb0)⟩)
    refine lt_of_le_of_lt ?_ hfinite
    have heq : (∫⁻ x, ‖(1 + ‖x‖) ^ m * (∫ y, a y * b (x - y) ∂μ)‖ₑ ^ (2 : ℝ) ∂μ) =
        ∫⁻ x, (ENNReal.ofReal (w x) * c x) ^ 2 ∂μ := by
      apply lintegral_congr
      intro x
      change ‖w x * (∫ y, a y * b (x - y) ∂μ)‖ₑ ^ (2 : ℝ) =
        (ENNReal.ofReal (w x) * c x) ^ (2 : ℕ)
      rw [ENNReal.rpow_two,
        Real.enorm_eq_ofReal (mul_nonneg (hw0 x)
          (integral_nonneg fun y => mul_nonneg (ha0 y) (hb0 (x - y)))),
        ENNReal.ofReal_mul (hw0 x), hconv]
    rw [ENNReal.toReal_ofNat, heq]
    exact hbound

theorem memLp_weighted_convolution {F : Type*} [SeminormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (μ : Measure F) [SFinite μ] [μ.IsNegInvariant] [μ.IsAddLeftInvariant]
    [μ.IsAddRightInvariant] {a : F → ℝ} (ha : Measurable a) (ha0 : ∀ x, 0 ≤ a x)
    (hL1 : Integrable a μ) (m : ℕ)
    (hL2 : MemLp (fun x => (1 + ‖x‖) ^ m * a x) 2 μ)
    (hfiber : ∀ x, Integrable (fun y => a y * a (x - y)) μ) :
    MemLp (fun x => (1 + ‖x‖) ^ m * (∫ y, a y * a (x - y) ∂μ)) 2 μ :=
  memLp_weighted_convolution_pair μ ha ha ha0 ha0 hL1 hL1 m hL2 hL2 hfiber


/-- The weighted L² norm of a mixed convolution is bounded by the two
products of an L¹ norm and a weighted L² norm. -/
theorem eLpNorm_weighted_convolution_pair_sq_le {F : Type*} [SeminormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (μ : Measure F) [SFinite μ] [μ.IsNegInvariant] [μ.IsAddLeftInvariant]
    [μ.IsAddRightInvariant] {a b : F → ℝ} (ha : Measurable a) (hb : Measurable b)
    (ha₀ : ∀ x, 0 ≤ a x) (hb₀ : ∀ x, 0 ≤ b x) (m : ℕ)
    (hfiber : ∀ x, Integrable (fun y => a y * b (x - y)) μ) :
    let w (x : F) : ℝ := (1 + ‖x‖) ^ m
    eLpNorm (fun x => w x * (∫ y, a y * b (x - y) ∂μ)) 2 μ ^ 2 ≤
      (ENNReal.ofReal ((2 : ℝ) ^ m) * 2) ^ 2 *
        (eLpNorm b 1 μ ^ 2 * eLpNorm (fun x => w x * a x) 2 μ ^ 2 +
          eLpNorm a 1 μ ^ 2 * eLpNorm (fun x => w x * b x) 2 μ ^ 2) := by
  dsimp only
  let w (x : F) : ℝ := (1 + ‖x‖) ^ m
  have hw (x : F) : 0 ≤ w x := by dsimp [w]; positivity
  have hnorm₂ (g : F → ℝ) (hg : ∀ x, 0 ≤ g x) :
      eLpNorm g 2 μ ^ 2 = ∫⁻ x, ENNReal.ofReal (g x) ^ 2 ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, Real.enorm_eq_ofReal (hg _)]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hnorm₁ (g : F → ℝ) (hg : ∀ x, 0 ≤ g x) :
      eLpNorm g 1 μ = ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    exact lintegral_congr fun x => Real.enorm_eq_ofReal (hg x)
  rw [hnorm₂ _ (fun x => mul_nonneg (hw x)
      (integral_nonneg fun y => mul_nonneg (ha₀ y) (hb₀ (x - y)))),
    hnorm₁ _ hb₀, hnorm₁ _ ha₀,
    hnorm₂ _ (fun x => mul_nonneg (hw x) (ha₀ x)),
    hnorm₂ _ (fun x => mul_nonneg (hw x) (hb₀ x))]
  have hconv (x : F) : ENNReal.ofReal (∫ y, a y * b (x - y) ∂μ) =
      ∫⁻ y, ENNReal.ofReal (a y) * ENNReal.ofReal (b (x - y)) ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal (hfiber x)
      (Filter.Eventually.of_forall fun y => mul_nonneg (ha₀ y) (hb₀ (x - y)))]
    exact lintegral_congr fun y => ENNReal.ofReal_mul (ha₀ y)
  simp_rw [ENNReal.ofReal_mul (hw _), hconv]
  exact weighted_convolution_pair_square_mass_le μ ha.ennreal_ofReal hb.ennreal_ofReal m

theorem eLpNorm_weighted_convolution_pair_le {F : Type*} [SeminormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (μ : Measure F) [SFinite μ] [μ.IsNegInvariant] [μ.IsAddLeftInvariant]
    [μ.IsAddRightInvariant] {a b : F → ℝ} (ha : Measurable a) (hb : Measurable b)
    (ha₀ : ∀ x, 0 ≤ a x) (hb₀ : ∀ x, 0 ≤ b x) (m : ℕ)
    (hfiber : ∀ x, Integrable (fun y => a y * b (x - y)) μ) :
    let w (x : F) : ℝ := (1 + ‖x‖) ^ m
    eLpNorm (fun x => w x * (∫ y, a y * b (x - y) ∂μ)) 2 μ ≤
      (ENNReal.ofReal ((2 : ℝ) ^ m) * 2) *
        (eLpNorm b 1 μ * eLpNorm (fun x => w x * a x) 2 μ +
          eLpNorm a 1 μ * eLpNorm (fun x => w x * b x) 2 μ) := by
  dsimp only
  let w (x : F) : ℝ := (1 + ‖x‖) ^ m
  let C := ENNReal.ofReal ((2 : ℝ) ^ m) * 2
  let L := eLpNorm b 1 μ * eLpNorm (fun x => w x * a x) 2 μ
  let R := eLpNorm a 1 μ * eLpNorm (fun x => w x * b x) 2 μ
  let N := eLpNorm (fun x => w x * (∫ y, a y * b (x - y) ∂μ)) 2 μ
  change N ≤ C * (L + R)
  have hs : N ^ 2 ≤ C ^ 2 * (L ^ 2 + R ^ 2) := by
    simpa only [N, C, L, R, w, mul_pow] using
      eLpNorm_weighted_convolution_pair_sq_le μ ha hb ha₀ hb₀ m hfiber
  have hadd : L ^ 2 + R ^ 2 ≤ (L + R) ^ 2 := by
    calc
      _ ≤ L ^ 2 + R ^ 2 + (2 * L * R) := le_self_add
      _ = _ := by ring
  have hsq : N ^ 2 ≤ (C * (L + R)) ^ 2 := by
    rw [mul_pow]
    refine hs.trans ?_
    gcongr
  have h := ENNReal.rpow_le_rpow hsq (show 0 ≤ (1 / 2 : ℝ) by norm_num)
  simpa only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (↑(2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] using h

/-- A Duhamel majorant valid at almost every frequency for each time gives
the integrated inverse-norm inequality without selecting a common pointwise
continuous representative. -/
theorem inverseNorm_energy_of_ae_duhamel {F : Type*} [MeasurableSpace F]
    (μ : Measure F) [SFinite μ] {a finish : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ finish)
    {radius : F → ℝ} (hr : Measurable radius) (hr₀ : ∀ x, 0 ≤ radius x)
    (u forcing : ℝ × F → ℝ≥0∞) (hu : Measurable u) (hf : Measurable forcing)
    (hdom : ∀ t ∈ Icc 0 finish, ∀ᵐ x ∂μ, u (t, x) ≤
      ENNReal.ofReal (Real.exp (-(a * radius x ^ 2 * t))) * u (0, x) +
        ∫⁻ s in Ioc 0 t, ENNReal.ofReal (Real.exp (a * radius x ^ 2 * (s - t))) * forcing (s, x)) :
    (∫⁻ x, u (finish, x) / ENNReal.ofReal (radius x) ∂μ) +
      (∫⁻ t in Ioc 0 finish, ∫⁻ x, ENNReal.ofReal a * (ENNReal.ofReal (radius x) * u (t, x)) ∂μ) ≤
    (∫⁻ x, u (0, x) / ENNReal.ofReal (radius x) ∂μ) +
      (∫⁻ t in Ioc 0 finish, ∫⁻ x, forcing (t, x) / ENNReal.ofReal (radius x) ∂μ) := by
  let response (z : ℝ × F) (s : ℝ) :=
    ENNReal.ofReal (Real.exp (a * radius z.2 ^ 2 * (s - z.1))) * forcing (s, z.2)
  let load (z : ℝ × F) := ∫⁻ s in Ioc 0 z.1, response z s
  have hr' : Measurable (fun z : (ℝ × F) × ℝ => radius z.1.2) :=
    hr.comp (measurable_snd.comp measurable_fst)
  have he : Measurable (Function.uncurry response) := by
    have hc : Measurable (fun z : (ℝ × F) × ℝ =>
        a * radius z.1.2 ^ 2 * (z.2 - z.1.1)) :=
      (measurable_const.mul (hr'.pow_const 2)).mul
        (measurable_snd.sub (measurable_fst.comp measurable_fst))
    exact hc.exp.ennreal_ofReal.mul
      (hf.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have hload : Measurable load := by
    classical
    have hs : MeasurableSet {z : (ℝ × F) × ℝ | z.2 ∈ Ioc (0 : ℝ) z.1.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
    have hm := (he.indicator hs).lintegral_prod_right' (ν := (volume : Measure ℝ))
    convert hm using 1
    funext z
    unfold load
    rw [← lintegral_indicator measurableSet_Ioc]
    rfl
  let heat (z : ℝ × F) := ENNReal.ofReal (Real.exp (-(a * radius z.2 ^ 2 * z.1))) * u (0, z.2)
  have harg : Measurable (fun z : ℝ × F => -(a * radius z.2 ^ 2 * z.1)) :=
    ((measurable_const.mul ((hr.comp measurable_snd).pow_const 2)).mul measurable_fst).neg
  have hheat : Measurable heat :=
    harg.exp.ennreal_ofReal.mul (hu.comp (measurable_const.prodMk measurable_snd))
  have hmeas : MeasurableSet {z : ℝ × F | u z ≤ heat z + load z} :=
    measurableSet_le hu (hheat.add hload)
  have hswap : ∀ᵐ x ∂μ, ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) finish)),
      u (t, x) ≤ heat (t, x) + load (t, x) := by
    have hforward : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) finish)), ∀ᵐ x ∂μ,
        u (t, x) ≤ heat (t, x) + load (t, x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
      exact hdom t (Ioc_subset_Icc_self ht')
    exact (Measure.ae_ae_comm hmeas).mp hforward
  refine inverseNorm_integrated_dissipation_ae μ (volume.restrict (Ioc 0 finish))
    (ENNReal.ofReal a) hr.ennreal_ofReal (fun _ => ENNReal.ofReal_ne_top) u forcing hu hf
    0 finish ?_
  filter_upwards [hswap, hdom finish ⟨ht, le_rfl⟩] with x hx hxe
  have hq : 0 ≤ a * radius x ^ 2 := mul_nonneg ha (sq_nonneg _)
  have hh := heatMode_dissipation_le_ae hq ht (u (0, x)) (fun t => u (t, x))
    (fun t => forcing (t, x)) (hf.comp (measurable_id.prodMk measurable_const))
  have hreduce (t : ℝ) : a * radius x ^ 2 * (0 - t) = -(a * radius x ^ 2 * t) := by ring
  simp only [hreduce, ENNReal.ofReal_mul ha, ENNReal.ofReal_pow (hr₀ x)] at hh
  exact hh hxe hx

/-- A measurable Fourier path with the Duhamel and projected convolution
majorants satisfies the inverse-norm energy estimate. -/
theorem inverseNorm_energy_of_ae_duhamel_convolution {F : Type*}
    [MeasurableSpace F] [AddGroup F] [MeasurableAdd₂ F] [MeasurableNeg F]
    (μ : Measure F) [SFinite μ] [μ.IsAddRightInvariant]
    {a finish : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ finish)
    {radius : F → ℝ} (hr : Measurable radius) (hr₀ : ∀ x, 0 ≤ radius x)
    (u forcing : ℝ × F → ℝ≥0∞) (hu : Measurable u) (hf : Measurable forcing)
    (C : ℝ≥0∞)
    (hdom : ∀ t ∈ Icc 0 finish, ∀ᵐ x ∂μ, u (t, x) ≤
      ENNReal.ofReal (Real.exp (-(a * radius x ^ 2 * t))) * u (0, x) +
        ∫⁻ s in Ioc 0 t, ENNReal.ofReal (Real.exp (a * radius x ^ 2 * (s - t))) * forcing (s, x))
    (hprojected : ∀ t x, forcing (t, x) ≤
      (C * ∫⁻ y, u (t, y) * u (t, x - y) ∂μ) * ENNReal.ofReal (radius x)) :
    (∫⁻ x, u (finish, x) / ENNReal.ofReal (radius x) ∂μ) +
      ENNReal.ofReal a * (∫⁻ t in Ioc 0 finish, ∫⁻ x, ENNReal.ofReal (radius x) * u (t, x) ∂μ) ≤
    (∫⁻ x, u (0, x) / ENNReal.ofReal (radius x) ∂μ) +
      C * (∫⁻ t in Ioc 0 finish, (∫⁻ x, u (t, x) ∂μ) ^ 2) := by
  let D (t : ℝ) := ∫⁻ x, ENNReal.ofReal (radius x) * u (t, x) ∂μ
  let Q (t : ℝ) := (∫⁻ x, u (t, x) ∂μ) ^ (2 : ℕ)
  have hD : Measurable D :=
    Measurable.lintegral_prod_right' ((hr.ennreal_ofReal.comp measurable_snd).mul hu)
  have hQ : Measurable Q := (Measurable.lintegral_prod_right' hu).pow_const _
  have hforce :
      (∫⁻ t in Ioc 0 finish, ∫⁻ x, forcing (t, x) / ENNReal.ofReal (radius x) ∂μ) ≤
        C * ∫⁻ t in Ioc 0 finish, Q t := by
    rw [← lintegral_const_mul C hQ]
    apply lintegral_mono
    intro t
    exact inverseNorm_forcing_bound μ
      (hu.comp (measurable_const.prodMk measurable_id)) (fun _ => ENNReal.ofReal_ne_top)
      C (hprojected t)
  have hheat := inverseNorm_energy_of_ae_duhamel μ ha ht hr hr₀ u forcing hu hf hdom
  have hpull :
      (∫⁻ t in Ioc 0 finish, ∫⁻ x, ENNReal.ofReal a *
          (ENNReal.ofReal (radius x) * u (t, x)) ∂μ) =
        ENNReal.ofReal a * ∫⁻ t in Ioc 0 finish, D t := by
    rw [← lintegral_const_mul _ hD]
    apply lintegral_congr
    intro t
    exact lintegral_const_mul _
      (hr.ennreal_ofReal.mul (hu.comp (measurable_const.prodMk measurable_id)))
  rw [hpull] at hheat
  exact hheat.trans (add_le_add_right hforce _)

/-- The frequency factor in a heat-divergence kernel has uniformly bounded
squared time integral, including at the zero mode. -/
theorem heatDivergence_time_square_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (r : ℝ) :
    (∫⁻ s in Ioc 0 t, (ENNReal.ofReal (r * Real.exp (a * r ^ 2 * (s - t)))) ^ 2) ≤
      ENNReal.ofReal ((2 * a)⁻¹) := by
  let k (s : ℝ) := r ^ 2 * Real.exp ((2 * a * r ^ 2) * (s - t))
  have hk : Continuous k := by dsimp [k]; fun_prop
  have he (s : ℝ) : (ENNReal.ofReal (r * Real.exp (a * r ^ 2 * (s - t)))) ^ 2 ≤
      ENNReal.ofReal (k s) := by
    by_cases hr : 0 ≤ r
    · rw [← ENNReal.ofReal_pow (mul_nonneg hr (Real.exp_pos _).le), mul_pow]
      unfold k
      rw [sq (Real.exp _), ← Real.exp_add]
      apply le_of_eq
      congr 3 <;> ring
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hr) (Real.exp_pos _).le)]
      simp
  have hk₀ (s : ℝ) : 0 ≤ k s := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  calc
    _ ≤ ∫⁻ s in Ioc 0 t, ENNReal.ofReal (k s) := lintegral_mono he
    _ = ENNReal.ofReal (∫ s in 0..t, k s) := by
      rw [intervalIntegral.integral_of_le ht]
      exact (ofReal_integral_eq_lintegral_ofReal ((hk.intervalIntegrable 0 t).1)
        (Filter.Eventually.of_forall hk₀)).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      unfold k
      rw [intervalIntegral.integral_const_mul, ← one_div]
      apply (le_div_iff₀ (by positivity : 0 < 2 * a)).mpr
      have h := heatMode_remaining_add_dissipated (2 * a * r ^ 2) 0 t
      linarith only [h, Real.exp_pos ((2 * a * r ^ 2) * (0 - t))]

/-- Cauchy–Schwarz in time absorbs the output frequency of the divergence
against the heat kernel before integrating the weighted Fourier energy. -/
theorem heatDivergence_duhamel_square_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (r : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ s in Ioc 0 t, ENNReal.ofReal (r * Real.exp (a * r ^ 2 * (s - t))) * g s) ^ 2 ≤
      ENNReal.ofReal ((2 * a)⁻¹) * ∫⁻ s in Ioc 0 t, g s ^ 2 := by
  let k (s : ℝ) := ENNReal.ofReal (r * Real.exp (a * r ^ 2 * (s - t)))
  have hk : Measurable k := by dsimp [k]; fun_prop
  have hc : (2 : ℝ).HolderConjugate 2 := by constructor <;> norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc 0 t)) hc
    hk.aemeasurable hg.aemeasurable
  have hsq := pow_le_pow_left' h 2
  simp only [Pi.mul_apply, ENNReal.rpow_two, mul_pow, sqrtENNReal_sq] at hsq
  exact hsq.trans (mul_le_mul (heatDivergence_time_square_le ha ht r) le_rfl zero_le zero_le)

/-- Integrating the heat-divergence estimate gives the weighted square
mass at the endpoint in terms of the squared forcing before differentiation.
The amplitudes may already include a Sobolev weight. -/
theorem heatDivergence_square_mass_le {F : Type*} [MeasurableSpace F]
    (μ : Measure F) [SFinite μ] {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (r : F → ℝ) (u₀ u : F → ℝ≥0∞) (hu₀ : Measurable u₀)
    (g : ℝ × F → ℝ≥0∞) (hg : Measurable g)
    (hmode : ∀ᵐ x ∂μ, u x ≤ u₀ x +
      ∫⁻ s in Ioc 0 t, ENNReal.ofReal (r x * Real.exp (a * r x ^ 2 * (s - t))) * g (s, x)) :
    (∫⁻ x, u x ^ 2 ∂μ) ≤ 4 * ((∫⁻ x, u₀ x ^ 2 ∂μ) + ENNReal.ofReal ((2 * a)⁻¹) *
      ∫⁻ s in Ioc 0 t, ∫⁻ x, g (s, x) ^ 2 ∂μ) := by
  let c := ENNReal.ofReal ((2 * a)⁻¹)
  let J (x : F) := ∫⁻ s in Ioc 0 t, g (s, x) ^ 2
  have hJ : Measurable J := (hg.comp measurable_swap).pow_const (2 : ℕ) |>.lintegral_prod_right'
  have hswap : (∫⁻ x, J x ∂μ) = ∫⁻ s in Ioc 0 t, ∫⁻ x, g (s, x) ^ 2 ∂μ :=
    (lintegral_lintegral_swap (f := fun s x => g (s, x) ^ 2)
      (hg.pow_const (2 : ℕ)).aemeasurable).symm
  have hadd (x y : ℝ≥0∞) : (x + y) ^ 2 ≤ 4 * (x ^ 2 + y ^ 2) := by
    have h : x + y ≤ 2 * max x y := by
      rw [two_mul]
      exact add_le_add (le_max_left ..) (le_max_right ..)
    have hmax : max x y ^ 2 ≤ x ^ 2 + y ^ 2 := by
      rcases le_total x y with hxy | hyx
      · rw [max_eq_right hxy]; exact le_add_left le_rfl
      · rw [max_eq_left hyx]; exact le_add_right le_rfl
    calc
      _ ≤ (2 * max x y) ^ 2 := pow_le_pow_left' h 2
      _ = 4 * max x y ^ 2 := by rw [mul_pow]; norm_num
      _ ≤ _ := by gcongr
  change _ ≤ 4 * (_ + c * _)
  rw [← hswap, ← lintegral_const_mul c hJ, ← lintegral_add_left (hu₀.pow_const (2 : ℕ)),
    ← lintegral_const_mul 4 (show Measurable (fun x => u₀ x ^ 2 + c * J x) from
      (hu₀.pow_const (2 : ℕ)).add (measurable_const.mul hJ))]
  apply lintegral_mono_ae
  filter_upwards [hmode] with x hx
  have hsq := heatDivergence_duhamel_square_le ha ht (r x)
    (show Measurable (fun s => g (s, x)) from hg.comp (measurable_id.prodMk measurable_const))
  exact ((pow_le_pow_left' hx 2).trans (hadd _ _)).trans
    (mul_le_mul le_rfl (add_le_add_right hsq _) zero_le zero_le)

/-- Weighted square mass obeys an integral inequality with the squared
unweighted Fourier mass as its time-dependent coefficient. -/
theorem weighted_heat_convolution_energy {F : Type*} [SeminormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (μ : Measure F) [SFinite μ] [μ.IsNegInvariant] [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant]
    {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (m : ℕ) (C : ℝ≥0∞)
    (u : ℝ × F → ℝ≥0∞) (hu : Measurable u) :
    let w (x : F) := ENNReal.ofReal ((1 + ‖x‖) ^ m)
    let E (s : ℝ) := ∫⁻ x, (w x * u (s, x)) ^ 2 ∂μ
    let B (s : ℝ) := ∫⁻ x, u (s, x) ∂μ
    (∀ᵐ x ∂μ, w x * u (t, x) ≤ w x * u (0, x) +
      ∫⁻ s in Ioc 0 t, ENNReal.ofReal (‖x‖ * Real.exp (a * ‖x‖ ^ 2 * (s - t))) *
        (C * (w x * (∫⁻ y, u (s, y) * u (s, x - y) ∂μ)))) →
    E t ≤ 4 * (E 0 + ENNReal.ofReal ((2 * a)⁻¹) *
      ((C * (ENNReal.ofReal ((2 : ℝ) ^ m) * 2)) ^ 2 * ∫⁻ s in Ioc 0 t, B s ^ 2 * E s)) := by
  intro w E B hmode
  let v (z : ℝ × F) := w z.2 * ∫⁻ y, u (z.1, y) * u (z.1, z.2 - y) ∂μ
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hv : Measurable v := by
    refine (hw.comp measurable_snd).mul (Measurable.lintegral_prod_right'
      (f := fun z : (ℝ × F) × F => u (z.1.1, z.2) * u (z.1.1, z.1.2 - z.2)) ?_)
    exact (hu.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hu.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).sub measurable_snd)))
  let K := ENNReal.ofReal ((2 : ℝ) ^ m) * 2
  have bound (s : ℝ) : (∫⁻ x, (C * v (s, x)) ^ 2 ∂μ) ≤ (C * K) ^ 2 * (B s ^ 2 * E s) := by
    simp only [mul_pow]
    rw [lintegral_const_mul _ (show Measurable (fun x => v (s, x) ^ 2) from
      (hv.comp (measurable_const.prodMk measurable_id)).pow_const _), mul_assoc]
    exact mul_le_mul le_rfl (weighted_convolution_square_mass_le μ
      (hu.comp (measurable_const.prodMk measurable_id)) m) zero_le zero_le
  have hE : Measurable E := Measurable.lintegral_prod_right'
    (((hw.comp measurable_snd).mul hu).pow_const (2 : ℕ))
  have hB : Measurable B := Measurable.lintegral_prod_right' hu
  have hh := heatDivergence_square_mass_le μ ha ht norm _ _
    (hw.mul (hu.comp (measurable_const.prodMk measurable_id))) (fun z => C * v z)
    (measurable_const.mul hv) hmode
  change E t ≤ 4 * (E 0 + ENNReal.ofReal ((2 * a)⁻¹) * ((C * K) ^ 2 * _))
  rw [← lintegral_const_mul _ (show Measurable (fun s => B s ^ 2 * E s) from (hB.pow_const _).mul hE)]
  exact hh.trans (mul_le_mul le_rfl (add_le_add_right
    (mul_le_mul le_rfl (lintegral_mono bound) zero_le zero_le) _) zero_le zero_le)

theorem le_initial_mul_exp_integral {T : ℝ} (hT : 0 ≤ T)
    {E rate growth : ℝ → ℝ} (hE : ContinuousOn E (Icc 0 T))
    (hg : ContinuousOn growth (Icc 0 T))
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt E (rate t) t)
    (hle : ∀ t ∈ Ioo 0 T, rate t ≤ growth t * E t) :
    E T ≤ E 0 * Real.exp (∫ t in 0..T, growth t) := by
  let G (t : ℝ) := ∫ s in 0..t, growth s
  have hGi : IntegrableOn growth (uIcc 0 T) volume := by
    rw [uIcc_of_le hT]
    exact hg.integrableOn_Icc
  have hG : ContinuousOn G (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval hGi
  have hgAt (t : ℝ) (ht : t ∈ Ioo 0 T) : ContinuousAt growth t :=
    hg.continuousAt (mem_interior_iff_mem_nhds.mp (by rwa [interior_Icc]))
  have hanti : AntitoneOn (fun t => E t * Real.exp (-G t)) (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (hE.mul (Real.continuous_exp.comp_continuousOn hG.neg)) (f' := fun t => (rate t - growth t * E t) * Real.exp (-G t))
    · intro t ht
      rw [interior_Icc] at ht
      have hGi : HasDerivAt G (growth t) t :=
        intervalIntegral.integral_hasDerivAt_right
          (ContinuousOn.intervalIntegrable_of_Icc ht.1.le
            (hg.mono (fun _ hs => ⟨hs.1, hs.2.trans ht.2.le⟩)))
          (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hgAt t ht) (hgAt t ht)
      have hf := (hderiv t ht).mul hGi.neg.exp
      have heq : rate t * Real.exp (-G t) + E t * (Real.exp (-G t) * -growth t) =
          (rate t - growth t * E t) * Real.exp (-G t) := by ring
      rw [← heq]
      exact hf.hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle t ht)) (Real.exp_pos _).le
  have h := hanti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  change E T * Real.exp (-G T) ≤ E 0 * Real.exp (-G 0) at h
  have hG0 : G 0 = 0 := intervalIntegral.integral_same
  rw [hG0, neg_zero, Real.exp_zero, mul_one, Real.exp_neg, ← div_eq_mul_inv] at h
  exact (div_le_iff₀ (Real.exp_pos _)).1 h

/-- The integral energy inequality with an integrable squared Fourier
mass coefficient bounds the energy uniformly in the length of the interval. -/
theorem weighted_energy_le_exp_budget {T M K budget : ℝ} {E B : ℝ → ℝ}
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hE : ContinuousOn E (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (henergy : ∀ t ∈ Icc 0 T, E t ≤ M + K * (∫ s in 0..t, B s ^ 2 * E s))
    (hbudget : (∫ s in 0..T, B s ^ 2) ≤ budget) :
    E T ≤ M * Real.exp (K * budget) := by
  let F (t : ℝ) := M + K * (∫ s in 0..t, B s ^ 2 * E s)
  let growth (s : ℝ) := K * B s ^ 2
  let rate (s : ℝ) := K * (B s ^ 2 * E s)
  have hc : ContinuousOn (fun s => B s ^ 2 * E s) (Icc 0 T) := (hB.pow 2).mul hE
  have hp : ContinuousOn (fun t => ∫ s in 0..t, B s ^ 2 * E s) (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval
      (show IntegrableOn (fun s => B s ^ 2 * E s) (uIcc 0 T) volume by
        simpa [uIcc_of_le hT] using hc.integrableOn_Icc)
  have hF : ContinuousOn F (Icc 0 T) := continuousOn_const.add (hp.const_mul K)
  have hat (s : ℝ) (hs : s ∈ Ioo 0 T) : ContinuousAt (fun z => B z ^ 2 * E z) s :=
    hc.continuousAt (mem_interior_iff_mem_nhds.mp (by rwa [interior_Icc]))
  have hderiv (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt F (rate t) t := by
    have h := intervalIntegral.integral_hasDerivAt_right
      (ContinuousOn.intervalIntegrable_of_Icc ht.1.le
        (hc.mono (fun _ hs => ⟨hs.1, hs.2.trans ht.2.le⟩)))
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hat t ht) (hat t ht)
    exact (h.const_mul K).const_add M
  have hrate (t : ℝ) (ht : t ∈ Ioo 0 T) : rate t ≤ growth t * F t := by
    unfold rate growth
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (henergy t ⟨ht.1.le, ht.2.le⟩)
      (mul_nonneg hK (sq_nonneg _))
  have hbound := le_initial_mul_exp_integral hT hF ((hB.pow 2).const_mul K) hderiv hrate
  have hzero : F 0 = M := by simp [F]
  rw [hzero] at hbound
  change F T ≤ M * Real.exp (∫ s in 0..T, K * B s ^ 2) at hbound
  rw [intervalIntegral.integral_const_mul] at hbound
  exact ((henergy T ⟨hT, le_rfl⟩).trans hbound).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hbudget hK)) hM)

end Measureman

#print axioms Measureman.inverseNorm_le_initial
#print axioms Measureman.inverseNorm_dissipation
#print axioms Measureman.inverseNorm_interpolation
#print axioms Measureman.heatMode_remaining_add_dissipated
#print axioms Measureman.forcingTimeTriangle
#print axioms Measureman.heatMode_lintegral_balance
#print axioms Measureman.forcing_heat_balance
#print axioms Measureman.convolution_mass
#print axioms Measureman.inverseNorm_forcing_bound
#print axioms Measureman.norm_projectedDivergence
#print axioms Measureman.integrable_convolutionAmplitude
#print axioms Measureman.integrable_torus_convolutionAmplitude
#print axioms Measureman.integrable_euclidean_convolutionAmplitude
#print axioms Measureman.convolution_square_mass_le
#print axioms Measureman.sobolevWeight_split
#print axioms Measureman.weighted_convolution_le
#print axioms Measureman.weighted_convolution_square_mass_le
#print axioms Measureman.memLp_weighted_convolution
#print axioms Measureman.heatMode_duhamel
#print axioms Measureman.heatMode_duhamel_norm_le
#print axioms Measureman.heatMode_dissipation_le
#print axioms Measureman.heatMode_dissipation_of_ode
#print axioms Measureman.inverseNorm_integrated_dissipation
#print axioms Measureman.inverseNorm_energy_of_convolution
#print axioms Measureman.inverseNorm_energy_of_fourier_ode

#print axioms Measureman.inverseNorm_squaredMass_budget
#print axioms Measureman.weighted_convolution_pair_le
#print axioms Measureman.weighted_convolution_pair_square_mass_le
#print axioms Measureman.memLp_weighted_convolution_pair
#print axioms Measureman.eLpNorm_weighted_convolution_pair_sq_le
#print axioms Measureman.eLpNorm_weighted_convolution_pair_le
#print axioms Measureman.heatMode_dissipation_le_ae
#print axioms Measureman.inverseNorm_integrated_dissipation_ae
#print axioms Measureman.inverseNorm_energy_of_ae_duhamel
#print axioms Measureman.inverseNorm_energy_of_ae_duhamel_convolution
#print axioms Measureman.inverseNorm_budget_of_integrated_energy
#print axioms Measureman.inverseNorm_interpolation_ae
#print axioms Measureman.inverseNorm_budget_of_lintegral_energy
#print axioms Measureman.heatDivergence_time_square_le
#print axioms Measureman.heatDivergence_duhamel_square_le
#print axioms Measureman.heatDivergence_square_mass_le
#print axioms Measureman.weighted_heat_convolution_energy
#print axioms Measureman.weighted_energy_le_exp_budget
