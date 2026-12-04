import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # O5 strong moment transfer from a weighted spectral tail

A second application of the existing layer-cake theorem replaces
the explicit Tonelli integration of the high-frequency tail.
The frequency measure may be weighted by the original squared
Fourier amplitude. This proof works in extended nonnegative reals
and requires no prior integrability of the desired physical moment.

The low/high inverse Fourier split that supplies the tail inequality
remains a separate native obligation. This independent source
candidate has not been compiled.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

/-- The actual high-part estimate needed after a low-frequency bound.
The almost-everywhere split is enough; representatives need not
agree at every point. -/
theorem weightedTail_of_lowHigh {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (f g : A → ℝ) (hf : Measurable f)
    {t : ℝ} (ht : 0 < t)
    (hsplit : ∀ᵐ x ∂μ,t < f x → t/2 ≤ g x) :
    μ {x | t < f x} * ENNReal.ofReal (t^2) ≤
      4 * (∫⁻ x,ENNReal.ofReal ((g x)^2) ∂μ) := by
  let S := {x | t < f x}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hf
  calc
    _ = ∫⁻ x in S, ENNReal.ofReal (t^2) ∂μ := by
      rw [setLIntegral_const,mul_comm]
    _ ≤ ∫⁻ x in S, 4*ENNReal.ofReal ((g x)^2) ∂μ := by
      apply setLIntegral_mono_ae' hS
      filter_upwards [hsplit] with x hx hxS
      have hh := hx hxS
      have hg : 0 ≤ g x := by linarith
      have he : t^2 ≤ 4*(g x)^2 := by
        nlinarith only [hh,ht,hg,sq_nonneg (2*g x-t),
          mul_nonneg (show 0 ≤ 2*g x-t by linarith) (show 0 ≤ 2*g x+t by linarith)]
      calc
        _ ≤ ENNReal.ofReal (4*(g x)^2) := ENNReal.ofReal_le_ofReal he
        _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (4:ℝ))]; norm_num
    _ ≤ ∫⁻ x,4*ENNReal.ofReal ((g x)^2) ∂μ :=
      setLIntegral_le_lintegral _ _
    _ = _ := lintegral_const_mul' _ _ (by norm_num)

private theorem layerCake_weight_identity {t p : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (t^2) * ENNReal.ofReal (t^(p-3)) =
      ENNReal.ofReal (t^(p-1)) := by
  rw [← ENNReal.ofReal_mul (sq_nonneg t), ← Real.rpow_natCast t 2,
    ← Real.rpow_add ht]
  congr 1
  norm_num
  <;> ring

/-- Strong physical p-moment from a weighted distributional tail.
The two layer-cake formulas have exponents p and p-2. This
coefficient-multiplied version avoids any cancellation at infinity. -/
theorem strongMoment_of_weightedTail {A Z : Type*}
    [MeasurableSpace A] [MeasurableSpace Z]
    (μ : Measure A) (ν : Measure Z) (f : A → ℝ) (θ : Z → ℝ)
    (hf : AEMeasurable f μ) (hθ : AEMeasurable θ ν)
    (hf0 : 0 ≤ᵐ[μ] f) (hθ0 : 0 ≤ᵐ[ν] θ)
    {p : ℝ} (hp : 2 < p)
    (htail : ∀ t > 0, μ {x | t < f x} * ENNReal.ofReal (t^2) ≤
      4 * ν {z | t < θ z}) :
    ENNReal.ofReal (p-2) * (∫⁻ x,ENNReal.ofReal ((f x)^p) ∂μ) ≤
      (4 * ENNReal.ofReal p) * (∫⁻ z,ENNReal.ofReal ((θ z)^(p-2)) ∂ν) := by
  let I := ∫⁻ t in Ioi (0:ℝ), μ {x | t < f x} * ENNReal.ofReal (t^(p-1))
  let J := ∫⁻ t in Ioi (0:ℝ), ν {z | t < θ z} * ENNReal.ofReal (t^(p-3))
  have hI : I ≤ 4*J := by
    unfold I J
    rw [← lintegral_const_mul' 4 _ (by norm_num)]
    apply setLIntegral_mono' measurableSet_Ioi
    intro t ht
    calc
      _ = (μ {x | t < f x} * ENNReal.ofReal (t^2)) *
          ENNReal.ofReal (t^(p-3)) := by
        rw [mul_assoc,layerCake_weight_identity ht]
      _ ≤ (4*ν {z | t < θ z})*ENNReal.ofReal (t^(p-3)) :=
        mul_le_mul_right' (htail t ht) _
      _ = _ := by ac_rfl
  have hfCake :
      (∫⁻ x,ENNReal.ofReal ((f x)^p) ∂μ) = ENNReal.ofReal p * I :=
    lintegral_rpow_eq_lintegral_meas_lt_mul μ hf0 hf (by linarith)
  have hθCake :
      (∫⁻ z,ENNReal.ofReal ((θ z)^(p-2)) ∂ν) =
        ENNReal.ofReal (p-2) * J := by
    simpa only [J,show p-2-1 = p-3 by ring] using
      (lintegral_rpow_eq_lintegral_meas_lt_mul ν hθ0 hθ
        (show 0 < p-2 by linarith))
  rw [hfCake,hθCake]
  calc
    _ ≤ ENNReal.ofReal (p-2) * (ENNReal.ofReal p * (4*J)) :=
      mul_le_mul_left' (mul_le_mul_left' hI _) _
    _ = _ := by ac_rfl

/-- The frequency measure with density b retains the actual
spectral energy, rather than asking for an independently finite
moment on the weighted measure. -/
theorem strongMoment_of_spectralTail {A Z : Type*}
    [MeasurableSpace A] [MeasurableSpace Z]
    (μ : Measure A) (m : Measure Z) (b : Z → ℝ≥0∞)
    (hb : AEMeasurable b m) (f : A → ℝ) (θ : Z → ℝ)
    (hf : AEMeasurable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    (hθ : Measurable θ) (hθ0 : ∀ z,0 ≤ θ z)
    {p : ℝ} (hp : 2 < p)
    (htail : ∀ t > 0, μ {x | t < f x} * ENNReal.ofReal (t^2) ≤
      4 * (∫⁻ z in {z | t < θ z},b z ∂m)) :
    ENNReal.ofReal (p-2) * (∫⁻ x,ENNReal.ofReal ((f x)^p) ∂μ) ≤
      (4*ENNReal.ofReal p) *
        (∫⁻ z,b z*ENNReal.ofReal ((θ z)^(p-2)) ∂m) := by
  let ν := m.withDensity b
  have H := strongMoment_of_weightedTail μ ν f θ hf hθ.aemeasurable hf0
    (Eventually.of_forall hθ0) hp
    (fun t ht => by
      rw [show ν {z | t < θ z} = ∫⁻ z in {z | t < θ z},b z ∂m from
        withDensity_apply _ (measurableSet_lt measurable_const hθ)]
      exact htail t ht)
  have hm : AEMeasurable (fun z => ENNReal.ofReal ((θ z)^(p-2))) m := by
    fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul₀ hb hm] at H
  exact H

/-- The spectral threshold theta=C*rho^alpha turns the p-2 moment
exactly into the desired weighted spectral moment, when
alpha*(p-2)=m. The calculation is performed before any toReal. -/
theorem spectralThreshold_moment {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (b : Z → ℝ≥0∞) (hb : AEMeasurable b μ)
    (ρ : Z → ℝ) (hρ : Measurable ρ) (hρ0 : ∀ z,0 ≤ ρ z)
    {C α p : ℝ} (hC : 0 ≤ C) (hα : 0 < α) (hp : 2 < p)
    (m : ℕ) (hexp : α*(p-2) = (m:ℝ)) :
    (∫⁻ z,b z*ENNReal.ofReal ((C*(ρ z)^α)^(p-2)) ∂μ) =
      ENNReal.ofReal (C^(p-2)) *
        (∫⁻ z,b z*ENNReal.ofReal ((ρ z)^m) ∂μ) := by
  have hmeas : AEMeasurable (fun z => b z*ENNReal.ofReal ((ρ z)^m)) μ :=
    hb.mul ((hρ.pow_const m).ennreal_ofReal.aemeasurable)
  rw [← lintegral_const_mul'' _ hmeas]
  apply lintegral_congr
  intro z
  rw [Real.mul_rpow hC (Real.rpow_nonneg (hρ0 z) _),
    ← Real.rpow_mul (hρ0 z),hexp,Real.rpow_natCast,
    ENNReal.ofReal_mul (Real.rpow_nonneg hC _)]
  ac_rfl

/-- Strong Sobolev moment handoff with its exact constant.
The tail estimate is the only low/high Fourier-split input.
No Lp finiteness hypothesis on the physical function is used. -/
theorem strongMoment_of_fourierSplit {A Z : Type*}
    [MeasurableSpace A] [MeasurableSpace Z]
    (μ : Measure A) (mμ : Measure Z) (b : Z → ℝ≥0∞)
    (hb : AEMeasurable b mμ) (f : A → ℝ)
    (hf : AEMeasurable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    (ρ : Z → ℝ) (hρ : Measurable ρ) (hρ0 : ∀ z,0 ≤ ρ z)
    {C α p : ℝ} (hC : 0 ≤ C) (hα : 0 < α) (hp : 2 < p)
    (m : ℕ) (hexp : α*(p-2) = (m:ℝ))
    (htail : ∀ t > 0, μ {x | t < f x} * ENNReal.ofReal (t^2) ≤
      4 * (∫⁻ z in {z | t < C*(ρ z)^α},b z ∂mμ)) :
    (∫⁻ x,ENNReal.ofReal ((f x)^p) ∂μ) ≤
      ((4*ENNReal.ofReal p) * (ENNReal.ofReal (C^(p-2)) *
        (∫⁻ z,b z*ENNReal.ofReal ((ρ z)^m) ∂mμ))) /
        ENNReal.ofReal (p-2) := by
  let θ (z : Z) := C*(ρ z)^α
  have hθ : Measurable θ := by unfold θ; fun_prop
  have hθ0 (z : Z) : 0 ≤ θ z := mul_nonneg hC (Real.rpow_nonneg (hρ0 z) _)
  have H := strongMoment_of_spectralTail μ mμ b hb f θ hf hf0 hθ hθ0 hp htail
  dsimp only [θ] at H
  rw [spectralThreshold_moment mμ b hb ρ hρ hρ0 hC hα hp m hexp] at H
  have hpos : ENNReal.ofReal (p-2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  apply (ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top)).2
  rw [mul_comm _ (ENNReal.ofReal (p-2))]
  exact H

/-- Finite spectral energy therefore implies a finite strong
physical moment. This is stronger than a weak-Lp tail bound. -/
theorem strongMoment_lt_top_of_fourierSplit {A Z : Type*}
    [MeasurableSpace A] [MeasurableSpace Z]
    (μ : Measure A) (mμ : Measure Z) (b : Z → ℝ≥0∞)
    (hb : AEMeasurable b mμ) (f : A → ℝ)
    (hf : AEMeasurable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    (ρ : Z → ℝ) (hρ : Measurable ρ) (hρ0 : ∀ z,0 ≤ ρ z)
    {C α p : ℝ} (hC : 0 ≤ C) (hα : 0 < α) (hp : 2 < p)
    (m : ℕ) (hexp : α*(p-2) = (m:ℝ))
    (htail : ∀ t > 0, μ {x | t < f x} * ENNReal.ofReal (t^2) ≤
      4 * (∫⁻ z in {z | t < C*(ρ z)^α},b z ∂mμ))
    (hfin : (∫⁻ z,b z*ENNReal.ofReal ((ρ z)^m) ∂mμ) < ⊤) :
    (∫⁻ x,ENNReal.ofReal ((f x)^p) ∂μ) < ⊤ := by
  have h := strongMoment_of_fourierSplit μ mμ b hb f hf hf0 ρ hρ hρ0
    hC hα hp m hexp htail
  have hn := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (by norm_num : (4:ℝ≥0∞) < ⊤) ENNReal.ofReal_lt_top)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  have hpos : ENNReal.ofReal (p-2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  exact h.trans_lt (ENNReal.div_lt_top hn.ne hpos)

#check @strongMoment_of_fourierSplit
#check @strongMoment_lt_top_of_fourierSplit
#check @weightedTail_of_lowHigh
#check @strongMoment_of_weightedTail
#check @strongMoment_of_spectralTail
#check @spectralThreshold_moment

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
