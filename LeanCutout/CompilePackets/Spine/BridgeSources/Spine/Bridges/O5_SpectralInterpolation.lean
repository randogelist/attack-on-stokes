import Spine.Bridges.O5_FourierDissipation
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! # O5 spectral interpolation and the spatial Serrin exponents

Keep the squared spectral moments extended-valued until finiteness
has been established. The order-one moment (the squared homogeneous
H^(1/2) norm) is bounded by the geometric mean of the order-zero and
order-two moments, by the existing ENNReal Holder inequality.

The homogeneous Sobolev embedding itself is NOT asserted here.
Its low/high Fourier splitting and layer-cake derivation are recorded
separately in O5_FOURIER_SOBOLEV_AND_SERRIN.txt. This independent
module prepares the interpolation and scalar handoff without importing
the large unverified O5 comparison chain.

Source candidate only. No native compiler pass is asserted.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace BigOperators
open D3_QFB.EnergyPath WeakQFDimensional

noncomputable section

private theorem sq_rpow_half (x : ℝ≥0∞) :
    (x^2)^(1/2:ℝ) = x := by
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num

/-- Extended-valued spectral Cauchy--Schwarz. This is valid for both
finite lattice counting measure and full Euclidean frequency measure. -/
theorem spectral_half_interpolation {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (a r : A → ℝ≥0∞)
    (ha : AEMeasurable a μ) (hr : AEMeasurable r μ) :
    (∫⁻ x,a x*(r x*a x) ∂μ) ≤
      (∫⁻ x,(a x)^2 ∂μ)^(1/2:ℝ) *
      (∫⁻ x,(r x*a x)^2 ∂μ)^(1/2:ℝ) := by
  have H := ENNReal.lintegral_mul_norm_pow_le
    (f:=fun x => (a x)^2) (g:=fun x => (r x*a x)^2)
    (ha.pow_const (2:ℕ)) ((hr.mul ha).pow_const (2:ℕ))
    (p:=1/2) (q:=1/2) (by norm_num) (by norm_num) (by norm_num)
  simpa only [sq_rpow_half] using H

/-- The order of the moment is its weight exponent, not the Sobolev
exponent. Thus m=1 means the squared H^(1/2) seminorm. -/
def realSpectralMoment {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (ρ b : A → ℝ) (m : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal ((ρ x)^m * (b x)^2) ∂μ

theorem realSpectralMoment_one_le {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (ρ b : A → ℝ)
    (hρ : AEMeasurable ρ μ) (hb : AEMeasurable b μ)
    (hρ0 : ∀ x,0 ≤ ρ x) (hb0 : ∀ x,0 ≤ b x) :
    realSpectralMoment μ ρ b 1 ≤
      (realSpectralMoment μ ρ b 0)^(1/2:ℝ) *
        (realSpectralMoment μ ρ b 2)^(1/2:ℝ) := by
  let a (x : A) := ENNReal.ofReal (b x)
  let r (x : A) := ENNReal.ofReal (ρ x)
  have H := spectral_half_interpolation μ a r hb.ennreal_ofReal hρ.ennreal_ofReal
  have e0 : (∫⁻ x,(a x)^2 ∂μ) = realSpectralMoment μ ρ b 0 := by
    unfold realSpectralMoment
    apply lintegral_congr
    intro x
    simp only [pow_zero,one_mul,a,ENNReal.ofReal_pow (hb0 x)]
  have e1 : (∫⁻ x,a x*(r x*a x) ∂μ) = realSpectralMoment μ ρ b 1 := by
    unfold realSpectralMoment
    apply lintegral_congr
    intro x
    dsimp [a,r]
    rw [← ENNReal.ofReal_mul (hρ0 x),← ENNReal.ofReal_mul (hb0 x),pow_one]
    congr 1
    ring
  have e2 : (∫⁻ x,(r x*a x)^2 ∂μ) = realSpectralMoment μ ρ b 2 := by
    unfold realSpectralMoment
    apply lintegral_congr
    intro x
    dsimp [a,r]
    rw [← ENNReal.ofReal_mul (hρ0 x),
      ← ENNReal.ofReal_pow (mul_nonneg (hρ0 x) (hb0 x))]
    congr 1
    ring
  rwa [e0,e1,e2] at H

/-- This is exactly the original full-volume MMSM Fourier charge.
No additional infrared or mean-zero condition is imposed on R^d. -/
theorem wholeSq_one_interpolation (d : ℕ) (u : Field (euclidean d)) :
    wholeSq d 1 u ≤
      (ENNReal.ofReal (‖u‖^2))^(1/2:ℝ) * (wholeSq d 2 u)^(1/2:ℝ) := by
  let ρ (ξ : Vec d) := 2*Real.pi*‖ξ‖
  let b (ξ : Vec d) := ‖wholeFourier d u ξ‖
  have hρ : Continuous ρ := by unfold ρ; fun_prop
  have hb : AEMeasurable b (volume : Measure (Vec d)) :=
    (wholeFourier d u).aestronglyMeasurable.norm.aemeasurable
  have H := realSpectralMoment_one_le (volume : Measure (Vec d)) ρ b
    hρ.measurable.aemeasurable hb
    (fun ξ => by dsimp [ρ]; positivity) (fun _ => norm_nonneg _)
  have h0 : realSpectralMoment volume ρ b 0 = ENNReal.ofReal (‖u‖^2) := by
    unfold realSpectralMoment
    simp only [pow_zero,one_mul,b]
    rw [lp2_sq_lintegral,wholeFourier_norm_eq]
  rw [h0] at H
  exact H

/-- The scalar exponents in the low/high frequency layer-cake proof.
The identity alpha*(p-2)=2*s is why integration of the high-frequency
tail yields the strong endpoint rather than only a weak Lp estimate. -/
theorem FourierSobolev_exponents (d s : ℝ) (hs : 0 < s) (h : 2*s < d) :
    let α := (d-2*s)/2
    let p := 2*d/(d-2*s)
    0 < α ∧ 2 < p ∧ α*(p-2) = 2*s := by
  dsimp
  have hden : 0 < d-2*s := sub_pos.mpr h
  refine ⟨by linarith,?_,?_⟩
  · apply (lt_div_iff₀ hden).2
    linarith
  · field_simp [hden.ne']
    <;> ring

theorem FourierSobolev_midpoint_exponent (d : ℕ) (hd : 2 ≤ d) :
    2*(d:ℝ)/((d:ℝ)-2*((d:ℝ)-1)/2) = 2*(d:ℝ) := by
  have hd' : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have he : (d:ℝ)-2*((d:ℝ)-1)/2 = 1 := by ring
  rw [he,div_one]

theorem FourierSobolev_half_exponent (d : ℕ) :
    2*(d:ℝ)/((d:ℝ)-2*(1/2:ℝ)) = 2*(d:ℝ)/((d:ℝ)-1) := by
  norm_num

/-- Scalar handoff of the spatial estimates. U and W are the
physical L^(2d) and L^(2d/(d-1)) norms, X the gradient L² norm,
Y the relative L² norm and M the squared midpoint Fourier norm.
The embedding and physical Holder pairing themselves must be supplied. -/
theorem serrin_spatial_of_embeddings
    {N U W X Y M C₁ C₂ : ℝ}
    (hU0 : 0 ≤ U) (hW0 : 0 ≤ W) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hU : U ≤ C₁*Real.sqrt M)
    (hW : W ≤ C₂*Real.sqrt (Y*X))
    (hN : |N| ≤ U*W*X) :
    2*N ≤ 2*(C₁*C₂)*Real.sqrt M*X*Real.sqrt (Y*X) := by
  have hUW : U*W ≤ (C₁*Real.sqrt M)*(C₂*Real.sqrt (Y*X)) :=
    mul_le_mul hU hW hW0 (mul_nonneg hC₁ (Real.sqrt_nonneg _))
  have h := (le_abs_self N).trans
    (hN.trans (mul_le_mul_of_nonneg_right hUW hX))
  calc
    2*N ≤ 2*((C₁*Real.sqrt M)*(C₂*Real.sqrt (Y*X))*X) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

/-- The energy interpolation is also the exact fourth-power bound
needed in time. No time continuity of the gradients is required. -/
theorem energy_interpolation_fourth {W C Y X : ℝ}
    (hW0 : 0 ≤ W) (hC : 0 ≤ C) (hY : 0 ≤ Y) (hX : 0 ≤ X)
    (hW : W ≤ C*Real.sqrt (Y*X)) :
    W^4 ≤ C^4*Y^2*X^2 := by
  calc
    _ ≤ (C*Real.sqrt (Y*X))^4 := by gcongr
    _ = _ := by
      rw [mul_pow,show (Real.sqrt (Y*X))^4 = (Y*X)^2 by
        calc
          _ = ((Real.sqrt (Y*X))^2)^2 := by ring
          _ = _ := by rw [Real.sq_sqrt (mul_nonneg hY hX)]]
      ring

#check @spectral_half_interpolation
#check @realSpectralMoment_one_le
#check @wholeSq_one_interpolation
#check @FourierSobolev_exponents
#check @serrin_spatial_of_embeddings
#check @energy_interpolation_fourth

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
