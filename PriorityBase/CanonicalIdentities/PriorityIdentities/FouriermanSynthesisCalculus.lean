import PriorityIdentities.FouriermanPhysicalEvolution

namespace Mejor.Fourierman
open MeasureTheory Set Filter FourierTransform UnitAddTorus
open scoped ENNReal FourierTransform Topology InnerProductSpace ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)
local notation "V" => EuclideanSpace ℂ (Fin d)

section Synthesis
variable {G E : Type*} [MeasurableSpace G] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μ : Measure G) (freq : G → EuclideanSpace ℝ (Fin d)) (hm : Measurable freq)

/-- Inverse Fourier synthesis in physical coordinates. The measure can
be counting on lattice frequencies or Lebesgue on Euclidean frequencies. -/
def fouriermanSynthesis (F : G → E) (x : X) : E := ∫ ξ, 𝐞 (inner ℝ (freq ξ) x) • F ξ ∂μ

include hm in
theorem fourierman_phase_integrable {F : G → E} (hF : Integrable F μ) (x : X) :
    Integrable (fun ξ => 𝐞 (inner ℝ (freq ξ) x) • F ξ) μ := by
  apply hF.norm.mono' _ (Eventually.of_forall (fun ξ => (Circle.norm_smul _ _).le))
  simp_rw [Circle.smul_def,Real.fourierChar_apply]
  apply AEStronglyMeasurable.fun_smul _ hF.1
  apply Measurable.aestronglyMeasurable
  fun_prop

include hm in
set_option maxHeartbeats 1500000 in
/-- Every principal coordinate derivative of the synthesis uses the
physical wavevector with phase normalization 2π. -/
theorem fourierman_synthesis_partial {F : G → E} (hF : Integrable F μ)
    (h₁ : Integrable (fun ξ => ‖freq ξ‖ * ‖F ξ‖) μ) (j : Fin d) (x : X) :
    fderiv ℝ (fouriermanSynthesis μ freq F) x (EuclideanSpace.single j 1) =
      fouriermanSynthesis μ freq (fun ξ => (Complex.I * fouriermanWave (freq ξ).ofLp j) • F ξ) x := by
  let L : X →L[ℝ] X →L[ℝ] ℝ := -(innerSL ℝ)
  let A := fun (x : X) ξ => 𝐞 (-L (freq ξ) x) • F ξ
  let D := fun (x : X) ξ => 𝐞 (-L (freq ξ) x) • VectorFourier.fourierSMulRight L (fun _ => F ξ) (freq ξ)
  let B := fun ξ => (2*Real.pi*‖L‖) * (‖freq ξ‖*‖F ξ‖)
  have he (z : X) : A z = fun ξ => 𝐞 (inner ℝ (freq ξ) z) • F ξ := by
    funext ξ
    simp only [A,L,neg_apply,neg_neg]
    rfl
  have hi (z : X) : Integrable (A z) μ := he z ▸ fourierman_phase_integrable μ freq hm hF z
  have hmD : AEStronglyMeasurable (D x) μ := by
    dsimp only [D]
    simp_rw [Circle.smul_def,Real.fourierChar_apply]
    apply AEStronglyMeasurable.fun_smul
    · apply Measurable.aestronglyMeasurable
      fun_prop
    dsimp only [VectorFourier.fourierSMulRight]
    apply AEStronglyMeasurable.fun_const_smul
    have cont : Continuous (fun z : (X →L[ℝ] ℝ) × E => z.1.smulRight z.2) := (ContinuousLinearMap.smulRightL ℝ X E).continuous₂
    exact cont.comp_aestronglyMeasurable ((L.continuous.measurable.comp hm).aestronglyMeasurable.prodMk hF.1)
  have bound (z : X) (ξ : G) : ‖D z ξ‖ ≤ B ξ := by
    dsimp only [D]
    change ‖((𝐞 (-L (freq ξ) z) : Circle) : ℂ) • VectorFourier.fourierSMulRight L (fun _ => F ξ) (freq ξ)‖ ≤ B ξ
    rw [norm_smul,Circle.norm_coe,one_mul]
    simpa only [B,mul_assoc] using VectorFourier.norm_fourierSMulRight_le L (fun _ => F ξ) (freq ξ)
  have hB : Integrable B μ := h₁.const_mul _
  have hD : HasFDerivAt (fun z => ∫ ξ, A z ξ ∂μ) (∫ ξ, D x ξ ∂μ) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x zero_lt_one)
      (Eventually.of_forall (fun z => (hi z).1)) (hi x) hmD
      (Eventually.of_forall fun ξ z _ => bound z ξ) hB
      (Eventually.of_forall fun ξ z _ => VectorFourier.hasFDerivAt_fourierChar_smul L (fun _ => F ξ) (freq ξ) z)
  have eqn : (fun z => ∫ ξ, A z ξ ∂μ) = fouriermanSynthesis μ freq F := by funext z; rw [he z]; rfl
  rw [← eqn,hD.fderiv,ContinuousLinearMap.integral_apply (hB.mono' hmD (Eventually.of_forall (bound x)))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ξ
  have hl (z v : X) : L z v = -(inner ℝ z v) := rfl
  simp only [D,smul_apply,VectorFourier.fourierSMulRight_apply,hl,neg_neg,Circle.smul_def,
    EuclideanSpace.inner_single_right]
  have hw : fouriermanWave (freq ξ).ofLp j = 2 * (Real.pi : ℂ) * (freq ξ j : ℂ) := by
    simp [fouriermanWave,PiLp.smul_apply,Complex.real_smul]
  rw [hw]
  simp only [one_mul,starRingEnd_apply,star_trivial,RCLike.real_smul_eq_coe_smul (K := ℂ) _ (F ξ),smul_smul]
  congr 1
  push_cast
  ring_nf
  rfl

end Synthesis

section FourierAlgebra
variable {G E H Y : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant] (freq : G → EuclideanSpace ℝ (Fin d)) (hm : Measurable freq)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

include hm in
/-- Fourier synthesis takes a measured convolution to the pointwise
bilinear product for both Lebesgue and lattice counting measure. -/
theorem fourierman_synthesis_convolution (hsub : ∀ a b, freq (a-b) = freq a - freq b)
    (L : E →L[ℂ] H →L[ℂ] Y) {F : G → E} {J : G → H} (hF : Integrable F μ) (hJ : Integrable J μ) (x : X) :
    fouriermanSynthesis μ freq (convolution F J L μ) x =
      L (fouriermanSynthesis μ freq F x) (fouriermanSynthesis μ freq J x) := by
  let χ := fun ξ => 𝐞 (inner ℝ (freq ξ) x)
  let f := fun ξ => χ ξ • F ξ
  let g := fun ξ => χ ξ • J ξ
  have he (ξ y : G) : χ y * χ (ξ-y) = χ ξ := by
    change 𝐞 _ * 𝐞 _ = 𝐞 _
    rw [← AddChar.map_add_eq_mul,hsub,inner_sub_left,add_sub_cancel]
  have eqn (ξ : G) : χ ξ • convolution F J L μ ξ = convolution f g L μ ξ := by
    simp only [convolution_def,f,g,Circle.smul_def,← integral_smul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    change (χ ξ : ℂ) • L (F y) (J (ξ-y)) = L ((χ y : ℂ) • F y) ((χ (ξ-y) : ℂ) • J (ξ-y))
    simp only [map_smul,smul_apply,smul_smul]
    simpa only [Circle.coe_mul,mul_comm] using congrArg (fun z : Circle => (z : ℂ) • L (F y) (J (ξ-y))) (he ξ y).symm
  change (∫ ξ, χ ξ • convolution F J L μ ξ ∂μ) = _
  simp_rw [eqn]
  exact integral_convolution L (fourierman_phase_integrable μ freq hm hF x) (fourierman_phase_integrable μ freq hm hJ x)

end FourierAlgebra

end
end Mejor.Fourierman

#print axioms Mejor.Fourierman.fourierman_synthesis_partial
#print axioms Mejor.Fourierman.fourierman_synthesis_convolution
