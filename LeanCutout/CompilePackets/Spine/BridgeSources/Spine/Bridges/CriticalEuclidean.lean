import Spine.Bridges.CriticalMetric
import Spine.Bridges.KineticFourier
import Spine.Bridges.HomogeneousDiagonal
namespace AttackOnStokes.Bridges.CriticalEuclidean
open MeasureTheory Set FourierTrace FourierProjection StokesSpectrum SpectralInterpolation CriticalMetric
open scoped ENNReal InnerProductSpace ComplexConjugate
noncomputable section

theorem transverse {n : ℕ} {α : Type*} [MeasurableSpace α] (M : Model n α) (r : ℝ) (u : H M) :
    ∀ᵐ ξ ∂M.μ, ⟪FluxEnergy.wave (M.coord ξ),coefficients M r u ξ⟫_ℂ=0 := by
  filter_upwards [u.2] with ξ h
  have E : FluxEnergy.wave (M.coord ξ) = (2*Real.pi) • direction M ξ := by ext i; simp [FluxEnergy.wave,direction,Complex.real_smul]
  rw [E,coefficients]
  have zero : ⟪direction M ξ,u.1 ξ⟫_ℂ=0 := (inner_direction M ξ _).trans h.2
  rw [← algebraMap_smul ℂ (2*Real.pi) (direction M ξ),← algebraMap_smul ℂ (M.m ξ^(-r/2)) (u.1 ξ),inner_smul_left,inner_smul_right,zero,mul_zero,mul_zero]

theorem real_diagonal {E : Type*} [NormedAddCommGroup E] (c e : ℝ) (u v : E)
    (h : ‖e‖ₑ^2 ≤ ENNReal.ofReal c * ‖u‖ₑ^2 * (‖v‖ₑ^2)^2) :
    -e ≤ Real.sqrt c*‖u‖*‖v‖^2 := by
  have C : (ENNReal.ofReal c).toReal = (Real.sqrt c)^2 := by
    rcases le_total 0 c with hc|hc
    · rw [ENNReal.toReal_ofReal hc,Real.sq_sqrt hc]
    · rw [ENNReal.ofReal_of_nonpos hc,Real.sqrt_eq_zero_of_nonpos hc]; simp
  have H := ENNReal.toReal_mono (by finiteness) h
  simp only [ENNReal.toReal_pow,ENNReal.toReal_mul,toReal_enorm,C] at H
  apply (neg_le_abs _).trans
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [← Real.norm_eq_abs,mul_pow,mul_pow]; nlinarith only [H]

variable (q : ℕ)
abbrev M := FourierTrace.euclidean (q+2)
abbrev uRaw (u : H (M q)) := coefficients (M q) ((q:ℝ)/2+1) u
abbrev adv (u : H (M q)) := SpatialFlux.Euclidean.B q (middle (M q) u) (middle (M q) u)
abbrev read (u : H (M q)) := ProjectedTensor.integral volume (SpatialFlux.Euclidean.k q) (uRaw q u) (uRaw q u)

theorem read_B (u : H (M q)) : coefficients (M q) ((q:ℝ)/2-1) (adv q u) =ᵐ[volume] read q u := by
  have he : SpatialFlux.Euclidean.raw q (middle (M q) u)=ᵐ[volume] uRaw q u := by
    change coefficients _ (((q:ℝ)+1)/2) _ =ᵐ[volume] _
    rw [show ((q:ℝ)+1)/2 = (q:ℝ)/2 + 1/2 by ring]; exact read_middle _ _ _
  apply (SpatialFlux.Euclidean.coefficients_B q _ _).trans
  exact .of_forall fun z => FluxAlgebra.congr_ae volume (SpatialFlux.Euclidean.k q) he he z

theorem pairing (W : Radius (M q)) (u : H (M q)) :
    ⟪Q W q (adv q u),Q W q u⟫_ℝ = ∫ z, W.ρ z^q * ⟪read q u z,uRaw q u z⟫_ℝ := by
  apply (duality W q _ _).trans
  apply integral_congr_ae; filter_upwards [read_B q u] with z h; rw [h]

theorem cancellation (u : H (M q)) :
    ⟪Q (kinetic (M q)) q (adv q u),Q (kinetic (M q)) q u⟫_ℝ=0 := by
  rw [pairing]; simp only [kinetic,one_pow,one_mul]
  apply KineticFourier.euclidean q (uRaw q u) (FluxNorm.raw_measurable _ _ _) (FluxNorm.raw_reality _ _ _) (transverse _ _ _)
  · apply ne_top_of_le_ne_top (by finiteness : ‖u‖ₑ^2 ≠ ⊤)
    exact energy_le (nativeRadius (M q)) (q+1) _ (by push_cast; linarith) u
  · apply ne_top_of_le_ne_top (by finiteness : ‖u‖ₑ^2 ≠ ⊤)
    exact energy_le (nativeRadius (M q)) 2 _ (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) q]) u

theorem physical_length (z : Euclidean (q+2)) : (physical (M q) true).ρ z = CriticalKernel.length z := by
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by unfold CriticalKernel.length; positivity)).mp
  change (Real.sqrt (1+4*Real.pi^2*‖z‖^2-1))^2 = (2*Real.pi*‖z‖)^2
  rw [Real.sq_sqrt (by nlinarith [show 0 ≤ 4*Real.pi^2*‖z‖^2 by positivity])]; ring

/-- The diagonal estimate on the actual Euclidean chart with the dossier
kernel constant. The integer d counts excess dimensions above three. -/
theorem critical (d : ℕ) (u : H (M (d+1))) :
    let m := M (d+1)
    let W := physical m true
    (-⟪Q W (d+1) (adv (d+1) u),Q W (d+1) u⟫_ℝ) ≤ Real.sqrt (CriticalKernel.constantSq d) *
      ‖Q W (d+1) (J m u)‖ * ‖G m true (Q W (d+1) u)‖^2 := by
  intro m W
  let f := uRaw (d+1) u
  have ρeq : W.ρ=CriticalKernel.length := funext (physical_length (d+1))
  have low : SobolevProduct.energy volume CriticalKernel.length (d+1) (fun z => ‖f z‖ₑ) = ‖Q W (d+1) (J m u)‖ₑ^2 := by
    rw [← ρeq]; exact raw_low W (d+1) u
  have high : SobolevProduct.energy volume CriticalKernel.length (d+3) (fun z => ‖f z‖ₑ) = ‖G m true (Q W (d+1) u)‖ₑ^2 := by
    rw [← ρeq]; exact raw_high true (d+1) u
  have H := HomogeneousDiagonal.euclidean d f (FluxNorm.raw_measurable _ _ _)
    (by dsimp only; rw [low]; finiteness) (by dsimp only; rw [high]; finiteness)
  have stab := H.2
  change ‖HomogeneousDiagonal.pairing volume CriticalKernel.length (d+1) (SpatialFlux.Euclidean.k (d+1)) f‖ₑ^2 ≤ _ at stab
  dsimp only at stab
  rw [low,high] at stab
  rw [pairing,ρeq]; exact real_diagonal _ _ _ _ stab

#print axioms cancellation
#print axioms critical
end
end AttackOnStokes.Bridges.CriticalEuclidean