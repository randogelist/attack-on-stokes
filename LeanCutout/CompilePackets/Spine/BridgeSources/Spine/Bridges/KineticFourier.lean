import Spine.Bridges.KineticCancellation
import Spine.Bridges.SpectralInterpolation
namespace AttackOnStokes.Bridges.KineticFourier
open MeasureTheory Set FourierTrace FourierProjection ProjectedTensor SobolevProduct FluxEnergy
open scoped ENNReal InnerProductSpace ComplexConjugate
noncomputable section

private theorem factor_one {ρ : ℝ} (h : 1 ≤ ρ) (j : ℕ) : 1 ≤ factor j ρ := by
  change 1 ≤ ENNReal.ofReal (Real.sqrt (ρ^j))
  exact_mod_cast ENNReal.ofReal_le_ofReal (show 1 ≤ Real.sqrt (ρ^j) by
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using one_le_pow₀ h (n:=j)))

set_option maxHeartbeats 800000 in
private theorem calibrated {n j : ℕ} {Ω : Type*} [NormedAddCommGroup Ω] [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω]
    (μ : Measure Ω) [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant] [μ.IsNegInvariant]
    (ρ : Ω → ℝ) (k u : Ω → Velocity n) (hρ : ∀ z, 1 ≤ ρ z) (hk : Measurable k) (hu : Measurable u)
    (len : ∀ z, ‖k z‖ ≤ ρ z) (sub : ∀ a z,k (z-a)=k z-k a) (kr : ∀ z,conjugate n (k z)=k z)
    (hr : ∀ᵐ a ∂μ, u (-a)=conjugate n (u a)) (ht : ∀ᵐ z ∂μ, ⟪k z,u z⟫_ℂ=0)
    (henv : energy μ ρ j (envelope μ (fun x => ‖u x‖ₑ) (fun x => ‖u x‖ₑ)) ≠ ⊤)
    (high : energy μ ρ 2 (fun x => ‖u x‖ₑ) ≠ ⊤) :
    (∫ z,⟪ProjectedTensor.integral μ k u u z,u z⟫_ℝ ∂μ)=0 := by
  have F (z : Ω) : factor 2 (ρ z) = ENNReal.ofReal (ρ z) := by
    simp [factor,Real.sqrt_sq (zero_le_one.trans (hρ z))]
  have L (z : Ω) : ‖k z‖ₑ ≤ factor 2 (ρ z) := by
    rw [F,← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (len _)
  have noTop (e : ℕ) (f : Ω → ℝ≥0∞) (hf : energy μ ρ e f ≠ ⊤) : (∫⁻ z, (f z)^2 ∂μ) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hf; apply lintegral_mono; intro z
    exact pow_le_pow_left' (le_mul_of_one_le_left' (factor_one (hρ z) e)) _
  have mem : MemLp u 2 μ := by
    refine ⟨hu.aestronglyMeasurable,?_⟩
    by_contra! h
    have H := noTop 2 (fun x => ‖u x‖ₑ) high
    rw [← FluxNorm.square μ u,top_unique h] at H; simp at H
  apply KineticCancellation.zero μ sub kr mem hr ht
  apply KineticCancellation.integrable_trilinear μ hk hu (noTop j _ henv)
  apply ne_top_of_le_ne_top high; apply lintegral_mono; intro z
  change (‖k z‖ₑ * ‖u z‖ₑ)^2 ≤ (factor 2 (ρ z)*‖u z‖ₑ)^2
  gcongr; exact L z

/-- Ordinary kinetic energy cancellation on ℝⁿ, including at the critical
two-dimensional endpoint. Both spatial norms are finite on the Hˢ⁺¹ slices. -/
theorem euclidean (d : ℕ) (u : Euclidean (d+2) → Velocity (d+2)) (hu : Measurable u)
    (hr : ∀ᵐ z, u (-z)=conjugate _ (u z)) (ht : ∀ᵐ z : Euclidean (d+2), ⟪wave z,u z⟫_ℂ=0)
    (mid : energy volume bessel (d+1) (fun x => ‖u x‖ₑ)≠⊤)
    (high : energy volume bessel 2 (fun x => ‖u x‖ₑ)≠⊤) :
    (∫ z, ⟪ProjectedTensor.integral volume (fun z : Euclidean (d+2) => wave z) u u z,u z⟫_ℝ)=0 := by
  obtain ⟨D,hD,h⟩ := SobolevProduct.euclidean d
  apply calibrated volume bessel (fun z : Euclidean (d+2) => wave z) u _ _ hu _ _ (fun z => SpatialFlux.wave_real z) hr ht
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hD mid) mid) (h _ _ hu.enorm hu.enorm)) high
  · intro z; unfold bessel; apply (Real.le_sqrt (by norm_num) (by positivity)).mpr; nlinarith [sq_nonneg ‖z‖,sq_nonneg Real.pi,mul_nonneg (sq_nonneg Real.pi) (sq_nonneg ‖z‖)]
  · apply (PiLp.continuous_toLp 2 _).measurable.comp; apply measurable_pi_lambda; intro i
    exact Complex.continuous_ofReal.measurable.comp (measurable_const.mul (PiLp.continuous_apply 2 _ i).measurable)
  · intro z; unfold bessel; apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    rw [square_wave,← EuclideanSpace.real_norm_sq_eq]; linarith
  · intro a z; ext i; simp [wave,mul_sub]

/-- Ordinary kinetic energy cancellation for both unit-lattice Sobolev metrics,
including the mean-zero homogeneous lattice at dimension two. -/
theorem periodic (d : ℕ) (hom : Bool) (u : (Fin (d+2) → ℤ) → Velocity (d+2))
    (hr : ∀ᵐ z ∂Measure.count, u (-z)=conjugate _ (u z))
    (ht : ∀ᵐ z ∂Measure.count, ⟪SpatialFlux.Periodic.k d z,u z⟫_ℂ=0)
    (mid : energy Measure.count (latticeRadius hom) (d+1) (fun x => ‖u x‖ₑ)≠⊤)
    (high : energy Measure.count (latticeRadius hom) 2 (fun x => ‖u x‖ₑ)≠⊤) :
    (∫ z, ⟪ProjectedTensor.integral Measure.count (SpatialFlux.Periodic.k d) u u z,u z⟫_ℝ ∂Measure.count)=0 := by
  obtain ⟨D,hD,h⟩ := SobolevProduct.periodic d hom
  apply calibrated Measure.count (latticeRadius hom) (SpatialFlux.Periodic.k d) u _ (measurable_of_countable _) (measurable_of_countable _) _ _ (fun _ => SpatialFlux.wave_real _) hr ht
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hD mid) mid) (h _ _ (measurable_of_countable _) (measurable_of_countable _))) high
  · intro z; unfold latticeRadius; split
    · rename_i hz
      have hh := (FourierTrace.periodic (d+2) true).one_le (⟨z,hz.2⟩ : FourierTrace.Lattice (d+2))
      change 1 ≤ (if true then 0 else 1) + 4*Real.pi^2*∑ i, (z i : ℝ)^2 at hh
      simp only [if_true,zero_add] at hh
      apply (Real.le_sqrt (by norm_num) (by positivity)).mpr; simpa using hh
    · apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
      have H : 0 ≤ 4*Real.pi^2*∑ i, (z i : ℝ)^2 := by positivity
      linarith
  · intro z; unfold latticeRadius; split
    · apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr; rw [square_wave]
    · apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr; rw [square_wave]; linarith
  · intro a z; ext i; simp [SpatialFlux.Periodic.k,wave,mul_sub]

#print axioms euclidean
#print axioms periodic
end
end AttackOnStokes.Bridges.KineticFourier