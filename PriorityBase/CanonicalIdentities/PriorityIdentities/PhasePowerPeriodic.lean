import Spine.Bridges.D2_TORUS
import PriorityIdentities.PhasePower

/-! A Hermitian unit-modulus lattice multiplier on a finite-dimensional torus
preserves the physical smooth solenoidal mean-zero class and every projected
Fourier power. No frequency cutoff or regularity of the multiplier is needed. -/

namespace PriorityBase.PhasePower.Periodic

open ModifiedNSE AttackOnStokes.Bridges.D2_TORUS
open MeasureTheory UnitAddTorus
open scoped BigOperators ContDiff InnerProductSpace

noncomputable section
variable {d : ℕ}

/-- The real torus field obtained by multiplying each velocity mode by its phase
and synthesizing the resulting coefficients. -/
def phaseField (phase : Mode d → ℂ) (u : Physical.Field d) : Physical.Field d :=
  PhysicalFourierSynthesis.field (fun k i => phase k * Physical.coeff u k i)

/-- Spatial smoothness in the native quotient coordinates for a periodic field. -/
abbrev Smooth (u : Physical.Field d) : Prop :=
  ContDiff ℝ ∞ (fun x : ModifiedNSE.Periodic.Space d => u (ModifiedNSE.Periodic.quotientPoint x))

private theorem phase_moments (phase : Mode d → ℂ) (unit : ∀ k, ‖phase k‖ = 1)
    {u : Physical.Field d} (hu : Smooth u) (i : Fin d) (m : ℕ) :
    Summable (fun k => LatticeMoments.wienerWeight m k * ‖phase k * Physical.coeff u k i‖) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  have smoothComponent := Complex.ofRealCLM.contDiff.comp
    ((EuclideanSpace.proj i : ModifiedNSE.Periodic.Space d →L[ℝ] ℝ).contDiff.comp (hu.comp e.contDiff))
  obtain ⟨C, bound⟩ := DimensionInitial.scalar_coefficient_power_bound
    (fun x : ModifiedNSE.Periodic.Torus d => ((u x i : ℝ) : ℂ)) smoothComponent (m + (d + 1))
  simpa only [norm_mul, unit, one_mul] using
    LatticeMoments.moment_summable_of_power_bound (fun k => Physical.coeff u k i) m C bound

private theorem coeff_reality (u : Physical.Field d) (k : Mode d) (i : Fin d) :
    Physical.coeff u (-k) i = star (Physical.coeff u k i) := by
  unfold Physical.coeff mFourierCoeff
  simp only [neg_neg, smul_eq_mul, Complex.star_def]
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp [mFourier_neg]

/-- Every smooth real periodic field has a smooth real phase transform with the
stated Haar coefficients, including fields with nonzero mean or divergence. -/
theorem phaseField_smooth_coeff (phase : Mode d → ℂ) (unit : ∀ k, ‖phase k‖ = 1)
    (hermitian : ∀ k, phase (-k) = star (phase k))
    {u : Physical.Field d} (hu : Smooth u) :
    Smooth (phaseField phase u) ∧
      Physical.coeff (phaseField phase u) = fun k i => phase k * Physical.coeff u k i := by
  have hm := phase_moments phase unit hu
  refine ⟨PhysicalFourierSynthesis.field_contDiff _ hm, ?_⟩
  funext k i
  let c := fun j => phase j * Physical.coeff u j i
  have hs : Summable (fun j => ‖c j‖) := by
    simpa only [LatticeMoments.wienerWeight, pow_zero, one_mul] using hm i 0
  have hr (j) : c (-j) = star (c j) := by
    simp [c, hermitian, coeff_reality]
  have hw : (fun x => ((phaseField phase u x i : ℝ) : ℂ)) = wave c := by
    funext x
    change ((PhysicalFourierSynthesis.scalar c x).re : ℂ) = _
    rw [show PhysicalFourierSynthesis.scalar c x = wave c x from (wave_apply hs x).symm]
    exact wave_real hs hr x
  change mFourierCoeff (fun x => ((phaseField phase u x i : ℝ) : ℂ)) k = c k
  rw [hw, coefficient_wave hs]

private theorem phase_constraint (phase : Mode d → ℂ) (unit : ∀ k, ‖phase k‖ = 1)
    (hermitian : ∀ k, phase (-k) = star (phase k))
    {u : Physical.Field d} (hu : ModifiedNSE.Periodic.Admissible u) :
    Primes.Constraint (fun k i => phase k * Physical.coeff u k i) := by
  obtain ⟨moments, zeroMode, reality, solenoidal⟩ := physical_constrained hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m i
    simpa only [norm_mul, unit, one_mul] using moments m i
  · intro i
    change phase 0 * Physical.coeff u 0 i = 0
    rw [zeroMode, mul_zero]
  · intro k i
    change phase (-k) * Physical.coeff u (-k) i = star (phase k * Physical.coeff u k i)
    rw [hermitian, reality, star_mul, mul_comm]
  · intro k
    calc
      _ = ∑ i, phase k * ((k i : ℂ) * Physical.coeff u k i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [← Finset.mul_sum, solenoidal, mul_zero]

/-- The synthesized field is smooth on the Euclidean lift of the torus, has
zero divergence and mean, and has exactly the prescribed Haar coefficients. -/
theorem phaseField_spec (phase : Mode d → ℂ) (unit : ∀ k, ‖phase k‖ = 1)
    (hermitian : ∀ k, phase (-k) = star (phase k))
    {u : Physical.Field d} (hu : ModifiedNSE.Periodic.Admissible u) :
    ModifiedNSE.Periodic.Admissible (phaseField phase u) ∧
      Physical.coeff (phaseField phase u) = fun k i => phase k * Physical.coeff u k i := by
  have hc := phase_constraint phase unit hermitian hu
  exact ⟨reconstructed_admissible hc, reconstructed_coeff hc⟩

/-- At each lattice mode, every complex-linear observation of the vector
coefficient has the same squared norm after the physical phase action. -/
theorem phaseField_projected_power {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (phase : Mode d → ℂ) (unit : ∀ k, ‖phase k‖ = 1)
    (hermitian : ∀ k, phase (-k) = star (phase k))
    {u : Physical.Field d} (hu : Smooth u)
    (k : Mode d) (P : (Fin d → ℂ) →ₗ[ℂ] F) :
    ‖P (Physical.coeff (phaseField phase u) k)‖ ^ 2 = ‖P (Physical.coeff u k)‖ ^ 2 := by
  rw [(phaseField_smooth_coeff phase unit hermitian hu).2]
  change ‖P (phase k • Physical.coeff u k)‖ ^ 2 = _
  exact projected_power_smul P (unit k) _

/-- Two fields acted on by the same phase retain their complex cross-spectrum,
even when the two Fourier observations are different. -/
theorem phaseField_projected_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (phase : Mode d → ℂ) (unit : ∀ k, ‖phase k‖ = 1)
    (hermitian : ∀ k, phase (-k) = star (phase k))
    {u v : Physical.Field d} (hu : Smooth u) (hv : Smooth v) (k : Mode d)
    (P Q : (Fin d → ℂ) →ₗ[ℂ] F) :
    ⟪P (Physical.coeff (phaseField phase u) k), Q (Physical.coeff (phaseField phase v) k)⟫_ℂ =
      ⟪P (Physical.coeff u k), Q (Physical.coeff v k)⟫_ℂ := by
  rw [(phaseField_smooth_coeff phase unit hermitian hu).2,
      (phaseField_smooth_coeff phase unit hermitian hv).2]
  change ⟪P (phase k • Physical.coeff u k), Q (phase k • Physical.coeff v k)⟫_ℂ = _
  exact projected_inner_smul P Q (unit k) _ _

end
end PriorityBase.PhasePower.Periodic
