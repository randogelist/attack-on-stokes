import PriorityIdentities.FourierPhasePower
import PriorityIdentities.PhasePower

/-! Odd angles act on real Schwartz fields by Hermitian Fourier reconstruction.
Two fields twisted by the same angle have identical projected cross-spectra. -/

open MeasureTheory FourierTransform MethbokeAddon PriorityBase.FourierPhasePower
open scoped FourierTransform SchwartzMap InnerProductSpace ComplexConjugate

namespace PriorityBase.PhasePower.Euclidean

noncomputable section

variable {d m : ℕ}

private def complexify (m : ℕ) : Space m →L[ℝ] Fiber m :=
  ({ toFun := fun v => WithLp.toLp 2 (fun i => (v i : ℂ))
     map_add' := by intro v w; ext i; simp
     map_smul' := by intro c v; ext i; simp } : Space m →ₗ[ℝ] Fiber m).toContinuousLinearMap

private def realPart (m : ℕ) : Fiber m →L[ℝ] Space m :=
  ({ toFun := fun v => WithLp.toLp 2 (fun i => (v i).re)
     map_add' := by intro v w; ext i; simp
     map_smul' := by intro c v; ext i; simp } : Fiber m →ₗ[ℝ] Space m).toContinuousLinearMap

/-- View the real physical field as a complex Schwartz field before Fourier analysis. -/
def complexField (u : 𝓢(Space d, Space m)) : 𝓢(Space d, Fiber m) :=
  SchwartzMap.postcompCLM (complexify m) u

/-- Real part of the actual inverse Fourier reconstruction. For an odd angle the
complexification theorem below recovers the entire inverse transform. -/
def realPhaseSlice (θ : Space d → ℝ)
    (hθ : Function.HasTemperateGrowth (fun ξ => FDSN.phase (θ ξ)))
    (u : 𝓢(Space d, Space m)) : 𝓢(Space d, Space m) :=
  SchwartzMap.postcompCLM (realPart m) (euclideanPhaseSlice θ hθ (complexField u))

private def conjugation (m : ℕ) : Fiber m ≃ₗᵢ[ℝ] Fiber m :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin m => Complex.conjLIE)

private theorem conjugation_smul (c : ℂ) (z : Fiber m) :
    conjugation m (c • z) = conj c • conjugation m z := by
  ext i
  exact map_mul (starRingEnd ℂ) c (z i)

private theorem conjugation_fourier (u : Space d → Fiber m) (ξ : Space d) :
    conjugation m (𝓕 u (-ξ)) = 𝓕 (fun x => conjugation m (u x)) ξ := by
  rw [Real.fourier_eq, Real.fourier_eq]
  refine ((conjugation m).toLinearIsometry.integral_comp_comm (μ := volume) _).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  simp only [inner_neg_right, neg_neg, Circle.smul_def, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]
  exact conjugation_smul _ _

/-- Oddness of the angle preserves the real physical representative, pointwise. -/
theorem complexField_realPhaseSlice (θ : Space d → ℝ)
    (hθ : Function.HasTemperateGrowth (fun ξ => FDSN.phase (θ ξ)))
    (ho : ∀ ξ, θ (-ξ) = -θ ξ) (u : 𝓢(Space d, Space m)) :
    complexField (realPhaseSlice θ hθ u) = euclideanPhaseSlice θ hθ (complexField u) := by
  let f := complexField u
  let S : 𝓢(Space d, Fiber m) :=
    SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul ℂ ℂ).flip hθ (𝓕 f)
  have hreal : (fun x => conjugation m (f x)) = f := by
    funext x
    ext i
    exact Complex.conj_ofReal _
  have hherm (ξ : Space d) : conjugation m (S (-ξ)) = S ξ := by
    change conjugation m (FDSN.phase (θ (-ξ)) • 𝓕 f (-ξ)) = FDSN.phase (θ ξ) • 𝓕 f ξ
    rw [conjugation_smul, ho, FDSN.phase_neg, Complex.conj_conj]
    exact congrArg (FDSN.phase (θ ξ) • ·) ((conjugation_fourier f ξ).trans (by rw [hreal, ← SchwartzMap.fourier_coe]))
  have hconj : (fun ξ => conjugation m (S ξ)) =
      (S : Space d → Fiber m) ∘ (LinearIsometryEquiv.neg ℝ (E := Space d)) := by
    funext ξ
    simpa using hherm (-ξ)
  apply SchwartzMap.ext
  intro x
  have hh := conjugation_fourier (S : Space d → Fiber m) x
  rw [hconj, Real.fourier_comp_linearIsometry] at hh
  change conjugation m (𝓕 (S : Space d → Fiber m) (-x)) = 𝓕 (S : Space d → Fiber m) (-x) at hh
  rw [← Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourierInv_coe] at hh
  ext i
  exact Complex.conj_eq_iff_re.mp (congrArg (fun z : Fiber m => z i) hh)

theorem fourier_realPhaseSlice (θ : Space d → ℝ)
    (hθ : Function.HasTemperateGrowth (fun ξ => FDSN.phase (θ ξ)))
    (ho : ∀ ξ, θ (-ξ) = -θ ξ) (u : 𝓢(Space d, Space m)) (ξ : Space d) :
    𝓕 (complexField (realPhaseSlice θ hθ u)) ξ = FDSN.phase (θ ξ) • 𝓕 (complexField u) ξ := by
  rw [complexField_realPhaseSlice θ hθ ho, euclideanFourier_phaseSlice]

/-- At each frequency the two probes can be chosen independently. The complex
inner product retains their relative phase as well as their amplitudes. -/
theorem realPhaseSlice_crossSpectrum {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (P Q : Space d → Fiber m →ₗ[ℂ] F) (θ : Space d → ℝ)
    (hθ : Function.HasTemperateGrowth (fun ξ => FDSN.phase (θ ξ)))
    (ho : ∀ ξ, θ (-ξ) = -θ ξ) (u v : 𝓢(Space d, Space m)) (ξ : Space d) :
    ⟪P ξ (𝓕 (complexField (realPhaseSlice θ hθ u)) ξ),
      Q ξ (𝓕 (complexField (realPhaseSlice θ hθ v)) ξ)⟫_ℂ =
    ⟪P ξ (𝓕 (complexField u) ξ), Q ξ (𝓕 (complexField v) ξ)⟫_ℂ := by
  rw [fourier_realPhaseSlice θ hθ ho, fourier_realPhaseSlice θ hθ ho]
  exact projected_inner_smul (P ξ) (Q ξ) (FDSN.norm_phase _) _ _

theorem realPhaseSlice_projectedPower {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (P : Space d → Fiber m →ₗ[ℂ] F) (θ : Space d → ℝ)
    (hθ : Function.HasTemperateGrowth (fun ξ => FDSN.phase (θ ξ)))
    (ho : ∀ ξ, θ (-ξ) = -θ ξ) (u : 𝓢(Space d, Space m)) (ξ : Space d) :
    ‖P ξ (𝓕 (complexField (realPhaseSlice θ hθ u)) ξ)‖ ^ 2 = ‖P ξ (𝓕 (complexField u) ξ)‖ ^ 2 := by
  rw [fourier_realPhaseSlice θ hθ ho]
  exact projected_power_smul (P ξ) (FDSN.norm_phase _) _

end

end PriorityBase.PhasePower.Euclidean

#print axioms PriorityBase.PhasePower.Euclidean.complexField_realPhaseSlice
#print axioms PriorityBase.PhasePower.Euclidean.realPhaseSlice_crossSpectrum
#print axioms PriorityBase.PhasePower.Euclidean.realPhaseSlice_projectedPower
