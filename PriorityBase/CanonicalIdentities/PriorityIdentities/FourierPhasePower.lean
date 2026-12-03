import Mathlib.Analysis.Fourier.AddCircleMulti
import MethbokeAddon.FDSNR3.SchwartzPhase

/-!
# Fourier phase invariance on Euclidean space and the torus

A scalar phase preserves the power of every complex-linear polarization of a
Fourier coefficient. The Euclidean realization uses Fourier inversion on
Schwartz fields. The periodic realization uses the complete Fourier basis of
torus L², so it admits every phase profile on the lattice. Both permit any
spatial dimension and any finite number of field components. In dimension
three the native curl polarizations recover the original helical powers.
-/

open MeasureTheory MethbokeAddon
open scoped FourierTransform SchwartzMap ContDiff ComplexConjugate

namespace PriorityBase.FourierPhasePower

noncomputable section

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Fiber (m : ℕ) := EuclideanSpace ℂ (Fin m)
abbrev Mode (d : ℕ) := Fin d → ℤ

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Every complex-linear observable commutes with the phase. -/
theorem projectedPower (P : V →ₗ[ℂ] W) (θ : ℝ) (z : V) :
    ‖P (FDSN.phase θ • z)‖ ^ 2 = ‖P z‖ ^ 2 := by
  rw [map_smul, norm_smul, FDSN.norm_phase, one_mul]

/-- An odd phase preserves the conjugate symmetry of a real field's spectrum. -/
theorem preservesHermitian {K : Type*} [Neg K] {θ : K → ℝ}
    (ho : ∀ k, θ (-k) = -θ k) {c : K → ℂ} (hc : ∀ k, c (-k) = conj (c k)) (k : K) :
    FDSN.phase (θ (-k)) * c (-k) = conj (FDSN.phase (θ k) * c k) := by
  rw [ho, FDSN.phase_neg, hc, map_mul]

section Periodic

open UnitAddTorus

-- Use the normalized Haar measure of the multivariate Fourier basis.
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- Components of a periodic field with finite kinetic energy. -/
abbrev PeriodicField (d m : ℕ) := Fin m → Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))

variable {d m : ℕ}

def periodicCoeff (u : PeriodicField d m) (k : Mode d) : Fiber m :=
  WithLp.toLp 2 fun i => mFourierCoeff (u i) k

private def phaseSequence (θ : Mode d → ℝ) (c : lp (fun _ : Mode d => ℂ) 2) :
    lp (fun _ : Mode d => ℂ) 2 :=
  ⟨fun k => FDSN.phase (θ k) * c k,
    (lp.memℓp c).mono' fun k => by simp⟩

/-- Synthesize the twisted square-summable coefficients in periodic L². -/
def periodicPhaseSlice (θ : Mode d → ℝ) (u : PeriodicField d m) : PeriodicField d m :=
  fun i => (mFourierBasis (d := Fin d)).repr.symm
    (phaseSequence θ ((mFourierBasis (d := Fin d)).repr (u i)))

theorem periodicCoeff_phaseSlice (θ : Mode d → ℝ) (u : PeriodicField d m) (k : Mode d) :
    periodicCoeff (periodicPhaseSlice θ u) k = FDSN.phase (θ k) • periodicCoeff u k := by
  ext i
  change mFourierCoeff ((mFourierBasis (d := Fin d)).repr.symm _) k =
    FDSN.phase (θ k) * mFourierCoeff (u i) k
  rw [← mFourierBasis_repr, LinearIsometryEquiv.apply_symm_apply, ← mFourierBasis_repr]
  rfl

/-- Modewise polarization power on the physical torus, for an arbitrary lattice phase. -/
theorem periodic_projectedPower (P : Mode d → Fiber m →ₗ[ℂ] W)
    (θ : Mode d → ℝ) (u : PeriodicField d m) (k : Mode d) :
    ‖P k (periodicCoeff (periodicPhaseSlice θ u) k)‖ ^ 2 =
      ‖P k (periodicCoeff u k)‖ ^ 2 := by
  rw [periodicCoeff_phaseSlice, projectedPower]

/-- Conjugating a torus field conjugates and reverses its Fourier coefficients. -/
private theorem periodicCoeff_star (u : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))
    (k : Mode d) : mFourierCoeff (star u : Lp ℂ 2 volume) k = conj (mFourierCoeff u (-k)) := by
  unfold mFourierCoeff
  rw [← integral_conj, neg_neg]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star u] with x hx
  change (star u : Lp ℂ 2 volume) x = conj (u x) at hx
  simp only [smul_eq_mul, hx, map_mul, mFourier_neg]

/-- Odd lattice phases preserve the real subspace of physical periodic L². -/
theorem periodicPhaseSlice_real (θ : Mode d → ℝ) (ho : ∀ k, θ (-k) = -θ k)
    (u : PeriodicField d m) (hu : ∀ i, star (u i) = u i) (i : Fin m) :
    star (periodicPhaseSlice θ u i) = periodicPhaseSlice θ u i := by
  apply (mFourierBasis (d := Fin d)).repr.injective
  apply lp.ext
  funext k
  rw [mFourierBasis_repr, mFourierBasis_repr, periodicCoeff_star]
  have h (j : Mode d) : mFourierCoeff (periodicPhaseSlice θ u i) j =
      FDSN.phase (θ j) * mFourierCoeff (u i) j :=
    congrArg (fun z : Fiber m => z i) (periodicCoeff_phaseSlice θ u j)
  have hc := periodicCoeff_star (u i) k
  rw [hu] at hc
  change conj (mFourierCoeff (periodicPhaseSlice θ u i) (-k)) =
    mFourierCoeff (periodicPhaseSlice θ u i) k
  rw [h, h]
  rw [ho, FDSN.phase_neg, map_mul, Complex.conj_conj, ← hc]

end Periodic

section Euclidean

variable {d m : ℕ}

/-- Smooth compactly supported angles give admissible Schwartz multipliers in every dimension. -/
theorem phase_hasTemperateGrowth {θ : Space d → ℝ}
    (hs : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) :
    Function.HasTemperateGrowth (fun ξ => FDSN.phase (θ ξ)) := by
  have hs' : ContDiff ℝ ∞ (fun ξ => FDSN.phase (θ ξ) - 1) :=
    (FDSN.contDiff_phase.comp hs).sub contDiff_const
  have hc' : HasCompactSupport (fun ξ => FDSN.phase (θ ξ) - 1) :=
    hc.comp_left (g := fun r => FDSN.phase r - 1) (by simp)
  have hone : Function.HasTemperateGrowth (fun _ : Space d => (1 : ℂ)) := by fun_prop
  have hinc : Function.HasTemperateGrowth (fun ξ => FDSN.phase (θ ξ) - 1) :=
    (hc'.toSchwartzMap hs').hasTemperateGrowth
  have heq : (fun ξ => FDSN.phase (θ ξ)) =
      (fun ξ => FDSN.phase (θ ξ) - 1) + (fun _ => (1 : ℂ)) := by
    funext ξ
    simp
  rw [heq]
  exact hinc.add hone

/-- Apply a temperate phase in Fourier space and invert to a physical Schwartz field. -/
def euclideanPhaseSlice (θ : Space d → ℝ)
    (hθ : Function.HasTemperateGrowth (fun ξ => FDSN.phase (θ ξ)))
    (u : 𝓢(Space d, Fiber m)) : 𝓢(Space d, Fiber m) :=
  𝓕⁻ (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul ℂ ℂ).flip hθ (𝓕 u) :
    𝓢(Space d, Fiber m))

theorem euclideanFourier_phaseSlice (θ : Space d → ℝ)
    (hθ : Function.HasTemperateGrowth (fun ξ => FDSN.phase (θ ξ)))
    (u : 𝓢(Space d, Fiber m)) (ξ : Space d) :
    𝓕 (euclideanPhaseSlice θ hθ u) ξ = FDSN.phase (θ ξ) • 𝓕 u ξ := by
  rw [euclideanPhaseSlice, FourierTransform.fourier_fourierInv_eq]
  rfl

/-- Frequencywise polarization power on physical Euclidean Schwartz fields. -/
theorem euclidean_projectedPower (P : Space d → Fiber m →ₗ[ℂ] W)
    (θ : Space d → ℝ) (hθ : Function.HasTemperateGrowth (fun ξ => FDSN.phase (θ ξ)))
    (u : 𝓢(Space d, Fiber m)) (ξ : Space d) :
    ‖P ξ (𝓕 (euclideanPhaseSlice θ hθ u) ξ)‖ ^ 2 = ‖P ξ (𝓕 u ξ)‖ ^ 2 := by
  rw [euclideanFourier_phaseSlice, projectedPower]

end Euclidean

section Helical

open FDSNR3

/-- Use the native 3D curl polarizations at the integer lattice frequency. -/
theorem periodic_helicalPower (σ : Fin 2) (θ : Mode 3 → ℝ) (u : PeriodicField 3 3)
    (k : Mode 3) :
    ‖helicalSymbol σ (WithLp.toLp 2 (fun i => (k i : ℝ)))
      (periodicCoeff (periodicPhaseSlice θ u) k)‖ ^ 2 =
    ‖helicalSymbol σ (WithLp.toLp 2 (fun i => (k i : ℝ))) (periodicCoeff u k)‖ ^ 2 :=
  periodic_projectedPower (fun j => helicalLinearMap σ (WithLp.toLp 2 (fun i => (j i : ℝ)))) θ u k

/-- Recover the native helical power identity for real 3D physical Schwartz fields. -/
theorem real_helicalPower (σ : Fin 2) (β : ℝ → ℝ) (ψ : Space 3 → ℝ)
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (ho : ∀ ξ, ψ (-ξ) = -ψ ξ)
    (lam t : ℝ) (f : 𝓢(Space 3, Space 3)) (ξ : Space 3) :
    helicalPower σ (phaseSlice β ψ hs hc lam t f) ξ = helicalPower σ f ξ := by
  unfold helicalPower
  rw [fourierVelocity_phaseSlice β ψ hs hc ho]
  exact projectedPower (helicalLinearMap σ ξ) (lam * β t * ψ ξ) _

end Helical

end
end PriorityBase.FourierPhasePower
