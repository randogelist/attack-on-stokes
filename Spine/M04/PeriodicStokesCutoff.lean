import Spine.M06.ScalarDecay
import ModifiedNSE.FourierLattice
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Forced Stokes coefficients on a finite periodic cutoff. -/

namespace AttackOnStokes

open MeasureTheory
open scoped BigOperators Interval

noncomputable section

/-- Each slot is a nonzero lattice mode, a velocity component, and one real or
imaginary coordinate. The ambient torus has unit periods. -/
abbrev PeriodicStokesCoordinate (d N : ℕ) :=
  {k : ModifiedNSE.Mode d // k ∈ ModifiedNSE.unitModes d N} × Fin d × Fin 2

def periodicStokesEigenvalue {d N : ℕ} (j : PeriodicStokesCoordinate d N) : ℝ :=
  ModifiedNSE.Wiener.eigenvalue j.1.val

/-- Continuous forcing supplies the integrating-factor primitive required by
the scalar constructor. -/
theorem gghStokesMode_of_continuous (ν l a : ℝ) (f : ℝ → ℝ)
    (hf : Continuous f) :
    ∃ y : ℝ → ℝ, y 0 = a ∧
      ∀ t, HasDerivAt y (f t - ν * l * y t) t := by
  let g : ℝ → ℝ := fun t => Real.exp (ν * l * t) * f t
  have hg : Continuous g := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hf
  apply GGH_STOKES_FORCED_MODE_CONSTRUCTION ν l a f (fun t => ∫ s in 0..t, g s)
  · simp
  · intro t
    exact (hg.integral_hasStrictDerivAt 0 t).hasDerivAt

/-- Cross term in the forced-mode energy identity, by square expansion and cancellation. -/
private theorem stokes_cross_sq (a b : ℝ) :
    a ^ 2 - (a - b) ^ 2 - b ^ 2 = (a - b) * b + b * (a - b) := by
  have ha : a = (a - b) + b := (sub_add_cancel a b).symm
  have hsq : a ^ 2 = (a - b) ^ 2 + ((a - b) * b + b * (a - b)) + b ^ 2 := by
    calc
      a ^ 2 = ((a - b) + b) ^ 2 := congrArg (fun x : ℝ => x ^ 2) ha
      _ = (a - b) ^ 2 + 2 * (a - b) * b + b ^ 2 := add_sq _ _
      _ = _ := by rw [two_mul, add_mul, mul_comm b (a - b)]
  rw [hsq]
  simp only [sub_eq_add_neg]
  calc
    _ = ((a - b) * b + b * (a - b)) +
        ((a - b) ^ 2 + -((a - b) ^ 2) + (b ^ 2 + -(b ^ 2))) := by
      simp only [sub_eq_add_neg]
      ac_rfl
    _ = _ := by simp

/-- The finite homogeneous energy balance at any terminal time. For a positive
eigenvalue l, choosing w = l^(s-1) gives the order-s energy, and no constant
depends on the number of terms in I. -/
theorem gghFiniteStokes_homogeneous_balance {ι : Type*}
    (I : Finset ι) (ν T : ℝ) (l w : ι → ℝ) (f y : ι → ℝ → ℝ)
    (hf : ∀ i ∈ I, Continuous (f i))
    (hy : ∀ i ∈ I, ∀ t, HasDerivAt (y i) (f i t - ν * l i * y i t) t) :
    (∫ t in 0..T, ∑ i ∈ I, w i *
      ((f i t)^2 - (f i t - ν * l i * y i t)^2 - (ν * l i * y i t)^2)) =
      gghSpectralEnergy I (fun i => ν * w i * l i) (fun i => y i T) -
      gghSpectralEnergy I (fun i => ν * w i * l i) (fun i => y i 0) := by
  classical
  have hder (t : ℝ) : HasDerivAt
      (fun r => gghSpectralEnergy I (fun i => ν * w i * l i) (fun i => y i r))
      (∑ i ∈ I, w i *
        ((f i t)^2 - (f i t - ν * l i * y i t)^2 - (ν * l i * y i t)^2)) t := by
    unfold gghSpectralEnergy
    apply HasDerivAt.fun_sum
    intro i hi
    have h := ((hy i hi t).mul (hy i hi t)).const_mul (ν * w i * l i)
    have hcross :
        (ν * w i * l i) *
            ((f i t - ν * l i * y i t) * y i t + y i t * (f i t - ν * l i * y i t)) =
          w i * ((f i t)^2 - (f i t - ν * l i * y i t)^2 - (ν * l i * y i t)^2) := by
      rw [stokes_cross_sq]
      simp only [mul_add]
      ac_rfl
    rw [hcross] at h
    simpa only [Pi.mul_apply, pow_two] using h
  have hcont : Continuous (fun t => ∑ i ∈ I, w i *
      ((f i t)^2 - (f i t - ν * l i * y i t)^2 - (ν * l i * y i t)^2)) := by
    apply continuous_finset_sum
    intro i hi
    have hyc : Continuous (y i) :=
      continuous_iff_continuousAt.mpr fun t => (hy i hi t).continuousAt
    have hly : Continuous (fun t => ν * l i * y i t) := continuous_const.mul hyc
    exact continuous_const.mul
      ((((hf i hi).pow 2).sub (((hf i hi).sub hly).pow 2)).sub (hly.pow 2))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
    (hcont.intervalIntegrable 0 T)

/-- In every finite spatial dimension, continuous forcing determines a family
satisfying the scalar equations at every retained lattice mode. The same
family satisfies the exact weighted balance for every finite time window
starting at zero and every weight. -/
theorem GGH_PERIODIC_STOKES_CUTOFF_ASSEMBLY (d N : ℕ) (ν : ℝ)
    (a : PeriodicStokesCoordinate d N → ℝ)
    (f : PeriodicStokesCoordinate d N → ℝ → ℝ) (hf : ∀ j, Continuous (f j)) :
    ∃ y : PeriodicStokesCoordinate d N → ℝ → ℝ,
      (∀ j, y j 0 = a j) ∧
      (∀ j t, HasDerivAt (y j) (f j t - ν * periodicStokesEigenvalue j * y j t) t) ∧
      ∀ (T : ℝ) (w : PeriodicStokesCoordinate d N → ℝ),
        (∫ t in 0..T, ∑ j, w j *
          ((f j t)^2 - (f j t - ν * periodicStokesEigenvalue j * y j t)^2 -
             (ν * periodicStokesEigenvalue j * y j t)^2)) =
          gghSpectralEnergy Finset.univ (fun j => ν * w j * periodicStokesEigenvalue j)
            (fun j => y j T) -
          gghSpectralEnergy Finset.univ (fun j => ν * w j * periodicStokesEigenvalue j)
            (fun j => y j 0) := by
  classical
  choose y hy0 hy using
    fun j => gghStokesMode_of_continuous ν (periodicStokesEigenvalue j) (a j) (f j) (hf j)
  refine ⟨y, hy0, hy, ?_⟩
  intro T w
  exact gghFiniteStokes_homogeneous_balance Finset.univ ν T periodicStokesEigenvalue w f y
    (fun j _ => hf j) (fun j _ => hy j)

end
end AttackOnStokes
