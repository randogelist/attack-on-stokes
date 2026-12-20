import FRONTIER_PRIME.Euler.GaussianSeries
import FRONTIER_PRIME.Euler.GaussianCoeff

/-! Gaussian Poisson summation on a real lattice with arbitrary basis.
The inverse covolume is the pushforward multiplier q. -/

namespace FrontierPrime.Expanded
open MeasureTheory
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

variable {d : Type} [Fintype d]

abbrev LatticeFrame (d : Type) [Fintype d] := (d → ℝ) ≃L[ℝ] EuclideanSpace ℝ d

def latticeTheta (A : LatticeFrame d) : ℝ :=
  ∑' n : d → ℤ, Real.exp (-Real.pi * ‖A (fun i => (n i : ℝ))‖^2)

def LatticePair (A B : LatticeFrame d) (q : ℝ) : Prop :=
  Measure.map A volume = ENNReal.ofReal q • (volume : Measure (EuclideanSpace ℝ d)) ∧
  ∀ x y, ⟪A x, B y⟫_ℝ = ∑ i, x i * y i

theorem gaussian_poisson (A B : LatticeFrame d) {q : ℝ} (hq : 0 < q)
    (hp : LatticePair A B q) : latticeTheta A = q * latticeTheta B := by
  let G := fun v : EuclideanSpace ℝ d =>
    Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ)^2)
  have hg : Integrable G := by
    have hπ : 0 < (Real.pi : ℂ).re := Real.pi_pos
    simpa only [zero_mul, add_zero, G] using
      GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hπ 0 (0 : EuclideanSpace ℝ d)
  have hi : Integrable (G ∘ A) := by
    have h : Integrable G (Measure.map A volume) := by
      rw [hp.1]
      exact hg.smul_measure ENNReal.ofReal_ne_top
    exact h.comp_measurable A.continuous.measurable
  have he : latticeCoeff (G ∘ A) =
      fun n : d → ℤ => (q : ℂ) * G (B (fun i => (n i : ℝ))) :=
    funext (gaussian_coeff A B hq hp.1 hp.2)
  have hs : Summable (latticeCoeff (G ∘ A)) := by
    rw [he]
    exact (gaussian_series B).1.mul_left _
  have hl := (lattice_poisson _ hi (gaussian_series A).2 hs).tsum_eq
  rw [he, tsum_mul_left] at hl
  apply Complex.ofReal_injective
  simp only [latticeTheta, Complex.ofReal_mul, Complex.ofReal_tsum, Complex.ofReal_exp,
    Complex.ofReal_neg, Complex.ofReal_pow]
  exact hl.symm

end
end FrontierPrime.Expanded
