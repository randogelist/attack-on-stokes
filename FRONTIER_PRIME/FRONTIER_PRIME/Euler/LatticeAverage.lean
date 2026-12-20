import FRONTIER_PRIME.Euler.GaussianPoisson
import FRONTIER_PRIME.ExpandedTransform

/-! A measure-preserving pairing of scaled lattices gives the arithmetic
reflection. The constant term is the integral of the zero lattice vector. -/
namespace FrontierPrime.Expanded
open MeasureTheory TheEndOfRH Filter
attribute [local instance] kFieldNumberField
set_option autoImplicit false

variable {Ω d : Type} [MeasurableSpace Ω] [Fintype d]

theorem lattice_average_reflection (μ : Measure Ω) [IsFiniteMeasure μ]
    (D : Ω → Ω) (hD : MeasurePreserving D μ μ)
    (A : ℝ → Ω → LatticeFrame d)
    (hi : ∀ t : ℝ, Integrable (fun w => latticeTheta (A t w)) μ)
    (t : ℝ) (hp : ∀ᵐ w ∂μ, LatticePair (A (-t) w) (A t (D w)) (Real.exp t)) :
    (∫ w, latticeTheta (A (-t) w) - 1 ∂μ) =
      Real.exp t * (∫ w, latticeTheta (A t w) - 1 ∂μ) +
        μ.real Set.univ * (Real.exp t - 1) := by
  have he : (∫ w, latticeTheta (A (-t) w) ∂μ) =
      Real.exp t * (∫ w, latticeTheta (A t w) ∂μ) := by
    have hc : (∫ w, latticeTheta (A t (D w)) ∂μ) =
        ∫ w, latticeTheta (A t w) ∂μ := by
      have hm : AEStronglyMeasurable (fun w => latticeTheta (A t w)) (Measure.map D μ) := by
        rw [hD.map_eq]
        exact (hi t).aestronglyMeasurable
      exact (integral_map hD.measurable.aemeasurable hm).symm.trans (by rw [hD.map_eq])
    rw [← hc, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hp] with w hw
    exact gaussian_poisson _ _ (Real.exp_pos _) hw
  rw [integral_sub (hi (-t)) (integrable_const _),
    integral_sub (hi t) (integrable_const _), integral_const, smul_eq_mul, he]
  ring

theorem E09_of_lattice_average {m n : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ]
    (D : Ω → Ω) (hD : MeasurePreserving D μ μ)
    (A : ℝ → Ω → LatticeFrame d)
    (hi : ∀ t : ℝ, Integrable (fun w => latticeTheta (A t w)) μ)
    (hp : ∀ t : ℝ, 0 < t → ∀ᵐ w ∂μ, LatticePair (A (-t) w) (A t (D w)) (Real.exp t))
    (hu : ∀ t : ℝ, fieldTheta m n t = ∫ w, latticeTheta (A t w) - 1 ∂μ)
    (F : DedekindContinuation (KField m n)) : E09_HadamardProduct F := by
  refine E09_of_transform ?_ F
  refine ⟨μ.real Set.univ, measureReal_nonneg, ?_⟩
  intro t ht
  rw [hu (-t), hu t]
  exact lattice_average_reflection μ D hD A hi t (hp t ht)

end FrontierPrime.Expanded
