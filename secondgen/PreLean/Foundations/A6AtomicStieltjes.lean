import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# A6 — Complex atomic Stieltjes transforms

The finite kernel is accompanied by a countable absolutely summable
atomic-data interface. The local-uniform convergence theorem is kept
separate and uses the bound |1-z*x| >= 1-|z| for x in [0,1].
-/

noncomputable section
open scoped BigOperators

namespace Secondgen.Foundations.A6

/-- Finite atomic Stieltjes transform. -/
def transform {ι : Type*} (s : Finset ι)
    (weight location : ι → ℂ) (z : ℂ) : ℂ :=
  ∑ i ∈ s, weight i / (1 - z * location i)

/-- Finite atomic moment of order j. -/
def moment {ι : Type*} (s : Finset ι)
    (weight location : ι → ℂ) (j : ℕ) : ℂ :=
  ∑ i ∈ s, weight i * location i ^ j

/-- Countable complex atomic data with locations in the real unit
interval and absolutely summable complex weights. -/
structure AtomicData where
  weight : ℕ → ℂ
  location : ℕ → ℝ
  location_nonneg : ∀ n, 0 ≤ location n
  location_le_one : ∀ n, location n ≤ 1
  weight_summable : Summable (fun n => ‖weight n‖)

/-- The countable atomic moment series. -/
def atomicMoment (μ : AtomicData) (j : ℕ) : ℂ :=
  ∑' n, μ.weight n * (μ.location n : ℂ) ^ j

/-- The countable atomic Stieltjes series on the open unit disk. -/
def atomicTransform (μ : AtomicData) (z : ℂ) : ℂ :=
  ∑' n, μ.weight n / (1 - z * (μ.location n : ℂ))

/-- Uniform denominator lower bound on a closed subdisk. -/
theorem denominator_norm_lower
    (x z : ℂ) (hx0 : 0 ≤ x.re) (hx1 : x.re ≤ 1)
    (hx_im : x.im = 0) (hz : ‖z‖ < 1) :
    1 - ‖z‖ ≤ ‖1 - z * x‖ := by
  have hx : ‖x‖ ≤ 1 := by
    rw [Complex.norm_eq_abs]
    simp [abs_of_nonneg hx0, hx1]
  calc
    1 - ‖z‖ ≤ 1 - ‖z‖ * ‖x‖ := by
      have hmul : ‖z‖ * ‖x‖ ≤ ‖z‖ := by
        calc
          ‖z‖ * ‖x‖ ≤ ‖z‖ * 1 := by exact mul_le_mul_of_nonneg_left hx (norm_nonneg z)
          _ = ‖z‖ := by ring
      linarith
    _ ≤ ‖1 - z * x‖ := by
      have hreverse : ‖(1 : ℂ)‖ - ‖z * x‖ ≤ ‖1 - z * x‖ :=
        norm_sub_norm_le (1 : ℂ) (z * x)
      simpa [norm_mul] using hreverse

end Secondgen.Foundations.A6
