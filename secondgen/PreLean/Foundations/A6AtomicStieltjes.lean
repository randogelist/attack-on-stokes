import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# A6 — Complex atomic Stieltjes transforms

The finite kernel is accompanied by a countable absolutely summable
atomic-data interface. Local uniform convergence on |z|≤r<1 follows
from |1-z*x|≥1-r for real x in [0,1].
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

/-- The uniform denominator estimate used for the Weierstrass
M-test on every closed subdisk |z|≤r<1. -/
def DenominatorBound (r : ℝ) (z : ℂ) (x : ℝ) : Prop :=
  0 ≤ r ∧ r < 1 ∧ ‖z‖ ≤ r ∧ 0 ≤ x ∧ x ≤ 1 →
    (1 - r) ≤ ‖(1 : ℂ) - z * (x : ℂ)‖

end Secondgen.Foundations.A6
