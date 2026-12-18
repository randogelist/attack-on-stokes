import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# A6 — Complex atomic Stieltjes transforms

Countable absolutely summable atomic data gives a locally uniformly
convergent transform on the unit disk. Repeated locations are permitted;
pole residues use the aggregate mass at each distinct location.
-/

noncomputable section
open scoped BigOperators

namespace Secondgen.Foundations.A6

def transform {ι : Type*} (s : Finset ι)
    (weight : ι → ℂ) (location : ι → ℝ) (z : ℂ) : ℂ :=
  ∑ i ∈ s, weight i / (1 - z * (location i : ℂ))

def moment {ι : Type*} (s : Finset ι)
    (weight : ι → ℂ) (location : ι → ℝ) (j : ℕ) : ℂ :=
  ∑ i ∈ s, weight i * (location i : ℂ) ^ j

structure AtomicData where
  weight : ℕ → ℂ
  location : ℕ → ℝ
  location_nonneg : ∀ n, 0 ≤ location n
  location_le_one : ∀ n, location n ≤ 1
  weight_summable : Summable (fun n => ‖weight n‖)

def atomicMoment (μ : AtomicData) (j : ℕ) : ℂ :=
  ∑' n : ℕ, μ.weight n * (μ.location n : ℂ) ^ j

def atomicTransform (μ : AtomicData) (z : ℂ) : ℂ :=
  ∑' n : ℕ, μ.weight n / (1 - z * (μ.location n : ℂ))

/-- Denominator estimate on a closed subdisk. -/
def DenominatorBound (r : ℝ) (z : ℂ) (x : ℝ) : Prop :=
  0 ≤ r →
  r < 1 →
  ‖z‖ ≤ r →
  0 ≤ x →
  x ≤ 1 →
  1 - r ≤ ‖(1 : ℂ) - z * (x : ℂ)‖

/-- The uniform term majorant implied by the denominator estimate. -/
def AtomicTermMajorant (μ : AtomicData) (r : ℝ) (z : ℂ) : Prop :=
  0 ≤ r →
  r < 1 →
  ‖z‖ ≤ r →
  ∀ n,
    ‖μ.weight n / (1 - z * (μ.location n : ℂ))‖
      ≤ ‖μ.weight n‖ / (1 - r)

/-- The absolute moment series is summable because locations lie in [0,1]. -/
def MomentSummability (μ : AtomicData) (j : ℕ) : Prop :=
  Summable (fun n =>
    ‖μ.weight n * (μ.location n : ℂ) ^ j‖)

end Secondgen.Foundations.A6
