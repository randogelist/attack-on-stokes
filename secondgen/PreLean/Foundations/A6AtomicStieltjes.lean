import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# A6 — Complex atomic Stieltjes transforms

The finite kernel is accompanied by a countable absolutely summable
atomic-data interface. On each closed subdisk |z|≤r<1, the denominator
bound gives a summable uniform majorant.
-/

noncomputable section
open scoped BigOperators

namespace Secondgen.Foundations.A6

def transform {ι : Type*} (s : Finset ι)
    (weight location : ι → ℂ) (z : ℂ) : ℂ :=
  ∑ i ∈ s, weight i / (1 - z * location i)

def moment {ι : Type*} (s : Finset ι)
    (weight location : ι → ℂ) (j : ℕ) : ℂ :=
  ∑ i ∈ s, weight i * location i ^ j

/-- Countable complex atomic data with locations in [0,1] and
absolutely summable weights. Repeated locations are permitted; residues
must use the combined weight of each distinct atom. -/
structure AtomicData where
  weight : ℕ → ℂ
  location : ℕ → ℝ
  location_nonneg : ∀ n, 0 ≤ location n
  location_le_one : ∀ n, location n ≤ 1
  weight_summable : Summable (fun n => ‖weight n‖)

def atomicMoment (μ : AtomicData) (j : ℕ) : ℂ :=
  ∑' n, μ.weight n * (μ.location n : ℂ) ^ j

def atomicTransform (μ : AtomicData) (z : ℂ) : ℂ :=
  ∑' n, μ.weight n / (1 - z * (μ.location n : ℂ))

/-- The elementary denominator estimate on a closed subdisk. -/
def DenominatorBound (r : ℝ) (z : ℂ) (x : ℝ) : Prop :=
  0 ≤ r →
  r < 1 →
  ‖z‖ ≤ r →
  0 ≤ x →
  x ≤ 1 →
  1 - r ≤ ‖(1 : ℂ) - z * (x : ℂ)‖

/-- The corresponding uniform majorant for the atomic transform. -/
def TransformMajorant (μ : AtomicData) (r : ℝ) (z : ℂ) : Prop :=
  0 ≤ r →
  r < 1 →
  ‖z‖ ≤ r →
  Summable (fun n => ‖μ.weight n‖ / (1 - r))

end Secondgen.Foundations.A6
