import PreLean.Spine.Admission.PArithmetic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Finite Dirichlet inputs for the odd-zeta jets

Convergence of each coordinate series gives a cutoff for any prescribed
accuracy. Choosing the least tail threshold uses the limiting value itself
and provides no effective numerical bound on the number of terms.
-/

noncomputable section

namespace Secondgen.Admission

open Filter
open scoped Topology Classical

def ahvrJetPartial (N : ℕ) (i : Index) : ℂ :=
  ∑ m ∈ Finset.range N, ((GP.weight m * GP.feature i.1 i.2 m : ℝ) : ℂ)

theorem ahvrJetPartial_tendsto (i : Index) :
    Tendsto (fun N => ahvrJetPartial N i) atTop (𝓝 (zetaJet i)) := by
  simpa [ahvrJetPartial, shiftedJet] using (shiftedJet_hasSum 0 i).tendsto_sum_nat

theorem exists_ahvrFiniteCutoff (n : ℕ) (i : Index) :
    ∃ N : ℕ, ∀ M ≥ N, ‖ahvrJetPartial M i - zetaJet i‖ < (1 / 4 : ℝ) ^ n := by
  simpa only [dist_eq_norm] using eventually_atTop.mp
    (Metric.tendsto_nhds.mp (ahvrJetPartial_tendsto i) ((1 / 4 : ℝ) ^ n) (by positivity))

def ahvrFiniteCutoff (n : ℕ) (i : Index) : ℕ :=
  Nat.find (exists_ahvrFiniteCutoff n i)

def ahvrFiniteInput (n : ℕ) (i : Index) : ℂ :=
  ahvrJetPartial (ahvrFiniteCutoff n i) i

theorem ahvrFiniteInput_error (n : ℕ) (i : Index) :
    ‖ahvrFiniteInput n i - zetaJet i‖ < (1 / 4 : ℝ) ^ n :=
  Nat.find_spec (exists_ahvrFiniteCutoff n i) _ le_rfl

theorem ahvrFiniteInput_accuracy (i : Index) :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ n * ‖ahvrFiniteInput n i - zetaJet i‖) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => by positivity) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (2 : ℝ) * (1 / 4)) (by norm_num))
  intro n
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (ahvrFiniteInput_error n i).le (by positivity)

end Secondgen.Admission
