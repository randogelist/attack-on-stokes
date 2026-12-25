import Erdos687Jacobs.Spine.FrozenErdosMinAdjoint

/-!
# FROZEN_ERDOS_MIN — finite constant-vector Cauchy bridge

The finite-dimensional Cauchy estimate is proved here.  The
arithmetic adjoint-energy bound remains an explicit provider.
-/ 

namespace Erdos687Jacobs.Spine

variable {S : Type*} [Fintype S]

/-- The constant test vector has squared counting-measure norm
equal to the cardinality of the finite population. -/
def frozenErdosMinConstantEnergy : ℝ :=
  ∑ _n : S, (1 : ℝ) ^ 2

/-- Finite Cauchy-Schwarz: the constant-vector pairing is bounded
by the square root of the population size times the adjoint L2 norm. -/
theorem frozenErdosMin_adjoint_sum_cauchy
    (V : S → ℂ) :
    ‖∑ n : S, V n‖ ≤
      Real.sqrt (frozenErdosMinConstantEnergy (S := S)) *
        Real.sqrt (frozenErdosMinAdjointEnergy V) := by
  calc
    ‖∑ n : S, V n‖ ≤ ∑ n : S, ‖V n‖ := by
      exact norm_sum_le _ _
    _ = ∑ n : S, (1 : ℝ) * ‖V n‖ := by
      simp
    _ ≤ Real.sqrt (∑ n : S, (1 : ℝ) ^ 2) *
          Real.sqrt (∑ n : S, ‖V n‖ ^ 2) := by
      exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun _ : S => (1 : ℝ)) (fun n : S => ‖V n‖)
    _ = Real.sqrt (frozenErdosMinConstantEnergy (S := S)) *
          Real.sqrt (frozenErdosMinAdjointEnergy V) := by
      rfl

/-- If the population cardinality is N, the preceding estimate
has the standard sqrt(N) form. -/
theorem frozenErdosMin_adjoint_sum_cauchy_of_card
    (V : S → ℂ) (N : ℝ)
    (hN : N = Fintype.card S) :
    ‖∑ n : S, V n‖ ≤
      Real.sqrt N * Real.sqrt (frozenErdosMinAdjointEnergy V) := by
  rw [← hN]
  simpa [frozenErdosMinConstantEnergy] using
    frozenErdosMin_adjoint_sum_cauchy V

end Erdos687Jacobs.Spine
