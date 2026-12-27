import MMSMPhysical.Spine.Graph
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.NormNum

/-!
# P03. Inverting the linearized response on one finite Stokes window

The weighted energy can depend on the center. Its comparison with the
original graph norm gives geometric decay of operator powers in that
original norm. The Neumann series then supplies both inverse identities.
-/

noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion
set_option autoImplicit false

namespace MMSMPhysical.CXCore

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- For the weighted Stokes estimate, energy is the squared initial norm
plus the weighted squared force norm divided by viscosity. Cost bounds the
reciprocal of the minimum weight. Only three inequalities are needed. -/
structure WeightedEnergy (K : X →L[ℝ] X) where
  energy : X → ℝ
  cost : ℝ
  cost_nonneg : 0 ≤ cost
  upper : ∀ x, energy x ≤ ‖x‖ ^ 2
  lower : ∀ x, ‖x‖ ^ 2 ≤ cost ^ 2 * energy x
  step : ∀ x, energy (K x) ≤ (1 / 4 : ℝ) * energy x

namespace WeightedEnergy

variable {K : X →L[ℝ] X}

theorem energy_pow (W : WeightedEnergy K) (n : ℕ) (x : X) :
    W.energy ((K ^ n) x) ≤ ((1 / 2 : ℝ) ^ n) ^ 2 * ‖x‖ ^ 2 := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, one_pow, one_mul]
    exact W.upper x
  | succ n ih =>
    rw [pow_succ' K, pow_succ' (1 / 2 : ℝ), mul_pow, mul_assoc,
      show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    exact (W.step ((K ^ n) x)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem norm_pow_le (W : WeightedEnergy K) (n : ℕ) :
    ‖K ^ n‖ ≤ W.cost * (1 / 2 : ℝ) ^ n := by
  have hc : 0 ≤ W.cost * (1 / 2 : ℝ) ^ n :=
    mul_nonneg W.cost_nonneg (pow_nonneg (by norm_num) n)
  refine (K ^ n).opNorm_le_bound hc ?_
  intro x
  have hs : ‖(K ^ n) x‖ ^ 2 ≤ (W.cost * (1 / 2 : ℝ) ^ n * ‖x‖) ^ 2 := by
    rw [mul_pow, mul_pow, mul_assoc]
    exact (W.lower _).trans (mul_le_mul_of_nonneg_left (W.energy_pow n x) (sq_nonneg _))
  exact (Real.le_sqrt_of_sq_le hs).trans_eq (Real.sqrt_sq (mul_nonneg hc (norm_nonneg x)))

variable [CompleteSpace X]

theorem summable_powers (W : WeightedEnergy K) :
    Summable (fun n : ℕ => K ^ n) :=
  (summable_geometric_two.mul_left W.cost).of_norm_bounded W.norm_pow_le

/-- The two-sided inverse is constructed in the original operator algebra. -/
def linearization (W : WeightedEnergy K) : X ≃L[ℝ] X :=
  ContinuousLinearEquiv.ofUnit
    (⟨1 - K, ∑' n : ℕ, K ^ n, W.summable_powers.one_sub_mul_tsum_pow,
      W.summable_powers.tsum_pow_mul_one_sub⟩ : (X →L[ℝ] X)ˣ)

theorem linearization_apply (W : WeightedEnergy K) (x : X) :
    W.linearization x = x - K x := rfl

theorem inverse_bound (W : WeightedEnergy K) :
    ‖W.linearization.symm.toContinuousLinearMap‖ ≤ W.cost * 2 := by
  change ‖∑' n : ℕ, K ^ n‖ ≤ W.cost * 2
  exact tsum_of_norm_bounded (hasSum_geometric_two.mul_left W.cost) W.norm_pow_le

end WeightedEnergy

/-- A finite window with a weighted estimate for each center. No inverse
or coverage hypothesis is a field of this structure. -/
structure Slab (i : MMSM.Case) where
  B : WindowSpace
  E : Data i →L[ℝ] B.X
  Q : B.X →L[ℝ] B.X →L[ℝ] B.X
  read : B.X → Time → SpaceField i × ScalarField i
  weighted : ∀ v, WeightedEnergy (Q v + Q.flip v)

namespace Slab

variable {i : MMSM.Case}

def stokes (S : Slab i) : Stokes i where
  B := S.B
  E := S.E
  Q := S.Q
  L := fun v => (S.weighted v).linearization
  linearization := fun v w => (S.weighted v).linearization_apply w
  read := S.read

theorem inverse_bound (S : Slab i) (v : S.B.X) :
    ‖(S.stokes.L v).symm.toContinuousLinearMap‖ ≤ (S.weighted v).cost * 2 :=
  (S.weighted v).inverse_bound

end Slab
end MMSMPhysical.CXCore
end
