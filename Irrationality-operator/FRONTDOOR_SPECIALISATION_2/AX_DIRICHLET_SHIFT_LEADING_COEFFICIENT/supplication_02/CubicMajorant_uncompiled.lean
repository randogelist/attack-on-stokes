import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.«main-endpoints».Endpoint_uncompiled
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! B03.2; N04, N08–N10, N12. The exact cubic comparison, not a surrogate bound.
Initial construction, not natively compiled. -/

noncomputable section

open scoped BigOperators

namespace NumberTheory.FrontdoorSpecialisation2

/-- Zero-padded cubic majorant (real division is total). -/
def ax03Cubic (n : ℕ) : ℝ := 1 / (n : ℝ) ^ 3

def ax03RelationMass (g : DirichletLIndex →₀ ℂ) : ℝ :=
  g.sum (fun _ z => ‖z‖)

theorem ax03_cubic_nonneg (n : ℕ) : 0 ≤ ax03Cubic n := by
  unfold ax03Cubic
  positivity

theorem ax03_cubic_hasSum : HasSum ax03Cubic dirichletLBound := by
  have hs : Summable ax03Cubic :=
    (Real.summable_one_div_nat_pow (p := 3)).2 (by decide)
  have heq : (∑' n : ℕ, ax03Cubic n) = dirichletLBound := by
    rw [hs.tsum_eq_zero_add]
    simp [ax03Cubic, dirichletLBound]
  simpa only [heq] using hs.hasSum

theorem ax03_relationMass_nonneg (g : DirichletLIndex →₀ ℂ) :
    0 ≤ ax03RelationMass g := by
  classical
  exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)

/-- No assumption that the raw character vanishes at zero is used. -/
theorem ax03_coefficient_zero (i : DirichletLIndex) :
    dirichletCoefficient i 0 = 0 := by
  have hp : 2 * i.weight + 1 ≠ 0 := by omega
  simp [dirichletCoefficient, zero_pow hp]

theorem ax03_coefficient_norm_le (i : DirichletLIndex) (n : ℕ) :
    ‖dirichletCoefficient i n‖ ≤ ax03Cubic n := by
  by_cases hn : n = 0
  · subst n
    simp [ax03_coefficient_zero, ax03Cubic]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  have hk := i.weight_pos
  have hpow : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ (2 * i.weight + 1) :=
    pow_le_pow_right₀ hn1 (by omega)
  rw [dirichletCoefficient, norm_div, norm_pow, Complex.norm_natCast, ax03Cubic]
  calc
    _ ≤ 1 / (n : ℝ) ^ (2 * i.weight + 1) :=
      div_le_div_of_nonneg_right
        (i.primitive.character.norm_le_one _) (by positivity)
    _ ≤ _ := by
      apply (div_le_div_iff₀ (pow_pos hn0 _) (pow_pos hn0 _)).2
      simpa only [one_mul] using hpow

theorem ax03_relationCoefficient_norm_le (g : DirichletLIndex →₀ ℂ) (n : ℕ) :
    ‖relationCoefficient g n‖ ≤ ax03RelationMass g * ax03Cubic n := by
  classical
  unfold relationCoefficient ax03RelationMass Finsupp.sum
  calc
    _ ≤ ∑ i ∈ g.support, ‖g i * dirichletCoefficient i n‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ g.support, ‖g i‖ * ax03Cubic n := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ax03_coefficient_norm_le i n) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

theorem ax03_majorant_hasSum (g : DirichletLIndex →₀ ℂ) :
    HasSum (fun n : ℕ => ax03RelationMass g * ax03Cubic n) (relationBound g) := by
  simpa [relationBound, ax03RelationMass, mul_comm] using
    ax03_cubic_hasSum.mul_left (ax03RelationMass g)

end NumberTheory.FrontdoorSpecialisation2
