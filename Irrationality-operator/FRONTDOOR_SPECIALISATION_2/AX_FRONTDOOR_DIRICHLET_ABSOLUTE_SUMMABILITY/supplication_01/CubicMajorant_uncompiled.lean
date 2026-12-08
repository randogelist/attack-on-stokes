import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.«main-endpoints».Endpoint_uncompiled
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Initial AX04 construction. The zero-indexed cubic majorant is matched
exactly to the existing AX03 bound definition. Native elaboration pending. -/

noncomputable section

open scoped BigOperators

namespace NumberTheory.FrontdoorSpecialisation2

def ax04CubicMajorant (n : ℕ) : ℝ := 1 / (n : ℝ) ^ 3

theorem ax04_cubicMajorant_summable :
    Summable ax04CubicMajorant := by
  exact Real.summable_one_div_nat_pow.mpr (by decide : 1 < (3 : ℕ))

theorem ax04_cubicMajorant_hasSum :
    HasSum ax04CubicMajorant dirichletLBound := by
  have hsplit := ax04_cubicMajorant_summable.sum_add_tsum_nat_add 1
  have hsum : (∑' n : ℕ, ax04CubicMajorant n) = dirichletLBound := by
    simpa [ax04CubicMajorant, dirichletLBound] using hsplit.symm
  rw [← hsum]
  exact ax04_cubicMajorant_summable.hasSum

end NumberTheory.FrontdoorSpecialisation2
