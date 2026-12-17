import PARTIAL_SCHANUEL.Core_uncompiled
import Mathlib.Analysis.Convex.Topology

open Set Filter Topology

namespace NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

theorem branchDomain_convex (rho : ℝ) : Convex ℝ (branchDomain rho) := by
  intro x hx y hy a b ha hb hab
  change 1 < x.re + rho * Real.log rho at hx
  change 1 < y.re + rho * Real.log rho at hy
  change 1 < (a • x + b • y).re + rho * Real.log rho
  rw [Complex.add_re, Complex.smul_re, Complex.smul_re]
  have hpos : 0 < a * (x.re + rho * Real.log rho - 1) +
      b * (y.re + rho * Real.log rho - 1) := by
    rcases lt_or_eq_of_le ha with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos h (by linarith))
        (mul_nonneg hb (by linarith))
    · have hb' : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha (by linarith))
        (mul_pos hb' (by linarith))
  simp only [smul_eq_mul]
  nlinarith [congrArg (fun t : ℝ => t * (rho * Real.log rho - 1)) hab]

theorem branchDomain_nonempty (rho : ℝ) : (branchDomain rho).Nonempty := by
  refine ⟨((2 - rho * Real.log rho : ℝ) : ℂ), ?_⟩
  change 1 < (((2 - rho * Real.log rho : ℝ) : ℂ).re) + rho * Real.log rho
  rw [Complex.ofReal_re]
  linarith

theorem branchDomain_connected (rho : ℝ) : IsConnected (branchDomain rho) :=
  ⟨branchDomain_nonempty rho, (branchDomain_convex rho).isPreconnected⟩

end NumberTheory.FrontdoorSpecialisation2.PartialSchanuel
