import Spine.HalfFlux
import Spine.HalfRays
import Spine.HalfProjection
import Spine.HalfFull
import Mathlib.Tactic.FieldSimp

/-! Each finite cosine projection of a sector trace has energy no greater
than the exact energy inside the sector, even when the rays are not nodal. -/

namespace SteklovOdd

open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

theorem halfCost_coeff (f : ℝ → ℝ) (N : ℕ) :
    halfCost (halfCoeff f) N =
      (2 / Real.pi) * ∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ) * (cosMoment f i)^2 := by
  rw [halfCost, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [halfCoeff]
  field_simp [Real.pi_ne_zero]

theorem halfTrace_energy (p : TrigPoly) (a : ℝ) {l : ℝ} (hl : 0 ≤ l) (N : ℕ) :
    halfCost (halfCoeff (fun x => trigEval p (a + l * x))) N ≤
      ∫ y in a..a + l * Real.pi, angularEnergy p y := by
  rw [halfCost_coeff, ← halfFlux_integral p a l N, ← rayCost_total]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((continuous_halfFlux p a l N).intervalIntegrable _ _)
    ((continuous_rayCost p a l).intervalIntegrable _ _) ?_
  exact fun _ hr => halfFlux_bound p a hl hr.1 N

theorem halfTrace_sector (p : TrigPoly) {a b : ℝ} (hab : a < b) (N : ℕ) :
    halfCost (halfCoeff (fun x => trigEval p (a + (b-a)/Real.pi * x))) N ≤
      ∫ y in a..b, angularEnergy p y := by
  have h := halfTrace_energy p a (div_pos (sub_pos.mpr hab) Real.pi_pos).le N
  rwa [div_mul_cancel₀ _ Real.pi_pos.ne', add_comm a (b-a), sub_add_cancel] at h

end SteklovOdd
