import Mathlib.Data.Real.Basic

namespace Erdos687Jacobs.Spine

/-- A stage records the nominal removal fraction and its additive error. -/
abbrev OccupancyStage := ℝ × ℝ

/-- Multiplicative survival factor after a finite list of stages. -/
def occupancyFactor : List OccupancyStage → ℝ
  | [] => 1
  | (α, _) :: stages => (1 - α) * occupancyFactor stages

/-- The later-stage-weighted additive error budget. -/
def occupancyError : List OccupancyStage → ℝ
  | [] => 0
  | (_, e) :: stages => e * occupancyFactor stages + occupancyError stages

/-- Exact recurrence obtained by applying each removal stage in order. -/
def occupancyRun (s : ℝ) : List OccupancyStage → ℝ
  | [] => s
  | (α, e) :: stages => occupancyRun ((1 - α) * s - e) stages

/-- D16: exact multiplicative first-removal recurrence. -/
theorem occupancyRun_eq (s : ℝ) (stages : List OccupancyStage) :
    occupancyRun s stages =
      s * occupancyFactor stages - occupancyError stages := by
  induction stages generalizing s with
  | nil => simp [occupancyRun, occupancyFactor, occupancyError]
  | cons stage tail ih =>
      rcases stage with ⟨α, e⟩
      simp only [occupancyRun, occupancyFactor, occupancyError]
      rw [ih]
      ring

/-- The weighted error budget is sufficient to leave a nonnegative
survivor mass after all stages. -/
theorem occupancyRun_nonneg_of_budget
    (s : ℝ) (stages : List OccupancyStage)
    (hbudget : occupancyError stages ≤ s * occupancyFactor stages) :
    0 ≤ occupancyRun s stages := by
  rw [occupancyRun_eq]
  linarith

end Erdos687Jacobs.Spine
