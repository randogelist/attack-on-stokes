import OZDI_asym.LogarithmicDensity.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The additive error in the projective height estimate becomes arbitrarily small. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.LogarithmicDensity

open Filter

def projectionError (n : ℕ) : ℝ :=
  (4 * Real.log (Real.log n) + 2 * Real.log 8 + 3) / Real.log n

theorem projectionError_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, projectionError n ≤ ε := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : 0 < ε / 8 := by positivity
  filter_upwards [hlog.eventually_ge_atTop 1,
    hlog.eventually_ge_atTop ((2 * Real.log 8 + 3 - 4 * Real.log (ε / 8)) / (ε / 2))]
    with n hn hlarge
  have hx : 0 < Real.log n := zero_lt_one.trans_le hn
  have hconst := (div_le_iff₀ (half_pos hε)).mp hlarge
  have htan := Real.log_le_sub_one_of_pos (mul_pos hx ht)
  rw [Real.log_mul hx.ne' ht.ne'] at htan
  unfold projectionError
  apply (div_le_iff₀ hx).mpr
  nlinarith only [hconst, htan]

end Secondgen.Admission.OZDIAsym.LogarithmicDensity

end
