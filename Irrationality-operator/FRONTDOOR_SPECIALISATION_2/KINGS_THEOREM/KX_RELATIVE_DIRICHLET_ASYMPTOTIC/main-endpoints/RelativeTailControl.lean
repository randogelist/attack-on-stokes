import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_RELATIVE_DIRICHLET_ASYMPTOTIC.«main-endpoints».Endpoint
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! KX02 -> KX03 interface. A consequence of the exact stable KX02 band,
not a new research premise. Prepared source; native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2

/-- A fixed leading index and fixed positive constant control every later
shift. The same cutoff works simultaneously for every nonnegative lag.
The last inequality is the simpler bound used when estimating the entire
digit tail by the maximal-digit sum. -/
def RelativeShiftTailControl : Prop :=
  ∀ g : DirichletLIndex →₀ ℂ, g ≠ 0 →
    ∃ N : ℕ, 1 ≤ N ∧ ∃ a : ℝ, 0 < a ∧
      ∃ J : ℕ, ∀ r : ℕ, J ≤ r →
        a / (N : ℝ)^(2*r) ≤ ‖relationShift g r‖ ∧
        0 < ‖relationShift g r‖ ∧
        ∀ lag : ℕ,
          ‖relationShift g (r+lag)‖ ≤
            3 * ‖relationShift g r‖ / (N : ℝ)^(2*lag) ∧
          ‖relationShift g (r+lag)‖ ≤ 3 * ‖relationShift g r‖

/-- Algebraic extraction of all downstream bounds from the existing band.
No new limits, rearrangements of Dirichlet series, or coefficient
separation results are required. -/
theorem kx02_tail_control_of_band (hBand : KX02) :
    RelativeShiftTailControl := by
  intro g hg
  obtain ⟨N, hN, a, ha, J, hJ⟩ := hBand g hg
  have hNreal : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hNreal
  refine ⟨N, hN, a, ha, J, ?_⟩
  intro r hr
  have hbase := (hJ r hr).1
  have hrpow : 0 < (N : ℝ)^(2*r) := pow_pos hNpos _
  have hlo : a / (N : ℝ)^(2*r) ≤ ‖relationShift g r‖ := by
    apply (div_le_iff₀ hrpow).2
    rw [mul_comm]
    exact hbase
  refine ⟨hlo, (div_pos ha hrpow).trans_le hlo, ?_⟩
  intro lag
  have hlater : J ≤ r+lag := hr.trans (Nat.le_add_right r lag)
  have hu := (hJ (r+lag) hlater).2
  have hlagpow : 0 < (N : ℝ)^(2*lag) := pow_pos hNpos _
  have hscaled :
      (N : ℝ)^(2*r) * ((N : ℝ)^(2*lag) * ‖relationShift g (r+lag)‖) ≤
        (N : ℝ)^(2*r) * (3 * ‖relationShift g r‖) := by
    calc
      _ = (N : ℝ)^(2*(r+lag)) * ‖relationShift g (r+lag)‖ := by
        rw [Nat.mul_add, pow_add, mul_assoc]
      _ ≤ 3*a := hu
      _ ≤ 3 * ((N : ℝ)^(2*r) * ‖relationShift g r‖) :=
        mul_le_mul_of_nonneg_left hbase (by norm_num)
      _ = _ := by ring
  have hcancel :
      (N : ℝ)^(2*lag) * ‖relationShift g (r+lag)‖ ≤
        3 * ‖relationShift g r‖ :=
    le_of_mul_le_mul_left hscaled hrpow
  have hratio : ‖relationShift g (r+lag)‖ ≤
      3 * ‖relationShift g r‖ / (N : ℝ)^(2*lag) := by
    apply (le_div_iff₀ hlagpow).2
    rw [mul_comm]
    exact hcancel
  have hpowone : (1 : ℝ) ≤ (N : ℝ)^(2*lag) := one_le_pow₀ hNreal
  have hplain : 3 * ‖relationShift g r‖ / (N : ℝ)^(2*lag) ≤
      3 * ‖relationShift g r‖ := by
    apply (div_le_iff₀ hlagpow).2
    calc
      3 * ‖relationShift g r‖ = (3 * ‖relationShift g r‖) * 1 :=
        (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hpowone (by positivity)
  exact ⟨hratio, hratio.trans hplain⟩

end NumberTheory.FrontdoorSpecialisation2.Kings
