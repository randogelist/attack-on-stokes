import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-! # Finite weighted moments on arbitrary real nodes. -/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry

def moment {d : ℕ} (w z : Fin d → ℝ) (c : Fin d → ℂ) (n : ℕ) : ℂ :=
  ∑ i, c i * (w i : ℂ) * (z i : ℂ) ^ n

/-- The same factorial weight occurs in the finite matrix and the full energy. -/
def denom (n : ℕ) : ℝ := (n.factorial : ℝ) * ((n + 1).factorial : ℝ)

theorem denom_pos (n : ℕ) : 0 < denom n :=
  mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))
    (Nat.cast_pos.mpr (Nat.factorial_pos (n + 1)))

end PrimeRadialHeatIsometry

end
