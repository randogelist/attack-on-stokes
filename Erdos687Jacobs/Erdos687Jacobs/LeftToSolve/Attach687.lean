import Erdos687Jacobs.Problem687
import Erdos687Jacobs.LeftToSolve.R1_H1_R1

open Filter
open scoped Asymptotics

namespace Erdos687Jacobs.LeftToSolve

/-- Exact selected LeftToSolve leaf, now instantiated at the original
Erdős 687 covering function Y rather than an arbitrary function. -/
abbrev ERDOS687_R1_H1_R1_H1 : Prop :=
  R1_H1_R1_H1 Erdos687Jacobs.Problem687.Y

/-- Parent endpoint after attaching the original Erdős 687 Y. -/
abbrev ERDOS687_R1_H1 : Prop :=
  R1_H1 Erdos687Jacobs.Problem687.Y

/-- The published child-to-parent transfer, specialized to the exact Y. -/
theorem erdos687_transfer :
    ERDOS687_R1_H1_R1_H1 → ERDOS687_R1_H1 := by
  intro h
  exact (transfer_is_proved Erdos687Jacobs.Problem687.Y) h

/-- The translated LeftToSolve open leaf is exactly the required
O(x log² x) estimate for the original Erdős 687 function. -/
theorem erdos687_selected_leaf_statement :
    ERDOS687_R1_H1_R1_H1 =
      (fun x : ℕ ↦ (Erdos687Jacobs.Problem687.Y x : ℝ)) =O[atTop]
        (fun x : ℕ ↦ (x : ℝ) * Real.log x ^ (2 : ℝ)) := rfl

/-- Exact Maier-Pomerance target in the FormalConjectures convention:
for every positive epsilon, Y(x) = O(x log(x)^(2+epsilon)). -/
def ERDOS687_MAIER_POMERANCE : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (fun x : ℕ ↦ (Erdos687Jacobs.Problem687.Y x : ℝ)) =O[atTop]
      (fun x : ℕ ↦ (x : ℝ) * Real.log x ^ (2 + ε))

/-- The parent estimate R1.H1 is sufficient for the actual
Maier-Pomerance target. This bypasses the unnecessarily strong
R1.H1.R1.H1 child estimate O(x log² x). -/
theorem erdos687_maier_pomerance_of_parent :
    ERDOS687_R1_H1 → ERDOS687_MAIER_POMERANCE := by
  rintro ⟨C, hC, hY⟩ ε hε
  exact hY.trans (analytic_H2 C ε hε)

end Erdos687Jacobs.LeftToSolve
