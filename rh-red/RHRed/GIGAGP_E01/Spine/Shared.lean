import New.Endgame.LongForms
import Mathlib.Algebra.Order.Floor.Semiring

/-!
GIGA_GP E01 · Shared
Adapted from the New/ sources in the compact GRH proof by Levent Alpöge
with Claude, copyright 2026 Anthropic, PBC. Licensed under Apache 2.0.
Source revision 3038dd369aadc77de952249f68bc0b729c222e5c, attack-on-stokes.
Common definitions for the short rows, heights and exponent table.
-/

set_option autoImplicit true

section
open Finset Module Parameters Real Stirling Submodule LevelPlaces.LevelForm
variable {P} (D : Data P)

noncomputable def Data.gpIndexPower (nt p : ℕ) : ℕ :=
  nt * ⌊D.allowedLoss p * finrank ℂ D.Column⌋₊

noncomputable def Data.gpIndex (nt p : ℕ) : ℝ :=
  (D.gpIndexPower nt p : ℝ) * log p

def Data.GPIndexLe {n} (y : Fin n → D.rows) (nt : ℕ) δ := let e := D.gpIndex nt; (∀ U, ∑ l ∈ U, e l ≤ δ) ∧
  ∀ l [Fact l.Prime] (ι : PadicPlace l) ϑ, l.Coprime ϑ.levelNorm → ∃ u :
  Matrix _ _ embValRing, (-e l).exp ≤ ‖ιₚ u.det‖ ∧ ∀ i, D.Θ ϑ (∑ k, u i k • y k) ∈ integralForms ι
end

namespace Data
open Finset Real
variable {P : Parameters}

noncomputable def gpJet (D : Data P) := ∑ τ, D.jetSize (D.w 0 τ)

noncomputable def gpLiftArch (D : Data P) : ℝ :=
  D.rowDim * (2 * (D.r * D.B₀) + D.k * (3 * D.B₀ - D.gpJet))

end Data

namespace GPArithmetic
open Finset Real
noncomputable section
variable {Q : Parameters} (D : Data Q)

def gpLoose (p : ℕ) : ℝ := rowBudget D p * log p
def gpProjection (p : ℕ) : ℝ :=
  (D.rowDim : ℝ) * D.m * ((D.r : ℝ) + D.k) * gpLoose D p
def gpTableCost (nt p : ℕ) : ℝ := 2 * D.gpIndex nt p + gpProjection D p

def gpPrimes := (range ⌈D.x₁⌉₊).filter Nat.Prime
def gpExponent (p : ℕ) := ⌈2 * (D.rowDim : ℝ) * D.m * D.k * D.forcedPart p⌉₊
def gpPplus : ℂ := ∏ p ∈ gpPrimes D, (p : ℂ) ^ gpExponent D p

end
end GPArithmetic
