import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.Core_uncompiled
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! WX01: exact rational residue data, to be instantiated from the local source.
The unknown source-specific choice of pole/jet map remains explicit. -/
noncomputable section
open scoped BigOperators
namespace NumberTheory.FrontdoorSpecialisation1

structure WX_PADIC_RESIDUE_MAP (P : PrimeFamily) where
  rowCount : PrimeIndex P → ℕ → ℕ
  pole : ∀ p h, Fin (rowCount p h) → ℤ
  jetOrder : ∀ p h, Fin (rowCount p h) → ℕ
  residueMatrix : ∀ p h, Matrix (Fin (rowCount p h)) (Fin (7*h+1)) ℚ
  leadingValuation : ∀ p h, Fin (rowCount p h) → Fin (7*h+1) → ℤ
  valuation_exact : ∀ p h i j, residueMatrix p h i j ≠ 0 →
    padicValRat p.val (residueMatrix p h i j) = leadingValuation p h i j

/-- Exact rational kernel, not a congruence kernel on an integer lattice. -/
def residueKernel (P : PrimeFamily) (W : WX_PADIC_RESIDUE_MAP P)
    (p : PrimeIndex P) (h : ℕ) (v : Coeff h) : Prop :=
  ∀ i : Fin (W.rowCount p h),
    (∑ j : Fin (7*h+1), W.residueMatrix p h i j * v j) = 0

end NumberTheory.FrontdoorSpecialisation1
