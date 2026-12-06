import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The native Chebyshev-to-LCM denominator bridge

Prepared against Lean 4.33.0 and Mathlib
`db584cd6d46c92f209a44c0f1c829460d327499d`.

The finite identity is an existing Mathlib theorem.  The estimates below
use an explicit bound for the actual `Chebyshev.psi`; they do not declare
a PNT axiom, use an irrationality theorem, or import the old PNT package.

This source has not yet been checked by the assigned native Lean worker.
-/

open Filter

namespace Zeta3Native

/-- Exact finite identification for the canonical interval LCM. -/
theorem log_lcmUpto_eq_psi (n : ℕ) :
    Real.log (Nat.lcmUpto n : ℝ) = Chebyshev.psi (n : ℝ) :=
  (Chebyshev.psi_eq_log_lcmUpto n).symm

/-- A bound for the actual prime-power sum controls every natural power
of the LCM.  The hypotheses keep the exponential base and its budget explicit. -/
theorem lcmUpto_pow_le_pow_of_psi_budget
    (n k : ℕ) {a c : ℝ} (ha : 0 < a)
    (hbudget : (k : ℝ) * c ≤ Real.log a)
    (hpsi : Chebyshev.psi (n : ℝ) ≤ c * (n : ℝ)) :
    (Nat.lcmUpto n : ℝ) ^ k ≤ a ^ n := by
  have hd : 0 < (Nat.lcmUpto n : ℝ) :=
    Nat.cast_pos.mpr (Nat.lcmUpto_pos n)
  apply (Real.log_le_log_iff (pow_pos hd k) (pow_pos ha n)).mp
  simp only [Real.log_pow, log_lcmUpto_eq_psi]
  calc
    (k : ℝ) * Chebyshev.psi (n : ℝ)
        ≤ (k : ℝ) * (c * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hpsi (Nat.cast_nonneg k)
    _ = ((k : ℝ) * c) * (n : ℝ) := by ring
    _ ≤ Real.log a * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg n)
    _ = (n : ℝ) * Real.log a := by ring

/-- The cubic denominator budget used by the Beukers linear form. -/
theorem lcmUpto_cube_le_pow_of_psi_budget
    (n : ℕ) {a c : ℝ} (ha : 0 < a)
    (hbudget : 3 * c ≤ Real.log a)
    (hpsi : Chebyshev.psi (n : ℝ) ≤ c * (n : ℝ)) :
    (Nat.lcmUpto n : ℝ) ^ 3 ≤ a ^ n := by
  exact lcmUpto_pow_le_pow_of_psi_budget n 3 ha
    (by simpa only [Nat.cast_ofNat] using hbudget) hpsi

/-- Eventual actual-psi bounds transfer directly to eventual cubic LCM bounds. -/
theorem eventually_lcmUpto_cube_le_pow_of_psi_budget
    {a c : ℝ} (ha : 0 < a) (hbudget : 3 * c ≤ Real.log a)
    (hpsi : ∀ᶠ n : ℕ in atTop,
      Chebyshev.psi (n : ℝ) ≤ c * (n : ℝ)) :
    ∀ᶠ n : ℕ in atTop, (Nat.lcmUpto n : ℝ) ^ 3 ≤ a ^ n := by
  exact hpsi.mono fun n hn ↦
    lcmUpto_cube_le_pow_of_psi_budget n ha hbudget hn

/-- The exact base-21 estimate consumed by the preserved original argument. -/
theorem lcmUpto_cube_le_twentyone_pow_of_psi_le
    (n : ℕ)
    (hpsi : Chebyshev.psi (n : ℝ) ≤
      (Real.log (21 : ℝ) / 3) * (n : ℝ)) :
    (Nat.lcmUpto n : ℝ) ^ 3 ≤ (21 : ℝ) ^ n := by
  refine lcmUpto_cube_le_pow_of_psi_budget n
    (a := (21 : ℝ)) (c := Real.log (21 : ℝ) / 3) (by norm_num) ?_ hpsi
  calc
    (3 : ℝ) * (Real.log (21 : ℝ) / 3) = Real.log (21 : ℝ) := by ring
    _ ≤ Real.log (21 : ℝ) := le_rfl

/-- A direct native replacement for the original PNT-to-denominator edge. -/
theorem eventually_lcmUpto_cube_le_twentyone_pow_of_psi_le
    (hpsi : ∀ᶠ n : ℕ in atTop,
      Chebyshev.psi (n : ℝ) ≤
        (Real.log (21 : ℝ) / 3) * (n : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.lcmUpto n : ℝ) ^ 3 ≤ (21 : ℝ) ^ n := by
  exact hpsi.mono fun n hn ↦
    lcmUpto_cube_le_twentyone_pow_of_psi_le n hn

end Zeta3Native
