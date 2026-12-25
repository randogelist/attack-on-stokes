import OMAStatements.S_mo_428490
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
MO-428490 pre-Lean source candidate.
Static preparation only: this file has NOT been compiled by Leaner-04.
It preserves the public OMA.S_mo_428490 definitions and adds the first
two polynomial bridge endpoints. Do not treat declarations as verified
until the authorized native worker builds this exact file.
-/

namespace OMA.MO428490_Prelean

open Polynomial
open Polynomial.Chebyshev

/-- Identify the public V recurrence with the native Vieta–Lucas C polynomial. -/
theorem V_eq_C_eval (n : ℕ) (c : ℤ) :
    OMA.S_mo_428490.V n c =
      (Polynomial.Chebyshev.C ℤ (n : ℤ)).eval c := by
  induction n using Nat.twoStepInduction with
  | zero =>
      simp [OMA.S_mo_428490.V, Polynomial.Chebyshev.C_zero]
  | one =>
      simp [OMA.S_mo_428490.V, Polynomial.Chebyshev.C_one]
  | more n h₁ h₂ =>
      simp [OMA.S_mo_428490.V, h₁, h₂,
        Polynomial.Chebyshev.C_add_two]

/-- Chebyshev composition for the exact public recurrence V. -/
theorem V_comp (i j : ℕ) (c : ℤ) :
    OMA.S_mo_428490.V j (OMA.S_mo_428490.V i c) =
      OMA.S_mo_428490.V (i * j) c := by
  rw [V_eq_C_eval, V_eq_C_eval, V_eq_C_eval]
  have h := congrArg (fun P : Polynomial ℤ => P.eval c)
    (Polynomial.Chebyshev.C_mul ℤ (j : ℤ) (i : ℤ))
  simpa [Polynomial.eval_comp, Int.mul_comm] using h.symm

end OMA.MO428490_Prelean
