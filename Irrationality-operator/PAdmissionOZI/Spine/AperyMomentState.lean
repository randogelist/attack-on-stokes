import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
Apéry-anchored odd-zeta moment interface.

This module records the exact L-series identity for the odd-zeta moments.
It does not yet construct the ℓ² spectral operator or prove the full
Hilbert-space realization; those are not dependencies of the conditional
KINGS receiver.
-/

noncomputable section

open ArithmeticFunction

namespace PAdmissionOZI

/-- The real odd-zeta value used by the Apéry-anchored polynomial
    evaluation map. -/
def oddZetaReal (k : ℕ) : ℝ :=
  (riemannZeta ((2 * (k : ℝ) + 3 : ℝ) : ℂ)).re

theorem oddZeta_im_eq_zero (k : ℕ) :
    (riemannZeta ((2 * (k : ℝ) + 3 : ℝ) : ℂ)).im = 0 := by
  apply riemannZeta_im_eq_zero_of_one_lt
  change 1 < 2 * (k : ℝ) + 3
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  linarith

theorem oddZeta_eq_realCast (k : ℕ) :
    riemannZeta ((2 * (k : ℝ) + 3 : ℝ) : ℂ) =
      (oddZetaReal k : ℂ) := by
  apply Complex.ext
  · simp [oddZetaReal]
  · simpa [oddZetaReal] using oddZeta_im_eq_zero k

/-- The L-series moment at odd weight 2k+3. -/
def aperyMomentComplex (k : ℕ) : ℂ :=
  L 1 ((2 * (k : ℝ) + 3 : ℝ) : ℂ)

/-- The L-series moment is exactly the Riemann zeta value. -/
theorem aperyMomentComplex_eq_riemannZeta (k : ℕ) :
    aperyMomentComplex k =
      riemannZeta ((2 * (k : ℝ) + 3 : ℝ) : ℂ) := by
  unfold aperyMomentComplex
  apply LSeries_one_eq_riemannZeta
  change 1 < 2 * (k : ℝ) + 3
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  linarith

/-- The real Apéry moment agrees with the real odd-zeta evaluation
    used by the finite-polynomial carrier. -/
def aperyMomentReal (k : ℕ) : ℝ :=
  (aperyMomentComplex k).re

theorem aperyMomentReal_eq_oddZetaReal (k : ℕ) :
    aperyMomentReal k = oddZetaReal k := by
  simp [aperyMomentReal, aperyMomentComplex_eq_riemannZeta, oddZetaReal]

/-- Apéry's base mass is the first odd-zeta moment. -/
theorem aperyBaseMass_eq_zetaThree :
    aperyMomentComplex 0 = riemannZeta (3 : ℂ) := by
  simpa [aperyMomentComplex] using
    aperyMomentComplex_eq_riemannZeta 0

end PAdmissionOZI
