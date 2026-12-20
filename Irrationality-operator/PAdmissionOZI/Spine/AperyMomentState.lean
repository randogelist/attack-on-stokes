import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic.Linarith

/-!
Apéry-anchored odd-zeta moment interface.

This module records the odd-zeta values as the corresponding real
Riemann-zeta moments. The separate Hilbert-space spectral realization
remains a research construction and is not asserted here.
-/

noncomputable section

namespace PAdmissionOZI

def oddZetaReal (k : ℕ) : ℝ :=
  (riemannZeta ((2 * (k : ℝ) + 3 : ℝ) : ℂ)).re

theorem oddZeta_im_eq_zero (k : ℕ) :
    (riemannZeta ((2 * (k : ℝ) + 3 : ℝ) : ℂ)).im = 0 := by
  apply riemannZeta_im_eq_zero_of_one_lt
  linarith [Nat.cast_nonneg (α := ℝ) k]

theorem oddZeta_eq_realCast (k : ℕ) :
    riemannZeta ((2 * (k : ℝ) + 3 : ℝ) : ℂ) =
      (oddZetaReal k : ℂ) := by
  apply Complex.ext
  · simp [oddZetaReal]
  · simpa [oddZetaReal] using oddZeta_im_eq_zero k

/-- The odd-zeta moment, kept as a named arithmetic anchor. -/
def aperyMomentComplex (k : ℕ) : ℂ :=
  riemannZeta ((2 * (k : ℝ) + 3 : ℝ) : ℂ)

theorem aperyMomentComplex_eq_riemannZeta (k : ℕ) :
    aperyMomentComplex k =
      riemannZeta ((2 * (k : ℝ) + 3 : ℝ) : ℂ) := by
  rfl

def aperyMomentReal (k : ℕ) : ℝ :=
  (aperyMomentComplex k).re

theorem aperyMomentReal_eq_oddZetaReal (k : ℕ) :
    aperyMomentReal k = oddZetaReal k := by
  rfl

theorem aperyBaseMass_eq_zetaThree :
    aperyMomentComplex 0 = riemannZeta (3 : ℂ) := by
  simp [aperyMomentComplex]

end PAdmissionOZI
