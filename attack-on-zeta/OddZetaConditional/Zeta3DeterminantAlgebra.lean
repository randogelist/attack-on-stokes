import OddZetaConditional.Zeta3AffineDeterminant
import OddZetaConditional.Zeta3CauchyPositivity

/-!
# Discharging the finite algebra inputs for the actual zeta(3) determinant

The adjacent-difference identity identifies the rational slope with a
finite matrix determinant. The Cauchy/Schur positivity theorem proves
the corresponding real determinant positive. Rational casting transfers
that result back, removing the former nonzero-slope input.

These are all-order finite algebra theorems. They do not prove the
zeta approximation error or cofinal arithmetic certificate.

PREPARED_SOURCE: static review only; native elaboration is unobserved.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3DeterminantAlgebra

open Zeta3ReciprocalCubes Zeta3AffineDeterminant Zeta3CauchyPositivity

/-- Casting the rational matrix gives exactly the real matrix whose
positive definiteness was proved by finite Cauchy algebra. -/
theorem cubeDifferenceRat_map (n : ℕ) :
    (cubeDifferenceRat n).map (fun q : ℚ => (q : ℝ)) = cubeDifference n := by
  ext i j
  simp [cubeDifferenceRat, cubeDifference, Matrix.map_apply, Matrix.of_apply, Nat.cast_add]

theorem cubeDifferenceRat_det_cast (n : ℕ) :
    ((cubeDifferenceRat n).det : ℝ) = (cubeDifference n).det := by
  rw [Rat.cast_det, cubeDifferenceRat_map]

theorem cubeDifferenceRat_det_pos (n : ℕ) :
    0 < (cubeDifferenceRat n).det := by
  have h : (0 : ℝ) < ((cubeDifferenceRat n).det : ℝ) := by
    rw [cubeDifferenceRat_det_cast]
    exact cubeDifference_det_pos n
  exact_mod_cast h

/-- The actual weight-three determinant has strictly positive slope at
every order, including order zero. No positivity input is supplied. -/
theorem momentDet_slope_pos (n : ℕ) :
    0 < momentDet 3 n 1 - momentDet 3 n 0 := by
  rw [momentDet_slope_eq_cubeDifferenceRat_det]
  exact cubeDifferenceRat_det_pos n

theorem momentDet_slope_ne_zero (n : ℕ) :
    momentDet 3 n 1 - momentDet 3 n 0 ≠ 0 :=
  (momentDet_slope_pos n).ne'

/-- The actual determinant has the existing rational root as its unique
zero. Both formerly external finite-algebra hypotheses are discharged. -/
theorem momentDet_eq_zero_iff (n : ℕ) (X : ℚ) :
    momentDet 3 n X = 0 ↔ X = determinantRoot 3 n :=
  Zeta3AffineDeterminant.momentDet_eq_zero_iff 3 n X
    (momentDet_slope_ne_zero n)

theorem momentDet_determinantRoot_eq_zero (n : ℕ) :
    momentDet 3 n (determinantRoot 3 n) = 0 :=
  (momentDet_eq_zero_iff n (determinantRoot 3 n)).2 rfl

/-- A normalized reciprocal-cube annihilator selects the existing root.
Normalization and the finite equations are the only arguments. -/
theorem candidate_eq_determinantRoot {n : ℕ} (c : Fin (n + 1) → ℚ)
    (hc : IsNormalizedCubeAnnihilator c) :
    candidate c = determinantRoot 3 n :=
  Zeta3AffineDeterminant.candidate_eq_determinantRoot c hc
    (momentDet_slope_ne_zero n)

end AttackOnZeta.Zeta3DeterminantAlgebra
