import OddZetaConditional.Zeta3DeterminantAlgebra

/-!
# Explicit coefficient certificates for the actual zeta-three roots

An integer coefficient vector, its nonzero sum, its finite reciprocal-cube
rows, and one harmonic readout certify the existing determinant root.
Normalization is proved once here. No determinant of the explicit large
matrix needs to be expanded by a finite certificate.

The certificate contains only finite rational equalities. It assumes no
zeta enclosure, minimum, cofinality statement, or irrationality result.

PREPARED_SOURCE: static preparation only; no native result is claimed for
this new module.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3ExplicitRootCertificate

open scoped BigOperators
open Zeta3ReciprocalCubes

/-- Finite data for an unnormalized integer annihilator and its readout. -/
structure IntegerRootCertificate {n : ℕ} (p : Fin (n + 1) → ℤ)
    (S : ℤ) (r : ℚ) : Prop where
  sum_ne_zero : S ≠ 0
  sum_eq : (∑ i, p i) = S
  rows : ∀ j : Fin n,
    (∑ i, (p i : ℚ) / (((i.val + j.val + 1 : ℕ) : ℚ) ^ 3)) = 0
  readout : (∑ i, (p i : ℚ) * harmonic 3 i.val) = (S : ℚ) * r

def normalizedCoefficients {n : ℕ} (p : Fin (n + 1) → ℤ) (S : ℤ) :
    Fin (n + 1) → ℚ := fun i => (p i : ℚ) / (S : ℚ)

/-- Integer normalization and finite rows give the existing rational API. -/
theorem normalized_isAnnihilator {n : ℕ} {p : Fin (n + 1) → ℤ}
    {S : ℤ} {r : ℚ} (h : IntegerRootCertificate p S r) :
    IsNormalizedCubeAnnihilator (normalizedCoefficients p S) := by
  have hS : (S : ℚ) ≠ 0 := by exact_mod_cast h.sum_ne_zero
  have hsum : (∑ i, (p i : ℚ)) = (S : ℚ) := by exact_mod_cast h.sum_eq
  constructor
  · change (∑ i, (p i : ℚ) / (S : ℚ)) = 1
    rw [← Finset.sum_div, hsum, div_self hS]
  · intro j hj
    change (∑ i, ((p i : ℚ) / (S : ℚ)) /
      (((i.val + j + 1 : ℕ) : ℚ) ^ 3)) = 0
    calc
      _ = (∑ i, (p i : ℚ) /
          (((i.val + j + 1 : ℕ) : ℚ) ^ 3)) / (S : ℚ) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        simp only [div_eq_mul_inv]
        ring
      _ = 0 := by rw [h.rows ⟨j, hj⟩, zero_div]

/-- The supplied unnormalized harmonic equation normalizes to r exactly. -/
theorem normalized_readout {n : ℕ} {p : Fin (n + 1) → ℤ}
    {S : ℤ} {r : ℚ} (h : IntegerRootCertificate p S r) :
    candidate (normalizedCoefficients p S) = r := by
  have hS : (S : ℚ) ≠ 0 := by exact_mod_cast h.sum_ne_zero
  change (∑ i, ((p i : ℚ) / (S : ℚ)) * harmonic 3 i.val) = r
  calc
    _ = (∑ i, (p i : ℚ) * harmonic 3 i.val) / (S : ℚ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ((S : ℚ) * r) / (S : ℚ) := by rw [h.readout]
    _ = r := by field_simp [hS] <;> ring

/-- A certificate identifies determinantRoot itself, using the proved
all-order nonzero-slope theorem rather than a matrix expansion. -/
theorem determinantRoot_eq {n : ℕ} {p : Fin (n + 1) → ℤ}
    {S : ℤ} {r : ℚ} (h : IntegerRootCertificate p S r) :
    determinantRoot 3 n = r := by
  calc
    determinantRoot 3 n = candidate (normalizedCoefficients p S) :=
      (Zeta3DeterminantAlgebra.candidate_eq_determinantRoot
        (normalizedCoefficients p S) (normalized_isAnnihilator h)).symm
    _ = r := normalized_readout h

/-- An explicitly reduced quotient exposes its numerator and denominator
without asking a decision procedure to unfold rational division. -/
theorem quotient_num_den (U : ℤ) (V : ℕ) (hV : V ≠ 0)
    (hUV : U.natAbs.Coprime V) :
    ((U : ℚ) / (V : ℚ)).num = U ∧
      ((U : ℚ) / (V : ℚ)).den = V := by
  let q : ℚ := ⟨U, V, hV, hUV⟩
  have hq : (U : ℚ) / (V : ℚ) = q := by
    change (q.num : ℚ) / (q.den : ℚ) = q
    exact Rat.num_div_den q
  constructor <;> rw [hq]

end AttackOnZeta.Zeta3ExplicitRootCertificate
