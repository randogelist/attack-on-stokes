import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta

/-!
MO-428490 quadratic-formula / Vieta pre-Lean bridge.
This is a source candidate, not a compiled theorem. It isolates the
split-discriminant root pair over an arbitrary field extension.
-/

noncomputable section

namespace OMA.MO428490_Prelean_QuadraticFormula

open Polynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [NeZero (2 : K)]

/-- A square root of c²-4 gives the two reciprocal roots of
X²-cX+1 after mapping into any field extension. -/
theorem reciprocal_quadratic_aroots_of_discriminant
    (c s : K) (hD : s^2 = c^2 - 4) :
    (C (1 : K) * X^2 + C (-c) * X + C (1 : K)).aroots L =
      {(algebraMap K L c + algebraMap K L s) / 2,
       (algebraMap K L c - algebraMap K L s) / 2} := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne _
  have h2L : (2 : L) ≠ 0 := by
    simpa using (map_ne_zero (algebraMap K L) h2)
  have hD' :
      (algebraMap K L s)^2 =
        (algebraMap K L c)^2 - 4 := by
    have h := congrArg (algebraMap K L) hD
    simpa [map_sub, map_pow] using h
  have hsum :
      (algebraMap K L c + algebraMap K L s) / 2 +
        (algebraMap K L c - algebraMap K L s) / 2 =
          algebraMap K L c := by
    field_simp [h2L]
    ring
  have hprod :
      ((algebraMap K L c + algebraMap K L s) / 2) *
        ((algebraMap K L c - algebraMap K L s) / 2) = 1 := by
    field_simp [h2L]
    nlinarith [hD']
  apply (Polynomial.aroots_quadratic_eq_pair_iff_of_ne_zero
    (T := K) (S := L) (a := 1) (b := -c) (c := 1)
    (x1 := (algebraMap K L c + algebraMap K L s) / 2)
    (x2 := (algebraMap K L c - algebraMap K L s) / 2)
    (by simp)).2
  constructor
  · simpa [hsum]
  · simpa [hprod]

/-- The two split roots are reciprocal. -/
theorem reciprocal_quadratic_root_product
    (c s : K) (hD : s^2 = c^2 - 4) :
    ((algebraMap K L c + algebraMap K L s) / 2) *
      ((algebraMap K L c - algebraMap K L s) / 2) = 1 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne _
  have h2L : (2 : L) ≠ 0 := by
    simpa using (map_ne_zero (algebraMap K L) h2)
  have hD' :
      (algebraMap K L s)^2 =
        (algebraMap K L c)^2 - 4 := by
    have h := congrArg (algebraMap K L) hD
    simpa [map_sub, map_pow] using h
  field_simp [h2L]
  nlinarith [hD']

end OMA.MO428490_Prelean_QuadraticFormula
