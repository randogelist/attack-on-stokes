import MasterPackage.AffineSingularSeriesPositivityV33

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AffinePrimitiveLocalArithmeticV34

open ChallengerDefinitions
open AffinePrimePowerNativeBoundV32

attribute [local instance] Classical.propDecidable

/-!
# V34 primitive affine arithmetic — UNCOMPILED

The first isolated arithmetic rib contains only coefficient primitivity,
ratio rigidity, and the elementary envelope bounds.  It deliberately stops
before any `ZMod` root construction.  This makes the first identities a
separate native target rather than coupling them to the complete local-root
argument.
-/

/-- Admissibility forces each affine form to have coprime coefficients. -/
theorem affine_coefficients_coprime
    (S : FiniteAffineSystem) (hAdm : S.Admissible)
    (L : AffineForm) (hL : L ∈ S.forms) :
    Nat.Coprime L.slope L.intercept := by
  by_contra h
  obtain ⟨p, hp, ha, hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  obtain ⟨r, _hr, hav⟩ := hAdm p hp
  have hd : p ∣ L.eval r := by
    unfold AffineForm.eval
    exact dvd_add (dvd_mul_of_dvd_left ha r) hb
  exact hav L hL (Nat.dvd_iff_mod_eq_zero.mp hd)

/-- Positive primitive coefficient pairs are determined by their ratio. -/
theorem affine_eq_of_cross_products
    (L K : AffineForm)
    (hLa : 0 < L.slope) (hKa : 0 < K.slope)
    (hL : Nat.Coprime L.slope L.intercept)
    (hK : Nat.Coprime K.slope K.intercept)
    (hcross : L.slope * K.intercept = K.slope * L.intercept) :
    L = K := by
  have hdivLK : L.slope ∣ K.slope := by
    have hdivprod : L.slope ∣ K.slope * L.intercept := by
      rw [← hcross]
      exact dvd_mul_right _ _
    exact hL.dvd_of_dvd_mul_right hdivprod
  have hdivKL : K.slope ∣ L.slope := by
    have hdivprod : K.slope ∣ L.slope * K.intercept := by
      rw [hcross]
      exact dvd_mul_right _ _
    exact hK.dvd_of_dvd_mul_right hdivprod
  have ha : L.slope = K.slope := Nat.dvd_antisymm hdivLK hdivKL
  have hmul : L.slope * L.intercept = L.slope * K.intercept := by
    calc
      L.slope * L.intercept = K.slope * L.intercept := by rw [ha]
      _ = L.slope * K.intercept := hcross.symm
  have hb : L.intercept = K.intercept :=
    Nat.eq_of_mul_eq_mul_left hLa hmul
  cases L
  cases K
  simp_all

/-- Each coefficient is bounded by the fixed finite-system envelope. -/
theorem affine_coefficients_le_envelope
    (S : FiniteAffineSystem) (L : AffineForm) (hL : L ∈ S.forms) :
    L.slope ≤ affineEnvelopeCoefficient S ∧
      L.intercept ≤ affineEnvelopeCoefficient S := by
  have h : L.slope + L.intercept ≤
      ∑ K ∈ S.forms, (K.slope + K.intercept) := by
    exact Finset.single_le_sum
      (f := fun K : AffineForm => K.slope + K.intercept)
      (fun K _ => Nat.zero_le (K.slope + K.intercept)) hL
  unfold affineEnvelopeCoefficient
  omega

/-- A prime above the squared envelope exceeds every slope. -/
theorem slope_lt_of_large_prime
    (S : FiniteAffineSystem) (L : AffineForm) (hL : L ∈ S.forms)
    (p : ℕ) (hp : affineEnvelopeCoefficient S ^ 2 < p) :
    L.slope < p := by
  let A := affineEnvelopeCoefficient S
  have hA : 1 ≤ A := affineEnvelopeCoefficient_pos S
  have hAsq : A ≤ A ^ 2 := by
    calc
      A = A * 1 := by simp
      _ ≤ A * A := Nat.mul_le_mul_left A hA
      _ = A ^ 2 := by ring
  exact ((affine_coefficients_le_envelope S L hL).1.trans hAsq).trans_lt hp

/-- A prime above the squared envelope exceeds every coefficient cross product. -/
theorem cross_product_lt_of_large_prime
    (S : FiniteAffineSystem) (L K : AffineForm)
    (hL : L ∈ S.forms) (hK : K ∈ S.forms)
    (p : ℕ) (hp : affineEnvelopeCoefficient S ^ 2 < p) :
    L.slope * K.intercept < p := by
  have h := Nat.mul_le_mul
    (affine_coefficients_le_envelope S L hL).1
    (affine_coefficients_le_envelope S K hK).2
  rw [← pow_two] at h
  exact h.trans_lt hp

#print axioms MasterPackage.AffinePrimitiveLocalArithmeticV34.affine_coefficients_coprime
#print axioms MasterPackage.AffinePrimitiveLocalArithmeticV34.affine_eq_of_cross_products
#print axioms MasterPackage.AffinePrimitiveLocalArithmeticV34.affine_coefficients_le_envelope
#print axioms MasterPackage.AffinePrimitiveLocalArithmeticV34.slope_lt_of_large_prime
#print axioms MasterPackage.AffinePrimitiveLocalArithmeticV34.cross_product_lt_of_large_prime

end MasterPackage.AffinePrimitiveLocalArithmeticV34
