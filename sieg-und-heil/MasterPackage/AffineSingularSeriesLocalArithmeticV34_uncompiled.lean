import MasterPackage.AffineRootCountLocalArithmeticV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AffineSingularSeriesLocalArithmeticV34

open ChallengerDefinitions
open AffinePrimitiveLocalArithmeticV34
open AffineLargePrimeRootArithmeticV34
open AffineRootCountLocalArithmeticV34

/-!
# V34 local affine arithmetic stage — UNCOMPILED

Compatibility facade over the dependency-isolated V34 micro stages:

* Stage 1A: primitive coefficients and coefficient envelopes;
* Stage 1B: affine root existence, uniqueness, and common-root rigidity;
* Stage 1C: eventual equality of the local root count and the number of forms.

This file no longer imports V32 or V33.  It retains the historical namespace
and theorem names for the aggregate Stage-1 audit, while delegating every proof
to the smaller ribs.
-/

abbrev affineEnvelopeCoefficient :=
  AffinePrimitiveLocalArithmeticV34.affineEnvelopeCoefficientV34

theorem affineEnvelopeCoefficient_pos (S : FiniteAffineSystem) :
    0 < affineEnvelopeCoefficient S :=
  AffinePrimitiveLocalArithmeticV34.affineEnvelopeCoefficientV34_pos S

theorem affine_coefficients_coprime
    (S : FiniteAffineSystem) (hAdm : S.Admissible)
    (L : AffineForm) (hL : L ∈ S.forms) :
    Nat.Coprime L.slope L.intercept :=
  AffinePrimitiveLocalArithmeticV34.affine_coefficients_coprime
    S hAdm L hL

theorem affine_eq_of_cross_products
    (L K : AffineForm)
    (hLa : 0 < L.slope) (hKa : 0 < K.slope)
    (hL : Nat.Coprime L.slope L.intercept)
    (hK : Nat.Coprime K.slope K.intercept)
    (hcross : L.slope * K.intercept = K.slope * L.intercept) :
    L = K :=
  AffinePrimitiveLocalArithmeticV34.affine_eq_of_cross_products
    L K hLa hKa hL hK hcross

theorem affine_coefficients_le_envelope
    (S : FiniteAffineSystem) (L : AffineForm) (hL : L ∈ S.forms) :
    L.slope ≤ affineEnvelopeCoefficient S ∧
      L.intercept ≤ affineEnvelopeCoefficient S :=
  AffinePrimitiveLocalArithmeticV34.affine_coefficients_le_envelope S L hL

theorem slope_lt_of_large_prime
    (S : FiniteAffineSystem) (L : AffineForm) (hL : L ∈ S.forms)
    (p : ℕ) (hp : affineEnvelopeCoefficient S ^ 2 < p) :
    L.slope < p :=
  AffinePrimitiveLocalArithmeticV34.slope_lt_of_large_prime S L hL p hp

theorem cross_product_lt_of_large_prime
    (S : FiniteAffineSystem) (L K : AffineForm)
    (hL : L ∈ S.forms) (hK : K ∈ S.forms)
    (p : ℕ) (hp : affineEnvelopeCoefficient S ^ 2 < p) :
    L.slope * K.intercept < p :=
  AffinePrimitiveLocalArithmeticV34.cross_product_lt_of_large_prime
    S L K hL hK p hp

theorem affine_root_exists
    (L : AffineForm) (p : ℕ) (hp : p.Prime)
    (hLa : 0 < L.slope) (hLap : L.slope < p) :
    ∃ r : ℕ, r < p ∧ L.eval r % p = 0 :=
  AffineLargePrimeRootArithmeticV34.affine_root_exists
    L p hp hLa hLap

theorem affine_root_unique
    (L : AffineForm) (p : ℕ) (hp : p.Prime)
    (hLa : 0 < L.slope) (hLap : L.slope < p)
    (r s : ℕ) (hr : r < p) (hs : s < p)
    (hr0 : L.eval r % p = 0) (hs0 : L.eval s % p = 0) :
    r = s :=
  AffineLargePrimeRootArithmeticV34.affine_root_unique
    L p hp hLa hLap r s hr hs hr0 hs0

theorem affine_eq_of_common_large_prime_root
    (S : FiniteAffineSystem) (hEligible : S.Eligible)
    (L K : AffineForm) (hL : L ∈ S.forms) (hK : K ∈ S.forms)
    (p r : ℕ) (hp : p.Prime)
    (hLarge : affineEnvelopeCoefficient S ^ 2 < p)
    (hrL : L.eval r % p = 0) (hrK : K.eval r % p = 0) :
    L = K :=
  AffineLargePrimeRootArithmeticV34.affine_eq_of_common_large_prime_root
    S hEligible L K hL hK p r hp hLarge hrL hrK

theorem localRootCount_eq_card_of_large_prime
    (S : FiniteAffineSystem) (hEligible : S.Eligible)
    (p : ℕ) (hp : p.Prime)
    (hLarge : affineEnvelopeCoefficient S ^ 2 < p) :
    S.localRootCount p = S.forms.card :=
  AffineRootCountLocalArithmeticV34.localRootCount_eq_card_of_large_prime
    S hEligible p hp hLarge

#print axioms MasterPackage.AffineSingularSeriesLocalArithmeticV34.affineEnvelopeCoefficient_pos
#print axioms MasterPackage.AffineSingularSeriesLocalArithmeticV34.affine_coefficients_coprime
#print axioms MasterPackage.AffineSingularSeriesLocalArithmeticV34.affine_eq_of_cross_products
#print axioms MasterPackage.AffineSingularSeriesLocalArithmeticV34.affine_root_exists
#print axioms MasterPackage.AffineSingularSeriesLocalArithmeticV34.affine_root_unique
#print axioms MasterPackage.AffineSingularSeriesLocalArithmeticV34.affine_eq_of_common_large_prime_root
#print axioms MasterPackage.AffineSingularSeriesLocalArithmeticV34.localRootCount_eq_card_of_large_prime

end MasterPackage.AffineSingularSeriesLocalArithmeticV34