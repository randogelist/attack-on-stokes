import MasterPackage.AffinePrimitiveLocalArithmeticV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AffineLargePrimeRootArithmeticV34

open ChallengerDefinitions
open AffinePrimitiveLocalArithmeticV34

attribute [local instance] Classical.propDecidable

/-!
# V34 large-prime affine roots — UNCOMPILED

This second isolated rib starts from the primitive/envelope identities and
contains only the `ZMod` root construction, uniqueness of one affine root, and
the common-root rigidity argument.  It imports neither V32 nor V33.  Root
counting is left to the next module.
-/

/-- A nonzero slope modulo a prime gives one affine root. -/
theorem affine_root_exists
    (L : AffineForm) (p : ℕ) (hp : p.Prime)
    (hLa : 0 < L.slope) (hLap : L.slope < p) :
    ∃ r : ℕ, r < p ∧ L.eval r % p = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  have ha : (L.slope : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff L.slope p).mp hz
    exact (not_le_of_gt hLap) (Nat.le_of_dvd hLa hd)
  let z : ZMod p := -(L.intercept : ZMod p) / (L.slope : ZMod p)
  refine ⟨z.val, ZMod.val_lt z, ?_⟩
  have hz : (L.eval z.val : ZMod p) = 0 := by
    simp only [AffineForm.eval, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_zmod_val]
    dsimp [z]
    field_simp [ha] <;> ring
  have hd := (ZMod.natCast_eq_zero_iff (L.eval z.val) p).mp hz
  exact Nat.dvd_iff_mod_eq_zero.mp hd

/-- A positive slope below p has at most one root in the standard residue range. -/
theorem affine_root_unique
    (L : AffineForm) (p : ℕ) (hp : p.Prime)
    (hLa : 0 < L.slope) (hLap : L.slope < p)
    (r s : ℕ) (hr : r < p) (hs : s < p)
    (hr0 : L.eval r % p = 0) (hs0 : L.eval s % p = 0) :
    r = s := by
  have hndvd : ¬ p ∣ L.slope := by
    intro hd
    exact (not_le_of_gt hLap) (Nat.le_of_dvd hLa hd)
  have he : Nat.ModEq p (L.eval r) (L.eval s) :=
    hr0.trans hs0.symm
  change Nat.ModEq p
    (L.slope * r + L.intercept)
    (L.slope * s + L.intercept) at he
  have hMul : Nat.ModEq p (L.slope * r) (L.slope * s) :=
    Nat.ModEq.add_right_cancel' L.intercept he
  have hCoprime : Nat.Coprime p L.slope :=
    hp.coprime_iff_not_dvd.mpr hndvd
  have hrs := Nat.ModEq.cancel_left_of_coprime hCoprime hMul
  change r % p = s % p at hrs
  rwa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] at hrs

/-- A common root at a sufficiently large prime forces identical forms. -/
theorem affine_eq_of_common_large_prime_root
    (S : FiniteAffineSystem) (hEligible : S.Eligible)
    (L K : AffineForm) (hL : L ∈ S.forms) (hK : K ∈ S.forms)
    (p r : ℕ) (hp : p.Prime)
    (hLarge : affineEnvelopeCoefficientV34 S ^ 2 < p)
    (hrL : L.eval r % p = 0) (hrK : K.eval r % p = 0) :
    L = K := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hLz : (L.slope : ZMod p) * (r : ZMod p) +
      (L.intercept : ZMod p) = 0 := by
    have hz := (ZMod.natCast_eq_zero_iff (L.eval r) p).mpr
      (Nat.dvd_iff_mod_eq_zero.mpr hrL)
    simpa [AffineForm.eval, Nat.cast_add, Nat.cast_mul] using hz
  have hKz : (K.slope : ZMod p) * (r : ZMod p) +
      (K.intercept : ZMod p) = 0 := by
    have hz := (ZMod.natCast_eq_zero_iff (K.eval r) p).mpr
      (Nat.dvd_iff_mod_eq_zero.mpr hrK)
    simpa [AffineForm.eval, Nat.cast_add, Nat.cast_mul] using hz
  have hcrossZ :
      ((L.slope * K.intercept : ℕ) : ZMod p) =
        ((K.slope * L.intercept : ℕ) : ZMod p) := by
    push_cast
    calc
      _ = (L.slope : ZMod p) *
          ((K.slope : ZMod p) * (r : ZMod p) + (K.intercept : ZMod p)) -
          (K.slope : ZMod p) *
          ((L.slope : ZMod p) * (r : ZMod p) + (L.intercept : ZMod p)) +
          (K.slope : ZMod p) * (L.intercept : ZMod p) := by ring
      _ = _ := by rw [hKz, hLz]; ring
  have hcross := (ZMod.natCast_eq_natCast_iff'
    (L.slope * K.intercept) (K.slope * L.intercept) p).mp hcrossZ
  rw [Nat.mod_eq_of_lt
        (cross_product_lt_of_large_prime S L K hL hK p hLarge),
      Nat.mod_eq_of_lt
        (cross_product_lt_of_large_prime S K L hK hL p hLarge)] at hcross
  exact affine_eq_of_cross_products L K
    (hEligible.2.1 L hL) (hEligible.2.1 K hK)
    (affine_coefficients_coprime S hEligible.2.2 L hL)
    (affine_coefficients_coprime S hEligible.2.2 K hK) hcross

#print axioms MasterPackage.AffineLargePrimeRootArithmeticV34.affine_root_exists
#print axioms MasterPackage.AffineLargePrimeRootArithmeticV34.affine_root_unique
#print axioms MasterPackage.AffineLargePrimeRootArithmeticV34.affine_eq_of_common_large_prime_root

end MasterPackage.AffineLargePrimeRootArithmeticV34