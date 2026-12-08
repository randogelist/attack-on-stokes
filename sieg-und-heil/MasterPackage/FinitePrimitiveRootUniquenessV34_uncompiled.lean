import MasterPackage.AffinePrimitiveLocalArithmeticV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FiniteLocalObstruction

open ChallengerDefinitions
open AffinePrimitiveLocalArithmeticV34

attribute [local instance] Classical.propDecidable

/-!
# V34 primitive-root uniqueness rib — UNCOMPILED

This first Stage 1D micro-rib contains only the primitive coefficient predicate,
its transport from the already passed Stage 1A theorem, and uniqueness of a
root of one primitive affine form modulo a prime. It imports neither V32 nor
V33 and carries no native work-pass or certification claim.
-/

/-- Every coefficient pair in the finite affine system is primitive. -/
def PrimitiveForms (S : FiniteAffineSystem) : Prop :=
  ∀ L ∈ S.forms, Nat.Coprime L.slope L.intercept

/-- The passed Stage 1A coefficient theorem supplies the primitive-form field. -/
theorem primitiveForms_of_admissible
    (S : FiniteAffineSystem) (h : S.Admissible) :
    PrimitiveForms S := by
  intro L hL
  exact affine_coefficients_coprime S h L hL

/-- No primitive affine form can have two distinct standard roots modulo a prime. -/
theorem root_unique_of_primitive
    (L : AffineForm) (hL : Nat.Coprime L.slope L.intercept)
    (p r s : ℕ) (hp : p.Prime) (hr : r < p) (hs : s < p)
    (hr0 : L.eval r % p = 0) (hs0 : L.eval s % p = 0) :
    r = s := by
  have hndvd : ¬ p ∣ L.slope := by
    intro hdvd
    have hSlope : Nat.ModEq p L.slope 0 :=
      Nat.modEq_zero_iff_dvd.mpr hdvd
    have hConst : Nat.ModEq p (L.eval r) L.intercept := by
      simpa [AffineForm.eval] using
        (hSlope.mul_right r).add_right L.intercept
    change L.eval r % p = L.intercept % p at hConst
    have hb : p ∣ L.intercept :=
      Nat.dvd_iff_mod_eq_zero.mpr (hConst.symm.trans hr0)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, hp, hdvd, hb⟩) hL
  have he : Nat.ModEq p (L.eval r) (L.eval s) :=
    hr0.trans hs0.symm
  change Nat.ModEq p
    (L.slope * r + L.intercept)
    (L.slope * s + L.intercept) at he
  have hMul : Nat.ModEq p (L.slope * r) (L.slope * s) :=
    Nat.ModEq.add_right_cancel' L.intercept he
  have hCoprime : Nat.Coprime p L.slope :=
    hp.coprime_iff_not_dvd.mpr hndvd
  have hmod := Nat.ModEq.cancel_left_of_coprime hCoprime hMul
  change r % p = s % p at hmod
  rwa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] at hmod

#print axioms MasterPackage.FiniteLocalObstruction.primitiveForms_of_admissible
#print axioms MasterPackage.FiniteLocalObstruction.root_unique_of_primitive

end MasterPackage.FiniteLocalObstruction
