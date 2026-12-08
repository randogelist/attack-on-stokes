import MasterPackage.AffineLargePrimeRootArithmeticV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AffineRootCountLocalArithmeticV34

open ChallengerDefinitions
open AffinePrimePowerNativeBoundV32
open AffineSingularSeriesPositivityV33
open AffinePrimitiveLocalArithmeticV34
open AffineLargePrimeRootArithmeticV34

attribute [local instance] Classical.propDecidable

/-!
# V34 large-prime local root count — UNCOMPILED

This third isolated rib contains only the finite injection proving that every
sufficiently large prime sees exactly one distinct killed residue per affine
form.
-/

/-- Outside a finite head, killed residues are in bijection with the forms. -/
theorem localRootCount_eq_card_of_large_prime
    (S : FiniteAffineSystem) (hEligible : S.Eligible)
    (p : ℕ) (hp : p.Prime)
    (hLarge : affineEnvelopeCoefficient S ^ 2 < p) :
    S.localRootCount p = S.forms.card := by
  classical
  apply le_antisymm (localRootCount_le_card S hEligible.2.2 p hp)
  let roots := (Finset.range p).filter
    (fun r => ∃ L ∈ S.forms, L.eval r % p = 0)
  have witness (L : AffineForm) (hL : L ∈ S.forms) :
      ∃ r : ℕ, r < p ∧ L.eval r % p = 0 :=
    affine_root_exists L p hp (hEligible.2.1 L hL)
      (slope_lt_of_large_prime S L hL p hLarge)
  let pick (L : AffineForm) : ℕ :=
    if hL : L ∈ S.forms then Classical.choose (witness L hL) else 0
  have pick_spec (L : AffineForm) (hL : L ∈ S.forms) :
      pick L < p ∧ L.eval (pick L) % p = 0 := by
    unfold pick
    rw [dif_pos hL]
    exact Classical.choose_spec (witness L hL)
  change S.forms.card ≤ roots.card
  apply Finset.card_le_card_of_injOn pick
  · intro L hL
    have hs := pick_spec L hL
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hs.1, ⟨L, hL, hs.2⟩⟩
  · intro L hL K hK he
    have hLs := (pick_spec L hL).2
    have hKs := (pick_spec K hK).2
    rw [← he] at hKs
    exact affine_eq_of_common_large_prime_root S hEligible L K hL hK
      p (pick L) hp hLarge hLs hKs

#print axioms MasterPackage.AffineRootCountLocalArithmeticV34.localRootCount_eq_card_of_large_prime

end MasterPackage.AffineRootCountLocalArithmeticV34
