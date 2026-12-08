import MasterPackage.AffineLargePrimeRootArithmeticV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AffineRootCountLowerBoundV34

open ChallengerDefinitions
open AffinePrimitiveLocalArithmeticV34
open AffineLargePrimeRootArithmeticV34

attribute [local instance] Classical.propDecidable

/-!
# V34 large-prime root-count lower bound — UNCOMPILED

This micro-rib isolates the injection from affine forms to killed residue
classes.  Each positive-slope form has a selected root, and common-root
rigidity makes the selection injective once the prime exceeds the squared
coefficient envelope.

It imports neither V32 nor V33.  No native work-pass or certification claim is
attached.
-/

/-- At a sufficiently large prime, every form contributes a distinct killed residue. -/
theorem card_le_localRootCount_of_large_prime
    (S : FiniteAffineSystem) (hEligible : S.Eligible)
    (p : ℕ) (hp : p.Prime)
    (hLarge : affineEnvelopeCoefficientV34 S ^ 2 < p) :
    S.forms.card ≤ S.localRootCount p := by
  classical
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
  unfold FiniteAffineSystem.localRootCount
  change S.forms.card ≤ roots.card
  apply Finset.card_le_card_of_injOn pick
  · intro L hL
    have hs := pick_spec L hL
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hs.1, ⟨L, hL, hs.2⟩⟩
  · intro L hL K hK hEq
    have hLs := (pick_spec L hL).2
    have hKs := (pick_spec K hK).2
    rw [← hEq] at hKs
    exact affine_eq_of_common_large_prime_root S hEligible L K hL hK
      p (pick L) hp hLarge hLs hKs

#print axioms MasterPackage.AffineRootCountLowerBoundV34.card_le_localRootCount_of_large_prime

end MasterPackage.AffineRootCountLowerBoundV34
