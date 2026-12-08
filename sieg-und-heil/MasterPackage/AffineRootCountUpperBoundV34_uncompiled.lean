import MasterPackage.AffineLargePrimeRootArithmeticV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AffineRootCountUpperBoundV34

open ChallengerDefinitions
open AffinePrimitiveLocalArithmeticV34
open AffineLargePrimeRootArithmeticV34

attribute [local instance] Classical.propDecidable

/-!
# V34 large-prime root-count upper bound — UNCOMPILED

This micro-rib isolates the injection from killed residue classes to affine
forms.  A selected witnessing form for each killed residue is injective because
one affine form has at most one standard residue root modulo the large prime.

It imports neither V32 nor V33.  No native work-pass or certification claim is
attached.
-/

/-- At a sufficiently large prime, the killed-residue count is at most the number of forms. -/
theorem localRootCount_le_card_of_large_prime
    (S : FiniteAffineSystem) (hEligible : S.Eligible)
    (p : ℕ) (hp : p.Prime)
    (hLarge : affineEnvelopeCoefficientV34 S ^ 2 < p) :
    S.localRootCount p ≤ S.forms.card := by
  classical
  let roots := (Finset.range p).filter
    (fun r => ∃ L ∈ S.forms, L.eval r % p = 0)
  have rootWitness (r : ℕ) (hr : r ∈ roots) :
      ∃ L ∈ S.forms, L.eval r % p = 0 :=
    (Finset.mem_filter.mp hr).2
  let rootForm (r : ℕ) : AffineForm :=
    if hr : r ∈ roots then
      Classical.choose (rootWitness r hr)
    else
      ⟨0, 0⟩
  have rootForm_spec (r : ℕ) (hr : r ∈ roots) :
      rootForm r ∈ S.forms ∧ (rootForm r).eval r % p = 0 := by
    unfold rootForm
    rw [dif_pos hr]
    exact Classical.choose_spec (rootWitness r hr)
  unfold FiniteAffineSystem.localRootCount
  change roots.card ≤ S.forms.card
  apply Finset.card_le_card_of_injOn rootForm
  · intro r hr
    exact (rootForm_spec r hr).1
  · intro r hr s hs hEq
    have hR := rootForm_spec r hr
    have hS := rootForm_spec s hs
    rw [← hEq] at hS
    have hrp : r < p :=
      Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hsp : s < p :=
      Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    exact affine_root_unique (rootForm r) p hp
      (hEligible.2.1 (rootForm r) hR.1)
      (slope_lt_of_large_prime S (rootForm r) hR.1 p hLarge)
      r s hrp hsp hR.2 hS.2

#print axioms MasterPackage.AffineRootCountUpperBoundV34.localRootCount_le_card_of_large_prime

end MasterPackage.AffineRootCountUpperBoundV34
