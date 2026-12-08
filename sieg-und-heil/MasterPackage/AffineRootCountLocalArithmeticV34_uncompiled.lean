import MasterPackage.AffineLargePrimeRootArithmeticV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AffineRootCountLocalArithmeticV34

open ChallengerDefinitions
open AffinePrimitiveLocalArithmeticV34
open AffineLargePrimeRootArithmeticV34

attribute [local instance] Classical.propDecidable

/-!
# V34 large-prime local root count — UNCOMPILED

This third isolated rib proves both cardinal inequalities directly.  It imports
neither V32 nor V33:

* roots inject into forms by selecting a witnessing form and using uniqueness
  of one affine root;
* forms inject into roots by selecting a root and using common-root rigidity.

Thus every sufficiently large prime sees exactly one distinct killed residue
per affine form.
-/

/-- Outside a finite head, killed residues are in bijection with the forms. -/
theorem localRootCount_eq_card_of_large_prime
    (S : FiniteAffineSystem) (hEligible : S.Eligible)
    (p : ℕ) (hp : p.Prime)
    (hLarge : affineEnvelopeCoefficientV34 S ^ 2 < p) :
    S.localRootCount p = S.forms.card := by
  classical
  unfold FiniteAffineSystem.localRootCount
  let roots := (Finset.range p).filter
    (fun r => ∃ L ∈ S.forms, L.eval r % p = 0)
  change roots.card = S.forms.card
  apply le_antisymm
  · have rootWitness (r : ℕ) (hr : r ∈ roots) :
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
  · have witness (L : AffineForm) (hL : L ∈ S.forms) :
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

#print axioms MasterPackage.AffineRootCountLocalArithmeticV34.localRootCount_eq_card_of_large_prime

end MasterPackage.AffineRootCountLocalArithmeticV34