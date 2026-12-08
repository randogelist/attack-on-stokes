import MasterPackage.FinitePrimitiveRootUniquenessV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FiniteLocalObstruction

open ChallengerDefinitions

attribute [local instance] Classical.propDecidable

/-!
# V34 primitive root-count rib — UNCOMPILED

This second Stage 1D micro-rib proves the finite injection from killed residue
classes to primitive affine forms and the resulting automatic avoiding residue
when the prime exceeds the number of forms. It imports neither V32 nor V33 and
carries no native work-pass or certification claim.
-/

/-- Root-count control needs only primitivity of the coefficient pairs. -/
theorem localRootCount_le_card_of_primitive
    (S : FiniteAffineSystem) (h : PrimitiveForms S)
    (p : ℕ) (hp : p.Prime) :
    S.localRootCount p ≤ S.forms.card := by
  classical
  let roots := (Finset.range p).filter
    (fun r => ∃ L ∈ S.forms, L.eval r % p = 0)
  have witness (r : ℕ) (hr : r ∈ roots) :
      ∃ L ∈ S.forms, L.eval r % p = 0 :=
    (Finset.mem_filter.mp hr).2
  let pick (r : ℕ) : AffineForm :=
    if hr : r ∈ roots then Classical.choose (witness r hr) else ⟨0, 0⟩
  have pick_spec (r : ℕ) (hr : r ∈ roots) :
      pick r ∈ S.forms ∧ (pick r).eval r % p = 0 := by
    unfold pick
    rw [dif_pos hr]
    exact Classical.choose_spec (witness r hr)
  unfold FiniteAffineSystem.localRootCount
  change roots.card ≤ S.forms.card
  apply Finset.card_le_card_of_injOn pick
  · intro r hr
    exact (pick_spec r hr).1
  · intro r hr s hs he
    have hr' := pick_spec r hr
    have hs' := pick_spec s hs
    rw [← he] at hs'
    have hrp : r < p :=
      Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hsp : s < p :=
      Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    exact root_unique_of_primitive (pick r) (h _ hr'.1)
      p r s hp hrp hsp hr'.2 hs'.2

/-- Primitive forms cannot cover every residue once the prime exceeds their number. -/
theorem avoiding_residue_of_card_lt_prime
    (S : FiniteAffineSystem) (h : PrimitiveForms S)
    (p : ℕ) (hp : p.Prime) (hlarge : S.forms.card < p) :
    ∃ r : ℕ, r < p ∧ ∀ L ∈ S.forms, L.eval r % p ≠ 0 := by
  classical
  by_contra hn
  have hkilled :
      ∀ r : ℕ, r < p → ∃ L ∈ S.forms, L.eval r % p = 0 := by
    intro r hr
    by_contra hnone
    apply hn
    refine ⟨r, hr, ?_⟩
    intro L hL hzero
    exact hnone ⟨L, hL, hzero⟩
  have hsub : Finset.range p ⊆
      (Finset.range p).filter
        (fun r => ∃ L ∈ S.forms, L.eval r % p = 0) := by
    intro r hr
    exact Finset.mem_filter.mpr
      ⟨hr, hkilled r (Finset.mem_range.mp hr)⟩
  have hcard : p ≤ S.localRootCount p := by
    unfold FiniteAffineSystem.localRootCount
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  have hb := localRootCount_le_card_of_primitive S h p hp
  omega

#print axioms MasterPackage.FiniteLocalObstruction.localRootCount_le_card_of_primitive
#print axioms MasterPackage.FiniteLocalObstruction.avoiding_residue_of_card_lt_prime

end MasterPackage.FiniteLocalObstruction
