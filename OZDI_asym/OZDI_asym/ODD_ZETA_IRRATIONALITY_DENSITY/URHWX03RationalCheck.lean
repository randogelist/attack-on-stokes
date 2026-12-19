import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Cover
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekind
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXI06Grand

/-!
# WX-03 / WX-I03. Cyclotomic and selected-family checks

Keep the historical URHWX03Check target independent of this extension.
The two applications with remainingProduct supply the actual product
argument. The last application is the distinct cover-only composition.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel LanglandsAssembly.PLSIAxiomatic

/-- At a prime power, removal of the full p-part leaves only the
conductor-one character. The identity also covers the level one. -/
theorem prime_power_local (p k : ℕ) (hp : p.Prime) (T : ℂ) :
    (∏ χ : DirichletCharacter ℂ (p ^ k), (1 - χ.primitiveCharacter p * T)⁻¹) =
      (1 - T)⁻¹ := by
  let _ : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Cyclotomic.remove_p_part (p ^ k) p hp, Nat.ordCompl_self_pow (k := k) hp]
  have hunit : IsUnit (p : ZMod 1) := isUnit_of_subsingleton _
  have hord : orderOf (p : ZMod 1) = 1 := by rw [Subsingleton.elim (p : ZMod 1) 1, orderOf_one]
  have hg : orderOf (p : ZMod 1) * 1 = Nat.totient 1 := by simp [hord]
  simpa only [hord, pow_one] using Cyclotomic.unit_product hunit hg T

/-- Retained readout route, with only the residual literal lists as h3 data. -/
theorem selected_root_outside_levels
    {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    {bM fM aM : selectedFamilies.motivic.marked.Object → ℕ → ℝ}
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked)
    (h3 : OutsideLevels selectedFamilies.finiteHecke)
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (h5 : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m))
    (h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1)
    (h7 : ∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM m j - aM m j) ≤ 1) :
    UNIVERSAL_RH selectedUniversal :=
  selected_b_tier_root h1 h2 (remainingProduct h3) h4 h5 h6 h7

section Shared

variable (G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero)
    (liftL : ∀ L : selectedFamilies.hecke.Object, ∃ g : selectedFamilies.grand.Datum,
      Nonempty (WX01.GammaLift (selectedFamilies.hecke.value L) (G.data g)))
    (E : WX02.EulerRealization selectedFamilies.hecke)
    (rhoM : ∀ m, ReflectLeft (selectedFamilies.motivic.marked.nontrivialZero m))
    (GI : WX06.GrandImage)
    (hit : ∀ m s, selectedFamilies.motivic.marked.nontrivialZero m s → 1/2 < s.re →
      ∃ d : LiteralDedekindValue, d.val s = 0)

include G liftL E GI hit in
/-- Transfer a right-hand motivic zero through the same literal mark to
the Grand image. The motivic detection hypothesis is explicit. -/
theorem shared_image (m : selectedFamilies.motivic.marked.Object) :
    RightImage (selectedFamilies.motivic.marked.nontrivialZero m) GI.model GI.indices := by
  intro s hs hp
  obtain ⟨d, hd⟩ := hit m s hs hp
  change InCriticalStrip s ∧ selectedFamilies.motivic.value m s = 0 at hs
  obtain ⟨g, hg⟩ := WX01.selected_dedekind_cover G liftL (WX02.selected_h2 E) d s ⟨hs.1, hd⟩
  exact GI.image g s hg hp

include G liftL E rhoM GI hit

/-- Revision 5, Section 41.4, with faithful h3 after removing complete levels. -/
theorem selected_shared_product (h3 : OutsideLevels selectedFamilies.finiteHecke) :
    UNIVERSAL_RH selectedUniversal :=
  WX06.selected_urh_with_grand_image
    (WX01.selected_providers G liftL (WX02.selected_h2 E) (remainingProduct h3))
    (fun g => (divisorOfPLSI G g).reflectLeft)
    rhoM GI (shared_image G liftL E GI hit) GI.inputs GI.bounds

/-- Section 37.2 separately. No classField argument is produced by hz. -/
theorem selected_shared_cover (hz : OtherZeros selectedFamilies.finiteHecke) :
    UNIVERSAL_RH selectedUniversal := by
  apply (selected_iff_other_zeros (WX01.selected_hecke_cover G liftL) (WX02.selected_h2 E) hz).mpr
  refine ⟨GI.line (fun g => (divisorOfPLSI G g).reflectLeft), fun m => ?_⟩
  apply (rhoM m).iff_no_right.mpr
  intro s hs hp
  obtain ⟨d, hd⟩ := hit m s hs hp
  change InCriticalStrip s ∧ selectedFamilies.motivic.value m s = 0 at hs
  obtain ⟨g, hg⟩ := WX01.selected_dedekind_cover G liftL (WX02.selected_h2 E) d s ⟨hs.1, hd⟩
  exact GI.no_right g s hg hp

end Shared

#check Cyclotomic.continuation
#check Cyclotomic.containing
#check Cyclotomic.supply
#check Cyclotomic.primitiveProduct
#check LevelAt
#check OutsideLevels
#check remainingProduct
#check FixedCover
#check RationalAt
#check OtherZeros

#print axioms Cyclotomic.unit_product
#print axioms Cyclotomic.remove_p_part
#print axioms Cyclotomic.grouped_euler
#print axioms Cyclotomic.splitting
#print axioms Cyclotomic.local_identity
#print axioms Cyclotomic.factorization
#print axioms Cyclotomic.continuation
#print axioms Cyclotomic.supply
#print axioms Cyclotomic.primitiveProduct
#print axioms Cyclotomic.primitiveProduct_value
#print axioms Cyclotomic.primitive_cover
#print axioms Cyclotomic.dirichlet_zeros
#print axioms prime_power_local
#print axioms LevelAt.literalList
#print axioms literal_iff_outside
#print axioms outside_of_cases
#print axioms remainingProduct_value
#print axioms remaining_zero_cover
#print axioms fixed_of_product
#print axioms FixedCover.cover
#print axioms RationalAt.of_character
#print axioms fixed_iff_outside_rational
#print axioms cover_iff_other_zeros
#print axioms canonical_iff_of_cover
#print axioms selected_iff_other_zeros
#print axioms selected_root_outside_levels
#print axioms shared_image
#print axioms selected_shared_product
#print axioms selected_shared_cover

end Secondgen.Admission.OddURH.WX03

end
