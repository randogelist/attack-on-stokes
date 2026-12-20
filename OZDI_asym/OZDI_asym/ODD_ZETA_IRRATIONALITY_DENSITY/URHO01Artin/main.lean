import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO01Artin.Spine.Artin
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO01Artin.Spine.Hecke
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO01Artin.Spine.Relative
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO01Artin.Spine.Multiplicity
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO01Artin.Spine.Samples
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO01Artin.Spine.Cofinal

/-!
O01. Apply the Artin holomorphy conjecture only to nontrivial factors.
The classical quotient and completed-relative alternatives remain available.
The arithmetic realizations are separate from the conjectural arguments.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O01

open Filter NumberField LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open Infrastructure SplitPNT
open scoped Topology

variable {T : Tower} {A : NativeArtinMeromorphicFamily}
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

theorem Multiplicities.product (p : Multiplicities A K L) : ArtinProduct A K L :=
  ⟨p.r, p.label, p.loss, p.right⟩

theorem Multiplicities.factor (p : Multiplicities A K L) (cx : CX_ARTIN_HOLOMORPHY A) :
    PuncturedFactor K L :=
  p.product.factor cx

/-- Only an accumulating set of identities at a regular right-hand point
is needed. No continuation of the two field zetas is assumed. -/
theorem factor_of_artin_samples (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] (cx : CX_ARTIN_HOLOMORPHY A) {r : ℕ}
    (u : Fin r → A.Object) (e : Fin r → ℕ) {a : ℂ} (ha : 1 < a.re)
    (hit : ∃ᶠ s in 𝓝[≠] a, dedekindZeta L s =
      dedekindZeta K s * ∏ i : Fin r, A.value (u i) s ^ e i) :
    PuncturedFactor K L := by
  obtain ⟨q, hq, he⟩ := entire_product cx u e
  apply punctured_of_samples K L q hq.differentiableOn ha
  have hr : ∀ᶠ s in 𝓝[≠] a, 1 < s.re :=
    ((Complex.continuous_re.tendsto a).eventually (lt_mem_nhds ha)).filter_mono
      nhdsWithin_le_nhds
  refine (hit.and_eventually hr).mono ?_
  intro s hs
  rw [he s hs.2]
  exact hs.1

/-- The upper field provides the regular representation, the lower one
a permutation representation. Only convergence-region identities occur. -/
def TowerDecompositions (T : Tower) (A : NativeArtinMeromorphicFamily) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (j : ℕ),
    (K →ₐ[ℚ] (T.stage j).K) → Nonempty (Multiplicities A K (T.stage j).K)

theorem TowerDecompositions.tail (d : TowerDecompositions T A) : TailProducts T A := by
  intro K fld nf _ _
  refine ⟨0, ?_⟩
  intro j _ i
  obtain ⟨p⟩ := d K j i
  exact p.product

theorem O01_of_artin (H : ∀ j, HeckeData (T.stage j).K)
    (dec : TowerDecompositions T A) (cx : CX_ARTIN_HOLOMORPHY A) : TowerBackground T :=
  tower_of_artin ⟨0, fun j _ => ⟨(H j).toField⟩⟩ dec.tail cx

theorem O01_of_relative (T : Tower) (H : ∀ j, HeckeData (T.stage j).K)
    (relative : ∀ (K : Type) [Field K] [NumberField K] (j : ℕ),
      (K →ₐ[ℚ] (T.stage j).K) → RelativeModel K (T.stage j).K) :
    TowerBackground T :=
  tower_of_relative_model T (fun j => (H j).toField) relative

/-- Aramata–Brauer on the Galois upper levels suffices. -/
theorem O01_of_aramata (T : Tower) (H : ∀ j, HeckeData (T.stage j).K)
    (aramata : ∀ (K : Type) [Field K] [NumberField K] (j : ℕ),
      (K →ₐ[ℚ] (T.stage j).K) → ∃ q : ℂ → ℂ, Differentiable ℂ q ∧
        ∀ s : ℂ, 1 < s.re → dedekindZeta (T.stage j).K s = dedekindZeta K s * q s) :
    TowerBackground T := by
  apply O03.tower_of_relative T (fun j => (H j).toField)
  intro K fld nf j i
  obtain ⟨q, hq, he⟩ := aramata K j i
  exact ⟨q, hq.differentiableOn, he⟩

theorem URH_of_artin (H : ∀ j, HeckeData (T.stage j).K)
    (dec : TowerDecompositions T A) (cx : CX_ARTIN_HOLOMORPHY A)
    (prime : CX_PNT_SPLIT_FOURTH T) (g : GrandData selectedFamilies.grand)
    (h : Sector selectedFamilies.hecke selectedFamilies.grand)
    (f : Sector selectedFamilies.finiteHecke selectedFamilies.grand)
    (m : Sector selectedFamilies.motivic selectedFamilies.grand) :
    UNIVERSAL_RH selectedUniversal :=
  URH_of_tower_potential (O01_of_artin H dec cx) prime g h f m

variable {U : GrandRHArithmeticSkeleton.AutomorphicUniverse} {M : StripLFamily}

/-- All six arguments of the frozen receiver are now constructed.
The arithmetic realizations of A, U, M and the tower remain inputs. -/
theorem URH_of_artin_and_count (T : Tower) (H : ∀ j, HeckeData (T.stage j).K)
    (dec : TowerDecompositions T A) (artin : CX_ARTIN_HOLOMORPHY A)
    (count : O02.CX_CHEBOTAREV_IDENTITY)
    (grand : O03.ResidualProducts selectedFamilies.grand U)
    (hecke : O04.GL1Model selectedFamilies.hecke U)
    (finite : O04.GL1Model selectedFamilies.finiteHecke U)
    (motivic : O04.Identifies selectedFamilies.motivic M)
    (products : O04.StandardProducts M U)
    (cx : GrandRHArithmeticSkeleton.GRAND_RH_on U) :
    UNIVERSAL_RH selectedUniversal :=
  O03.URH_of_count_and_standard (O01_of_artin H dec artin)
    count grand hecke finite motivic products cx

/-- The arithmetic count can itself be sourced from Grand RH at the
trivial character, given effective Chebotarev on the same cofinal levels. -/
theorem URH_of_artin_and_grand (T : Tower) (H : ∀ j, HeckeData (T.stage j).K)
    (dec : TowerDecompositions T A) (artin : CX_ARTIN_HOLOMORPHY A)
    (stages : O03.TrivialStages T U)
    (grand : O03.ResidualProducts selectedFamilies.grand U)
    (hecke : O04.GL1Model selectedFamilies.hecke U)
    (finite : O04.GL1Model selectedFamilies.finiteHecke U)
    (motivic : O04.Identifies selectedFamilies.motivic M)
    (products : O04.StandardProducts M U)
    (cx : GrandRHArithmeticSkeleton.GRAND_RH_on U) :
    UNIVERSAL_RH selectedUniversal :=
  O03.URH_of_common_standard (O01_of_artin H dec artin)
    stages grand hecke finite motivic products cx

/-- The relative completion route avoids an Artin conjecture. The
class-field product supplies the finite Hecke sector independently. -/
theorem URH_of_relative_and_class_field (T : Tower) (H : ∀ j, HeckeData (T.stage j).K)
    (relative : ∀ (K : Type) [Field K] [NumberField K] (j : ℕ),
      (K →ₐ[ℚ] (T.stage j).K) → RelativeModel K (T.stage j).K)
    (stages : O03.TrivialStages T U)
    (grand : O03.ResidualProducts selectedFamilies.grand U)
    (hecke : O04.GL1Model selectedFamilies.hecke U)
    (finite : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke)
    (motivic : O04.Identifies selectedFamilies.motivic M)
    (products : O04.StandardProducts M U)
    (cx : GrandRHArithmeticSkeleton.GRAND_RH_on U) :
    UNIVERSAL_RH selectedUniversal :=
  URH_of_tower_potential (O01_of_relative T H relative)
    (O03.O02_of_trivial_stages stages cx) (O03.O03_of_standard_products grand cx)
    (O04.O04_of_gl1 hecke (O04.gl1_of_grand cx)) (O04.O05_of_class_field finite)
    (O04.O06_of_automorphy motivic products cx)

/-- A form with all classical hypotheses expanded, including the exact
fieldwise implication still needed for the zero-location route. -/
theorem URH_of_hecke_aramata_grand (T : Tower) (H : ∀ j, HeckeData (T.stage j).K)
    (aramata : ∀ (K : Type) [Field K] [NumberField K] (j : ℕ),
      (K →ₐ[ℚ] (T.stage j).K) → ∃ q : ℂ → ℂ, Differentiable ℂ q ∧
        ∀ s : ℂ, 1 < s.re → dedekindZeta (T.stage j).K s = dedekindZeta K s * q s)
    (trivial : UnboundedLevels (fun j => ∃ k : U.NumberField, ∃ π : U.Cuspidal k 1,
      WX01.OmitsFactors (H j).toField.continuation.value (U.standardL k 1 π)))
    (effective : O02.EffectiveChebotarev)
    (grand : O03.ResidualProducts selectedFamilies.grand U)
    (hecke : O04.GL1Model selectedFamilies.hecke U)
    (finite : O04.GL1Model selectedFamilies.finiteHecke U)
    (motivic : O04.Identifies selectedFamilies.motivic M)
    (products : O04.StandardProducts M U)
    (cx : GrandRHArithmeticSkeleton.GRAND_RH_on U) :
    UNIVERSAL_RH selectedUniversal :=
  O03.URH_of_common_standard (O01_of_aramata T H aramata)
    (O03.stages_of_effective (T := T) (U := U) (fun j => (H j).toField) trivial effective)
    grand hecke finite motivic products cx

/-- A parallel route to the same receiver for the literal field branch.
All six frozen links remain as above. No split-prime bound is concluded. -/
theorem URH_of_cofinal_matches (factors : TailFactors T) (models : CofinalMatches T U)
    (grand : O03.ResidualProducts selectedFamilies.grand U)
    (hecke : O04.GL1Model selectedFamilies.hecke U)
    (finite : O04.GL1Model selectedFamilies.finiteHecke U)
    (motivic : O04.Identifies selectedFamilies.motivic M)
    (products : O04.StandardProducts M U)
    (cx : GrandRHArithmeticSkeleton.GRAND_RH_on U) :
    UNIVERSAL_RH selectedUniversal :=
  universal_of_literal selectedFamilies
    (literal_of_cofinal_matches factors models (O04.gl1_of_grand cx))
    (O03.O03_of_standard_products grand cx)
    (O04.O04_of_gl1 hecke (O04.gl1_of_grand cx))
    (O04.O05_of_gl1 finite (O04.gl1_of_grand cx))
    (O04.O06_of_automorphy motivic products cx)

/-- The Artin route only uses the relative factors on a tail and
a compatible upper continuation on cofinal levels. -/
theorem URH_of_artin_direct (p : TailProducts T A) (artin : CX_ARTIN_HOLOMORPHY A)
    (models : CofinalMatches T U)
    (grand : O03.ResidualProducts selectedFamilies.grand U)
    (hecke : O04.GL1Model selectedFamilies.hecke U)
    (finite : O04.GL1Model selectedFamilies.finiteHecke U)
    (motivic : O04.Identifies selectedFamilies.motivic M)
    (products : O04.StandardProducts M U)
    (cx : GrandRHArithmeticSkeleton.GRAND_RH_on U) :
    UNIVERSAL_RH selectedUniversal :=
  URH_of_cofinal_matches (factors_of_artin p artin) models
    grand hecke finite motivic products cx

/-- Exactly the classical joint hypotheses above with the effective
Chebotarev implication deleted. This uses direct descent through O01. -/
theorem URH_of_hecke_aramata_direct (T : Tower) (H : ∀ j, HeckeData (T.stage j).K)
    (aramata : ∀ (K : Type) [Field K] [NumberField K] (j : ℕ),
      (K →ₐ[ℚ] (T.stage j).K) → ∃ q : ℂ → ℂ, Differentiable ℂ q ∧
        ∀ s : ℂ, 1 < s.re → dedekindZeta (T.stage j).K s = dedekindZeta K s * q s)
    (trivial : UnboundedLevels (fun j => ∃ k : U.NumberField, ∃ π : U.Cuspidal k 1,
      WX01.OmitsFactors (H j).toField.continuation.value (U.standardL k 1 π)))
    (grand : O03.ResidualProducts selectedFamilies.grand U)
    (hecke : O04.GL1Model selectedFamilies.hecke U)
    (finite : O04.GL1Model selectedFamilies.finiteHecke U)
    (motivic : O04.Identifies selectedFamilies.motivic M)
    (products : O04.StandardProducts M U)
    (cx : GrandRHArithmeticSkeleton.GRAND_RH_on U) :
    UNIVERSAL_RH selectedUniversal :=
  URH_of_cofinal_matches (factors_of_background (O01_of_aramata T H aramata))
    (matches_of_completions (T := T) (U := U) (fun j => (H j).toField) trivial)
    grand hecke finite motivic products cx

#print axioms entire_product
#print axioms ArtinProduct.entire
#print axioms ArtinProduct.factor
#print axioms tower_of_artin
#print axioms HeckeData.absorbZero_shifts
#print axioms HeckeData.gamma_absorbZero
#print axioms HeckeData.normalized_entire
#print axioms HeckeData.normalized_right
#print axioms HeckeData.normalized_equation
#print axioms HeckeData.toField
#print axioms RelativeModel.entire
#print axioms RelativeModel.factor
#print axioms tower_of_relative_model
#print axioms fixed_le_degree
#print axioms product_difference
#print axioms Multiplicities.loss_spec
#print axioms Multiplicities.right
#print axioms analytic_right_of_euler_log
#print axioms relative_right_of_samples
#print axioms punctured_of_samples
#print axioms factors_of_background
#print axioms factors_of_artin
#print axioms matches_of_completions
#print axioms line_of_cofinal_matches
#print axioms literal_of_cofinal_matches
#print axioms Multiplicities.product
#print axioms Multiplicities.factor
#print axioms factor_of_artin_samples
#print axioms TowerDecompositions.tail
#print axioms O01_of_artin
#print axioms O01_of_relative
#print axioms O01_of_aramata
#print axioms URH_of_artin
#print axioms URH_of_artin_and_count
#print axioms URH_of_artin_and_grand
#print axioms URH_of_relative_and_class_field
#print axioms URH_of_hecke_aramata_grand
#print axioms URH_of_cofinal_matches
#print axioms URH_of_artin_direct
#print axioms URH_of_hecke_aramata_direct

end Secondgen.Admission.OddURH.O01

end
