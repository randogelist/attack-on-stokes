import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHGrandDirect.Spine.FieldsHecke
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHGrandDirect.Spine.Scope

/-!
Selected Universal RH via the existing LanglandsAssembly arithmetic endpoint.

The first input is the standard open-strip Grand RH over U. The second
is the product consequence of motivic automorphy for an independently
specified unitary family M. Neither input identifies the selected labels.
The original selected family and every identification remain explicit.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandDirect

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.GrandRHArithmeticSkeleton

variable {U : AutomorphicUniverse} {M : StripLFamily}

theorem selected_iff_motivic (a : Realization selectedFamilies U)
    (cx : GRAND_RH_on U) :
    UNIVERSAL_RH selectedUniversal ↔ (R03.remainder selectedFamilies.motivic).RH :=
  canonical_iff_motivic a cx

theorem universal_of_grand {F : RHFamilyData} (a : Realization F U)
    (identify : O04.Identifies (R03.remainder F.motivic) M)
    (cxGrand : GRAND_RH_on U) (cxMot : O04.StandardProducts M U) :
    UNIVERSAL_RH (canonicalFamily F) :=
  (canonical_iff_motivic a cxGrand).mpr
    (O04.line_of_identification identify (O04.line_of_products cxMot cxGrand))

theorem URH_of_grand_direct (a : Realization selectedFamilies U)
    (identify : O04.Identifies (R03.remainder selectedFamilies.motivic) M)
    (cxGrand : GRAND_RH_on U) (cxMot : O04.StandardProducts M U) :
    UNIVERSAL_RH selectedUniversal :=
  universal_of_grand a identify cxGrand cxMot

/-- Arithmetic entry point on the fixed labels. No strip identity is
assumed between the selected functions and their arithmetic candidates. -/
theorem URH_of_rows
    (fields : EulerFields U) (grand : GrandRows selectedFamilies.grand U)
    (hecke : DegreeOneRows (R03.remainder selectedFamilies.hecke) U)
    (finite : ClassRows (R03.remainder selectedFamilies.finiteHecke))
    (motivic : MotivicRows (R03.remainder selectedFamilies.motivic) M)
    (cxGrand : GRAND_RH_on U) (cxMot : O04.StandardProducts M U) :
    UNIVERSAL_RH selectedUniversal :=
  URH_of_grand_direct (realization_of_rows (F := selectedFamilies) fields grand hecke finite)
    (identify_of_rows motivic) cxGrand cxMot

/-- A link from finite-order labels into the general Hecke sector
can include further Euler deletions. The two carriers remain distinct. -/
theorem URH_of_shared_hecke
    (fields : FieldValues U) (grand : GrandRows selectedFamilies.grand U)
    (hecke : DegreeOneRows (R03.remainder selectedFamilies.hecke) U)
    (link : ∀ L : (R03.remainder selectedFamilies.finiteHecke).Object,
      ∃ m : selectedFamilies.hecke.Object,
        WX01.OmitsFactors ((R03.remainder selectedFamilies.finiteHecke).value L)
          (selectedFamilies.hecke.value m))
    (motivic : MotivicRows (R03.remainder selectedFamilies.motivic) M)
    (cxGrand : GRAND_RH_on U) (cxMot : O04.StandardProducts M U) :
    UNIVERSAL_RH selectedUniversal :=
  URH_of_grand_direct
    (realization_of_shared_hecke (F := selectedFamilies) fields grand hecke link)
    (identify_of_rows motivic) cxGrand cxMot

/-- The full class-field product can replace the finite-order row test.
It is a parameter here, with no import of the opt-in project axiom. -/
theorem URH_of_rows_and_product
    (fields : EulerFields U) (grand : GrandRows selectedFamilies.grand U)
    (hecke : DegreeOneRows (R03.remainder selectedFamilies.hecke) U)
    (P : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke)
    (motivic : MotivicRows (R03.remainder selectedFamilies.motivic) M)
    (cxGrand : GRAND_RH_on U) (cxMot : O04.StandardProducts M U) :
    UNIVERSAL_RH selectedUniversal :=
  URH_of_grand_direct
    ⟨fields_of_values (values_of_euler fields), grand_of_rows grand,
      gl1_of_rows hecke, finite_of_full_product P⟩
    (identify_of_rows motivic) cxGrand cxMot

/-- The project prime-Laguerre route can replace the first conjecture.
Its analytic hypotheses, encoding and arithmetic bound remain inputs. -/
theorem URH_of_prime_laguerre (a : Realization selectedFamilies U)
    (identify : O04.Identifies (R03.remainder selectedFamilies.motivic) M)
    (A : AutomorphicData) (coverage : ExactAutomorphicCoverage A U)
    (analytic : ForwardConditions A) (bound : FiniteArithmeticBound A)
    (cxMot : O04.StandardProducts M U) : UNIVERSAL_RH selectedUniversal :=
  URH_of_grand_direct a identify
    (GRAND_RH_ALL_AUTOMORPHIC_CONDITIONAL A U coverage analytic bound) cxMot

/-- The reverse direction needs coverage of all standard objects by the
selected Grand labels. A match from selected labels into U is insufficient. -/
def Exhausts (G : LanglandsFamily) (U : AutomorphicUniverse) : Prop :=
  ∀ (K : U.NumberField) (n : ℕ), 0 < n → ∀ π : U.Cuspidal K n,
    ∃ g : G.Datum, ∀ s : ℂ, InCriticalStrip s →
      U.standardL K n π s = 0 → G.nontrivialZero g s

theorem grand_of_selected (full : Exhausts selectedFamilies.grand U)
    (hu : UNIVERSAL_RH selectedUniversal) : GRAND_RH_on U := by
  have hg := restrictRH (canonicalGrandCover literalDirichletFamily
    (canonicalData selectedFamilies)) hu
  intro K n hn π s h0 h1 hz
  obtain ⟨g, read⟩ := full K n hn π
  exact hg g s (read s ⟨h0, h1⟩ hz)

theorem selected_iff_grand (a : Realization selectedFamilies U)
    (identify : O04.Identifies (R03.remainder selectedFamilies.motivic) M)
    (cxMot : O04.StandardProducts M U) (full : Exhausts selectedFamilies.grand U) :
    UNIVERSAL_RH selectedUniversal ↔ GRAND_RH_on U :=
  ⟨grand_of_selected full, fun cx => URH_of_grand_direct a identify cx cxMot⟩

#print axioms literal_of_trivial
#print axioms dirichlet_of_literal
#print axioms primitive_of_literal
#print axioms twist_of_literal
#print axioms cover_of_match
#print axioms grand_of_cover
#print axioms restore
#print axioms finite_line
#print axioms canonical_iff_motivic
#print axioms selected_iff_motivic
#print axioms universal_of_grand
#print axioms URH_of_grand_direct
#print axioms URH_of_rows
#print axioms URH_of_rows_and_product
#print axioms URH_of_shared_hecke
#print axioms URH_of_prime_laguerre
#print axioms grand_of_selected
#print axioms selected_iff_grand

end Secondgen.Admission.OddURH.GrandDirect

end
