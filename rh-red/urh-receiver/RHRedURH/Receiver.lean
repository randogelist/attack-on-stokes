import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandPrincipal
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Mean
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHR03Hecke.Spine.Receiver

/-!
Ordinary RH supplies the xi factor. For a mixed product the other factors
retain their own completions and tests, or standard automorphic models.
The two selected applications use the same complementary Hecke families
as R03. Only the six-root application asks for a splitting estimate.
-/

set_option autoImplicit false
noncomputable section

namespace RHRedURH

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms OverflowResidueRH
open Secondgen.Admission.OddURH
open Secondgen.Admission.OddURH.GrandReadout
open Secondgen.Admission.OddURH.Infrastructure
open Secondgen.Admission.OddURH.SplitPNT

theorem xiLine (rh : _root_.RiemannHypothesis) :
    ∀ s, IsMathlibNontrivialZetaZero s → s.re = (1 : ℝ) / 2 :=
  fun s hs => rh s hs.1 hs.2.1 hs.2.2

/-- The unselected tests at the literal xi object. -/
def Principal : Prop :=
  Input Xi.object ∧
  OrderedMatch principalMomentPNT.primeStatistic Xi.object.data.stat ∧
  WX06.Budget oddAnchor Xi.object.slope (arithmetic Xi.object.data.stat)

theorem principal (rh : _root_.RiemannHypothesis) : Principal :=
  ⟨(O03.input_iff_line Xi.object).mpr (xiLine rh),
    Xi.moment_match_iff.mpr rh, (WX06.budget_iff_line Xi.readout).mpr (xiLine rh)⟩

theorem principal_iff : Principal ↔ _root_.RiemannHypothesis :=
  ⟨fun h => Xi.moment_match_iff.mp h.2.1, principal⟩

def Supplied (Z : ℂ → Prop) : Prop :=
  ∃ a : GrandReadout.Completed Z, Input a

/-- Each row has a single fixed finite list. Every principal factor must
identify its marks in both directions. The choice cannot depend on s. -/
def Mixed (G : LanglandsFamily) (other : (ℂ → Prop) → Prop) : Prop :=
  ∀ g, ¬ Nonempty (CharacterPresentation (G.nontrivialZero g)) →
    ∃ (n : ℕ) (Q : Fin n → ℂ → Prop),
      (∀ s, G.nontrivialZero g s ↔ ∃ i, Q i s) ∧
      ∀ i, (∀ s, Q i s ↔ IsMathlibNontrivialZetaZero s) ∨ other (Q i)

/-- The original one-row inputs embed without presuming a principal factor. -/
theorem singleton {G : LanglandsFamily} {other : (ℂ → Prop) → Prop}
    (rows : ∀ g, ¬ Nonempty (CharacterPresentation (G.nontrivialZero g)) →
      other (G.nontrivialZero g)) : Mixed G other := by
  intro g h
  refine ⟨1, fun _ => G.nontrivialZero g, ?_, fun _ => Or.inr (rows g h)⟩
  intro s
  exact ⟨fun hs => ⟨0, hs⟩, fun hs => hs.elim (fun _ hx => hx)⟩

theorem grand {G : LanglandsFamily} {other : (ℂ → Prop) → Prop}
    (rh : _root_.RiemannHypothesis) (rows : Mixed G other)
    (supply : ∀ Z, other Z → Supplied Z) : GrandData G := by
  intro g h
  obtain ⟨n, Q, marks, terms⟩ := rows g h
  have entries : ∀ i, ∃ a : GrandReadout.Completed (Q i), Input a := by
    intro i
    rcases terms i with hxi | rest
    · have eq : Q i = IsMathlibNontrivialZetaZero := funext fun s => propext (hxi s)
      rw [eq]
      exact ⟨Xi.object, (O03.input_iff_line Xi.object).mpr (xiLine rh)⟩
    · exact supply _ rest
  choose A hA using entries
  let a := GrandReadout.Completed.prod (Z := Q) A marks
  refine ⟨a, (O03.input_iff_line a).mpr ?_⟩
  intro s hs
  obtain ⟨i, hi⟩ := (marks s).mp hs
  exact (hA i).line s hi

theorem mixed_iff (rh : _root_.RiemannHypothesis) (G : LanglandsFamily) :
    Mixed G Supplied ↔ GrandData G :=
  ⟨fun rows => grand rh rows (fun _ h => h),
    fun data => singleton (G := G) (other := Supplied) data⟩

/-- The split-prime and tower arguments share T. GL(1) is required on
one universe for the two complementary Hecke models. -/
def Six : Prop :=
  ∀ (T : Tower) (U : GrandRHArithmeticSkeleton.AutomorphicUniverse),
    TowerBackground T → CX_PNT_SPLIT_FOURTH T →
    Mixed selectedFamilies.grand Supplied →
    O04.GL1Model (R03.remainder selectedFamilies.hecke) U →
    O04.GL1Model (R03.remainder selectedFamilies.finiteHecke) U →
    Sector selectedFamilies.motivic selectedFamilies.grand →
    O04.GL1_GRH U → UNIVERSAL_RH selectedUniversal

theorem six (rh : _root_.RiemannHypothesis) : Six := by
  intro T U data prime rows h f m cx
  exact R03.canonical_of_six selectedFamilies data prime ((mixed_iff rh _).mp rows) h f m cx

/-- The cofinal route uses the same universe in all models and products.
Here only the remaining factors of a mixed row need standard models. -/
def Cofinal : Prop :=
  ∀ (T : Tower) (U : GrandRHArithmeticSkeleton.AutomorphicUniverse) (M : StripLFamily),
    O01.TailFactors T → O01.CofinalMatches T U →
    Mixed selectedFamilies.grand (O03.ProductAt U) →
    O04.GL1Model (R03.remainder selectedFamilies.hecke) U →
    O04.GL1Model (R03.remainder selectedFamilies.finiteHecke) U →
    O04.Identifies selectedFamilies.motivic M → O04.StandardProducts M U →
    GrandRHArithmeticSkeleton.GRAND_RH_on U → UNIVERSAL_RH selectedUniversal

theorem cofinal (rh : _root_.RiemannHypothesis) : Cofinal := by
  intro T U M factors models rows h f motivic products cx
  have gl := O04.gl1_of_grand cx
  exact universal_of_literal selectedFamilies
    (O01.literal_of_cofinal_matches factors models gl)
    (grand rh rows (fun _ p => O03.ProductAt.input p cx))
    (R03.sector_of_remainder selectedFamilies.grand h gl)
    (R03.sector_of_remainder selectedFamilies.grand f gl)
    (O04.O06_of_automorphy motivic products cx)

end RHRedURH

end
