import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSelectedRealization.Spine.URHSelectedRealization

/-!
# Selected URH from shared completions and pole lists

The covers, reflection, image and ideal-count conclusion all use the same
objects as the final conditional theorem. The selected arithmetic data,
residual bounds, finite-Hecke coverage and motivic orders are inputs.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.SelectedRealization

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open WX06

/-- Return the four supplier conclusions and the full selected claim together. -/
theorem selected_realization
    (A : Completions) (r : Lifts A) (p : ∀ g, Polar (A g))
    (fields : FieldRows r p)
    {S : AutomorphicData} (P : PrimeCayleyContinuationInputs S) (e : Encoding A S)
    (test : ∀ g, ¬ (RegularRight (S.standardL (e.encode g)) ∧
      AfterRemoval (S.standardL (e.encode g))) → WeightedLower (p g).error)
    (hz : WX03.OtherZeros selectedFamilies.finiteHecke)
    (orders : ∀ m, WX05.OrderCase m) :
    ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand) ∧
    ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked ∧
    (∀ g, ReflectLeft (selectedFamilies.grand.nontrivialZero g)) ∧
    Nonempty GrandImage ∧ IdealRows r ∧ UNIVERSAL_RH selectedUniversal := by
  let G := image P e (fun g h => ⟨p g, test g h⟩)
  have hn := WX02.ClassTest.noOne_of_image G
  have hi := (fields_iff_ideal r p hn).mp fields
  exact ⟨hecke r, dedekind_exact r hi, reflection A, ⟨G⟩, hi,
    full_of_line r (rows_of_poles r p fields) (G.line (reflection A)) hz orders⟩

#print axioms selected_realization

end Secondgen.Admission.OddURH.SelectedRealization

end
