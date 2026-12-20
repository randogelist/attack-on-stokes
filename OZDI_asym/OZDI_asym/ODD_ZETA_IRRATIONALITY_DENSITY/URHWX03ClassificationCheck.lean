import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Classification
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03PowerCheck

/-!
# WX-03 / WX-I03. Test the literal reading at the selected type

A table is a finite list of selected objects, checked at a common
level. The resulting provider uses the shortest cyclic lists even
when the input tables are larger. The labelling and the existence
of a passing table containing each object are explicit inputs.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms

variable (M : DirichletModel selectedFamilies.finiteHecke)

theorem selected_literal_iff_ready :
    (∃ P : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke,
      ∀ d : LiteralDedekindValue, P.dedekindValue d = d.val) ↔ ∀ L, M.PowerReady L :=
  M.literal_iff_ready

theorem selected_literal_iff_tables :
    (∃ P : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke,
      ∀ d : LiteralDedekindValue, P.dedekindValue d = d.val) ↔ M.Tables :=
  M.literal_iff_ready.trans M.tables_iff.symm

def selected_tables (h : M.Tables) :
    FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke :=
  selected_powers M (M.tables_iff.mp h)

theorem selected_tables_value (h : M.Tables) (d : LiteralDedekindValue) :
    (selected_tables M h).dedekindValue d = d.val := rfl

theorem selected_tables_count (h : M.Tables) (L : selectedFamilies.finiteHecke.Object) :
    (selected_tables M h).count L = orderOf (M.label L).core.character := rfl

theorem selected_tables_minimal (h : M.Tables) (L : selectedFamilies.finiteHecke.Object)
    (P : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke)
    (hp : ∀ d : LiteralDedekindValue, P.dedekindValue d = d.val) :
    (selected_tables M h).count L ∣ P.count L ∧ (selected_tables M h).count L ≤ P.count L :=
  M.shortest_all L (M.tables_iff.mp h) P hp

theorem selected_tables_cover (h : M.Tables) :
    ZeroCover selectedFamilies.finiteHecke.marked (dedekindMarked literalDedekindFamily) :=
  finiteHecke_zero_cover (selected_tables M h)

section Roots

variable {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    {bM fM aM : selectedFamilies.motivic.marked.Object → ℕ → ℝ}
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked)
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (h5 : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m))
    (h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1)
    (h7 : ∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM m j - aM m j) ≤ 1)

include h1 h2 h4 h5 h6 h7 in
theorem selected_root_tables (h : M.Tables) : UNIVERSAL_RH selectedUniversal :=
  selected_b_tier_root h1 h2 (selected_tables M h) h4 h5 h6 h7

variable (rhoG : ∀ g, ReflectLeft (selectedFamilies.grand.nontrivialZero g))
    (GI : WX06.GrandImage) (orders : ∀ m, WX05.OrderCase m)

include h1 h2 rhoG GI orders in
theorem selected_orders_tables (h : M.Tables) : UNIVERSAL_RH selectedUniversal :=
  WX05.selected_shared_of_orders ⟨h1, h2, selected_tables M h⟩ rhoG GI orders

end Roots

#check Descent.primeCount
#check Descent.Split
#check Descent.Matches
#check Descent.Table
#check AtLength
#check DirichletModel.Tables
#check selected_literal_iff_ready
#check selected_literal_iff_tables
#check selected_tables
#check selected_root_tables
#check selected_orders_tables

#print axioms Descent.split_iff
#print axioms Descent.degree_one_outside
#print axioms Descent.prime_trace
#print axioms Descent.prime_count_at_split
#print axioms Descent.relative_index
#print axioms Descent.split_subfield
#print axioms Descent.split_core
#print axioms Descent.le_of_splitting
#print axioms Descent.of_constant_count
#print axioms Descent.of_euler
#print axioms Descent.zeta_congr
#print axioms Descent.embed
#print axioms Descent.field_of_list
#print axioms Descent.capture
#print axioms Descent.exists_iff_subgroup
#print axioms Descent.passes_iff
#print axioms Descent.table_iff
#print axioms Descent.independent
#print axioms Descent.literal_iff_table
#print axioms Descent.fixed_iff
#print axioms Descent.abelian
#print axioms Descent.same_image
#print axioms Descent.unique_field
#print axioms DirichletModel.test_literal
#print axioms DirichletModel.length_iff
#print axioms DirichletModel.literal_forces
#print axioms DirichletModel.literalList_iff
#print axioms DirichletModel.least
#print axioms DirichletModel.literal_iff_ready
#print axioms DirichletModel.beyond_iff_ready
#print axioms DirichletModel.shortest_all
#print axioms DirichletModel.tables_iff
#print axioms selected_literal_iff_ready
#print axioms selected_literal_iff_tables
#print axioms selected_tables
#print axioms selected_tables_value
#print axioms selected_tables_count
#print axioms selected_tables_minimal
#print axioms selected_tables_cover
#print axioms selected_root_tables
#print axioms selected_orders_tables

end Secondgen.Admission.OddURH.WX03

end
