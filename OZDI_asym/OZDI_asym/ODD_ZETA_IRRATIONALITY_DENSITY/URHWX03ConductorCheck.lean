import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Principal
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Orders

/-!
# WX-03 / WX-I03. Applications of the conductor and record constructions

The individual presentations are inputs at the actual selected type.
Only the literal construction needs the remaining field witnesses.
The order applications use the shared Grand image of Section 51.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms

variable (M : DirichletModel selectedFamilies.finiteHecke)

def selected_literal (h : M.OtherFields) :
    FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke :=
  remainingProduct (M.outside_iff.mpr h)

theorem selected_literal_value (h : M.OtherFields) (d : LiteralDedekindValue) :
    (selected_literal M h).dedekindValue d = d.val :=
  remainingProduct_value (M.outside_iff.mpr h) d

def selected_record :
    FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke :=
  M.record

theorem selected_record_off_image (d : LiteralDedekindValue)
    (h : ¬ ∃ L, (selected_record M).extension L = d) :
    (selected_record M).dedekindValue d = d.val :=
  funext fun s => Assignment.build.outside M d s (Or.inl h)

theorem selected_record_off_strip (d : LiteralDedekindValue) {s : ℂ} (hs : ¬ InCriticalStrip s) :
    (selected_record M).dedekindValue d s = d.val s :=
  Assignment.build.outside M d s (Or.inr hs)

section Roots

variable {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    {bM fM aM : selectedFamilies.motivic.marked.Object → ℕ → ℝ}
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked)
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (h5 : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m))
    (h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1)
    (h7 : ∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM m j - aM m j) ≤ 1)

include M h1 h2 h4 h5 h6 h7

theorem selected_root_labels : UNIVERSAL_RH selectedUniversal :=
  selected_b_tier_root h1 h2 (selected_record M) h4 h5 h6 h7

theorem selected_root_literal (h : M.OtherFields) : UNIVERSAL_RH selectedUniversal :=
  selected_b_tier_root h1 h2 (selected_literal M h) h4 h5 h6 h7

end Roots

section Image

variable (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked)
    (rhoG : ∀ g, ReflectLeft (selectedFamilies.grand.nontrivialZero g))
    (GI : WX06.GrandImage) (orders : ∀ m, WX05.OrderCase m)

include M h1 h2 rhoG GI orders

theorem selected_orders_labels : UNIVERSAL_RH selectedUniversal :=
  WX05.selected_shared_of_orders ⟨h1, h2, selected_record M⟩ rhoG GI orders

theorem selected_orders_literal (h : M.OtherFields) : UNIVERSAL_RH selectedUniversal :=
  WX05.selected_shared_of_orders ⟨h1, h2, selected_literal M h⟩ rhoG GI orders

end Image

#check Label.Full
#check Lists.Same
#check Cyclotomic.Passes
#check AtLevel
#check DirichletModel
#check DirichletModel.Ready
#check DirichletModel.OtherFields
#check selected_literal
#check selected_record
#check selected_root_labels
#check selected_root_literal
#check selected_orders_labels
#check selected_orders_literal

#print axioms Label.eulerLog
#print axioms Label.core_eq
#print axioms Lists.prime_sum
#print axioms Lists.raised_sum
#print axioms Lists.permutation
#print axioms Lists.full
#print axioms Cyclotomic.product_iff
#print axioms Cyclotomic.degree_eq
#print axioms DirichletModel.test
#print axioms DirichletModel.level_iff
#print axioms DirichletModel.minimal
#print axioms DirichletModel.literal_iff
#print axioms DirichletModel.of_ready
#print axioms Assignment.build
#print axioms Assignment.separate
#print axioms Assignment.covers
#print axioms Assignment.assigned
#print axioms Assignment.outside
#print axioms DirichletModel.record
#print axioms DirichletModel.record_cover
#print axioms DirichletModel.principal_slot
#print axioms record_without_literal
#print axioms selected_literal_value
#print axioms selected_record_off_image
#print axioms selected_record_off_strip
#print axioms selected_root_labels
#print axioms selected_root_literal
#print axioms selected_orders_labels
#print axioms selected_orders_literal

end Secondgen.Admission.OddURH.WX03

end
