import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Quadratic
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Pole
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Orders

/-!
# WX-03 / WX-I03. Literal providers after the power test

Neither constructor changes the selected family or the Dedekind reading.
The first allows a mixed family. The second uses individual Dirichlet
labels and representation of the primitive powers for every object.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms

def powerProduct (h : OutsidePowers selectedFamilies.finiteHecke) :
    FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke :=
  remainingProduct ((powers_iff _).mpr h)

theorem powerProduct_value (h : OutsidePowers selectedFamilies.finiteHecke)
    (d : LiteralDedekindValue) : (powerProduct h).dedekindValue d = d.val :=
  remainingProduct_value ((powers_iff _).mpr h) d

theorem powerProduct_cover (h : OutsidePowers selectedFamilies.finiteHecke) :
    ZeroCover selectedFamilies.finiteHecke.marked (dedekindMarked literalDedekindFamily) :=
  finiteHecke_zero_cover (powerProduct h)

variable (M : DirichletModel selectedFamilies.finiteHecke)

def selected_powers (h : ∀ L, M.PowerReady L) :
    FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke :=
  M.shortestProduct h

theorem selected_powers_value (h : ∀ L, M.PowerReady L) (d : LiteralDedekindValue) :
    (selected_powers M h).dedekindValue d = d.val := rfl

theorem selected_powers_count (h : ∀ L, M.PowerReady L)
    (L : selectedFamilies.finiteHecke.Object) :
    (selected_powers M h).count L = orderOf (M.label L).core.character := rfl

theorem selected_powers_cover (h : ∀ L, M.PowerReady L) :
    ZeroCover selectedFamilies.finiteHecke.marked (dedekindMarked literalDedekindFamily) :=
  finiteHecke_zero_cover (selected_powers M h)

section Roots

variable {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    {bM fM aM : selectedFamilies.motivic.marked.Object → ℕ → ℝ}
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked)
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (h5 : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m))
    (h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1)
    (h7 : ∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM m j - aM m j) ≤ 1)

include h1 h2 h4 h5 h6 h7

theorem selected_root_outside_powers (h : OutsidePowers selectedFamilies.finiteHecke) :
    UNIVERSAL_RH selectedUniversal :=
  selected_b_tier_root h1 h2 (powerProduct h) h4 h5 h6 h7

theorem selected_root_powers (h : ∀ L, M.PowerReady L) : UNIVERSAL_RH selectedUniversal :=
  selected_b_tier_root h1 h2 (selected_powers M h) h4 h5 h6 h7

end Roots

section Image

variable (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked)
    (rhoG : ∀ g, ReflectLeft (selectedFamilies.grand.nontrivialZero g))
    (GI : WX06.GrandImage) (orders : ∀ m, WX05.OrderCase m)

include h1 h2 rhoG GI orders

theorem selected_orders_outside_powers (h : OutsidePowers selectedFamilies.finiteHecke) :
    UNIVERSAL_RH selectedUniversal :=
  WX05.selected_shared_of_orders ⟨h1, h2, powerProduct h⟩ rhoG GI orders

theorem selected_orders_powers (h : ∀ L, M.PowerReady L) : UNIVERSAL_RH selectedUniversal :=
  WX05.selected_shared_of_orders ⟨h1, h2, selected_powers M h⟩ rhoG GI orders

end Image

#check Abelian.continuation
#check Abelian.literal
#check Abelian.Passes
#check SubgroupList
#check PowerAt
#check OutsidePowers
#check DirichletModel.PowerReady
#check DirichletModel.BeyondSubfields
#check powerProduct
#check selected_powers
#check selected_root_outside_powers
#check selected_root_powers
#check selected_orders_outside_powers
#check selected_orders_powers

#print axioms Abelian.top_indices
#print axioms Abelian.tower_indices
#print axioms Abelian.inertia_eq
#print axioms Abelian.decomposition_eq
#print axioms Abelian.survives
#print axioms Abelian.at_lift
#print axioms Abelian.trivial_decomposition
#print axioms Abelian.local_identity
#print axioms Abelian.factorization
#print axioms Abelian.any_continuation
#print axioms Abelian.field_product
#print axioms Abelian.is_literal
#print axioms Abelian.product_iff
#print axioms list_of_powers
#print axioms PowerAt.literalList
#print axioms literal_iff_powers
#print axioms powers_of_cases
#print axioms DirichletModel.test_subgroup
#print axioms DirichletModel.forced
#print axioms DirichletModel.power_iff
#print axioms DirichletModel.subgroup_iff
#print axioms DirichletModel.shortest
#print axioms DirichletModel.literal_iff_beyond
#print axioms DirichletModel.shortestProduct
#print axioms DirichletModel.count_dvd
#print axioms Abelian.sector_product
#print axioms Abelian.quadratic
#print axioms Pole.obstruction
#print axioms Pole.descent
#print axioms powerProduct_value
#print axioms powerProduct_cover
#print axioms selected_powers_value
#print axioms selected_powers_count
#print axioms selected_powers_cover
#print axioms selected_root_outside_powers
#print axioms selected_root_powers
#print axioms selected_orders_outside_powers
#print axioms selected_orders_powers

end Secondgen.Admission.OddURH.WX03

end
