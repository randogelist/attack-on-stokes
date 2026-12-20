import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeNewtonLift
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckePlaceCheck

/-!
# WX-01. Selected applications of finite local degree

The Hecke-to-Grand cover follows at the original point. The separate
reflection input in the final application belongs to the Grand readout.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms

/-- A quadratic source and up to two linear targets. The old PlaceTest
already checks the first two traces, so no additional samples are needed. -/
theorem PlaceTest.split_two {K : Type} [Field K] [NumberField K]
    {F : LanglandsFamily} {f : ℂ → ℂ} (M : PlaceTest F f K)
    (hs : Module.finrank ℚ K ≤ 2) (ha : M.aux.coeff = 0)
    (hg : M.targets.count ≤ 2) (ht : ∀ i, LinearEuler (M.targets.term i).coeff) :
    NewtonImage F f := by
  have hu : DegreeBound M.aux.coeff 0 := by
    rw [ha]
    exact DegreeBound.unit
  exact M.newton (r := fun _ => 1) hu (fun i => DegreeBound.linear (ht i))
    (by simpa using hs) (by simpa using hg)

theorem selected_newton_cover
    (h : ∀ L, NewtonImage selectedFamilies.grand (selectedFamilies.hecke.value L)) :
    ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand) :=
  selected_cofinal_euler_cover fun L => (h L).cofinal

section Residual

variable (prim : PrimitiveEulerImages selectedFamilies.grand)
    (other : ∀ L : selectedFamilies.hecke.Object,
      OutsideTwists (selectedFamilies.hecke.value L) →
      NewtonImage selectedFamilies.grand (selectedFamilies.hecke.value L))

include prim other

theorem selected_residual_newton_cover :
    ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand) := by
  apply (selected_cover_iff_outside (primitive_euler_cover prim)).mpr
  intro L s hs hz miss
  exact (other L ⟨s, hs, hz, miss⟩).transfer hs hz

theorem selected_newton_dedekind_cover
    (labels : CharacterPlaces selectedFamilies.hecke)
    (boxes : WX02.Tower.ResidualBoxes selectedFamilies.hecke) :
    ZeroCover (dedekindMarked literalDedekindFamily) (grandMarked selectedFamilies.grand) :=
  (WX02.Tower.selected_reduced_h2 labels.diagonal boxes).trans
    (selected_residual_newton_cover prim other)

theorem selected_newton_orders
    (labels : CharacterPlaces selectedFamilies.hecke)
    (boxes : WX02.Tower.ResidualBoxes selectedFamilies.hecke)
    (M : WX03.DirichletModel selectedFamilies.finiteHecke)
    (rhoG : ∀ g, ReflectLeft (selectedFamilies.grand.nontrivialZero g))
    (GI : WX06.GrandImage) (orders : ∀ m, WX05.OrderCase m) :
    UNIVERSAL_RH selectedUniversal :=
  WX05.selected_shared_of_orders
    (WX02.Tower.selected_reduced_providers (selected_residual_newton_cover prim other)
      labels.diagonal boxes (WX03.selected_record M)) rhoG GI orders

end Residual

#check @NewtonImage.of_traces
#check @NewtonImage.of_places
#print axioms PlaceTest.split_two
#print axioms selected_newton_cover
#print axioms selected_residual_newton_cover
#print axioms selected_newton_dedekind_cover
#print axioms selected_newton_orders

end Secondgen.Admission.OddURH.WX01

end
