import RamanujansPackage.Spine.WX01_DirichletRSTestTransport

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace RamanujansPackage

/-!
The original WX01 contract permits m = 0. Its reverse implication is
therefore unconditional, and under the literal AHVRPNT hypothesis it
is exactly weak RS test boundedness. This is a separate strict candidate,
not imported by the axiom-assisted work-check.
-/

theorem RS_TRANSPORT_OF_WEAK_TEST_BOUND
    (F : RSFamily) (h : RSWeakTestBound F) :
    DirichletRSTestTransport F := by
  intro π f
  obtain ⟨B, hB, hb⟩ := h π f
  refine ⟨0, Fin.elim0, B, hB, ?_⟩
  intro X
  simpa using hb X

theorem WX01_TRANSPORT_IFF_WEAK_TEST_BOUND
    (F : RSFamily) (h : AHVRPNT) :
    DirichletRSTestTransport F ↔ RSWeakTestBound F :=
  ⟨fun W => RS_WEAK_TEST_BOUND_OF_TRANSPORT F W h,
    RS_TRANSPORT_OF_WEAK_TEST_BOUND F⟩

end RamanujansPackage
