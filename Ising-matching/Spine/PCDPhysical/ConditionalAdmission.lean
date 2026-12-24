import Spine.PCDPhysical.CriticalIdentity

/-! S07: explicit conditional admission. No assumed threshold identity,
diagonal decay, numerical input, or Siegel-G premise. -/
namespace IsingMatching.PC31Physical
open Set MeasureTheory

structure PC31PhysicalTransport : Prop where
  restriction_law : ∀ R p, LocalRestrictionLaw R p
  event_transport : ∀ R, LocalEventTransport R

theorem PC31_CONDITIONAL_THETA (H : PC31PhysicalTransport) :
    ∀ p ∈ Icc (0 : ℝ) 1, physicalTheta p = pcdBoxInf pcdBondBoxes p := by
  apply PCD_BOND_PHYSICAL_THETA_IDENTIFICATION
  · intro R
    rw [H.event_transport R]
    exact (PCD_LOCAL_CONNECTED_EVENT_MEASURABLE R).preimage
      (PCD_LOCAL_RESTRICTION_MEASURABLE R)
  · intro R p
    exact PCD_BOUNDARY_CYLINDER_SUM R p (PCD_LOCAL_RESTRICTION_MEASURABLE R)
      (H.restriction_law R p) (H.event_transport R)

theorem PC31_CONDITIONAL_FORMAL_CLOSURE (H : PC31PhysicalTransport) :
    pcdOrderedValue pcdBondBoxes = physicalPC31 :=
  PCD_PC31_FROM_LOCAL_TRANSPORT H.restriction_law H.event_transport

theorem PC31_CONDITIONAL_EXTERNAL_CLOSURE (H : PC31PhysicalTransport) :
    pcdOrderedValue pcdBondBoxes = externalBond physicalTheta :=
  PCD_BOND_ORDERED_REMOTE physicalTheta (PC31_CONDITIONAL_THETA H)

theorem PC31_PHYSICAL_TRANSPORT : PC31PhysicalTransport :=
  ⟨PC31_LOCAL_RESTRICTION, PC31_LOCAL_EVENT_TRANSPORT⟩

theorem PC31_ORDERED_PHYSICAL :
    pcdOrderedValue pcdBondBoxes = physicalPC31 :=
  PC31_CONDITIONAL_FORMAL_CLOSURE PC31_PHYSICAL_TRANSPORT

end IsingMatching.PC31Physical
