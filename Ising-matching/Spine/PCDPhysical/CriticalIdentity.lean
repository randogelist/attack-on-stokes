import Spine.PCDPhysical.InfiniteEvent

/-! S06: continuity from above for the actual measure, and composition with
the native-passed ordered box receiver. Remaining graph/marginal hypotheses
are exposed at the concrete finite restriction boundary. -/
namespace IsingMatching.PC31Physical
open Set MeasureTheory
open scoped ENNReal

theorem PCD_BOND_PHYSICAL_THETA_IDENTIFICATION
    (hmeas : ∀ R : ℕ, MeasurableSet (oneArm R))
    (hMass : ∀ (R : ℕ) (p : Set.Icc (0 : ℝ) 1),
      (bondLaw p).real (oneArm R) = bondW R (p : ℝ))
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    physicalTheta p = pcdBoxInf pcdBondBoxes p := by
  have hanti : Antitone (fun n : ℕ => oneArm (n+1)) := by
    intro a b hab
    exact PCD_BOUNDARY_EVENTS_ANTITONE (Nat.succ_le_succ hab)
  have heq : bondLaw (parameter p) infiniteOrigin =
      ⨅ n : ℕ, bondLaw (parameter p) (oneArm (n+1)) := by
    rw [PCD_ORIGIN_INFINITE_EQ_IINTER]
    exact hanti.measure_iInter (fun n => (hmeas (n+1)).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩
  unfold physicalTheta Measure.real
  rw [heq, ENNReal.toReal_iInf (fun n => measure_ne_top _ _)]
  change (⨅ n : ℕ, (bondLaw (parameter p)).real (oneArm (n+1))) =
    ⨅ n : ℕ, bondW (n+1) p
  simp_rw [hMass, parameter_eq p hp]

noncomputable def physicalPC31 : ℝ := IsingCriticality.pcInf physicalTheta

/-- The final physical threshold is independently defined via the infinite
Bernoulli law. This receiver is conditional on the explicitly stated
finite-event mass and measurability transport, not on diagonal sharpness. -/
theorem PCD_PC31_PHYSICAL_ATTACHMENT
    (hmeas : ∀ R : ℕ, MeasurableSet (oneArm R))
    (hMass : ∀ (R : ℕ) (p : Set.Icc (0 : ℝ) 1),
      (bondLaw p).real (oneArm R) = bondW R (p : ℝ)) :
    pcdOrderedValue pcdBondBoxes = physicalPC31 := by
  have hb := PCD_ORDERED_BOX_IDENTIFICATION pcdBondBoxes
    (fun n => (BOND_OBSERVABLE_CONTINUOUS (n+1)).continuousOn)
    PCD_BOND_STRICT (fun n => BOND_ZERO (n+1) (by omega)) (fun n => BOND_ONE (n+1))
  rw [hb]
  unfold physicalPC31 IsingCriticality.pcInf
  congr 1
  ext p
  constructor
  · rintro ⟨hp,hpos⟩
    exact ⟨hp, by rw [PCD_BOND_PHYSICAL_THETA_IDENTIFICATION hmeas hMass p hp]; exact hpos⟩
  · rintro ⟨hp,hpos⟩
    exact ⟨hp, by rw [← PCD_BOND_PHYSICAL_THETA_IDENTIFICATION hmeas hMass p hp]; exact hpos⟩

/-- Reduction to the two finite coordinate-transport obligations. -/
theorem PCD_PC31_FROM_LOCAL_TRANSPORT
    (hlaw : ∀ R p, LocalRestrictionLaw R p)
    (hgraph : ∀ R, LocalEventTransport R) :
    pcdOrderedValue pcdBondBoxes = physicalPC31 := by
  apply PCD_PC31_PHYSICAL_ATTACHMENT
  · intro R
    rw [hgraph R]
    exact (PCD_LOCAL_CONNECTED_EVENT_MEASURABLE R).preimage (PCD_LOCAL_RESTRICTION_MEASURABLE R)
  · intro R p
    exact PCD_BOUNDARY_CYLINDER_SUM R p (PCD_LOCAL_RESTRICTION_MEASURABLE R) (hlaw R p) (hgraph R)

end IsingMatching.PC31Physical
