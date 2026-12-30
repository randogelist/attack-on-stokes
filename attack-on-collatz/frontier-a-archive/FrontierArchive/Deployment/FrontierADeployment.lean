import FrontierArchive.Deployment.FrontierAAnalysis
import FrontierArchive.Deployment.FrontierAOperator
import FrontierArchive.Deployment.FrontierAObstruction

namespace CollatzFiniteWitness.FrontierA

/-- The original operator family satisfies Frontier A if its retained
fixed-depth input and an actual residual certificate are supplied. -/
theorem FRONTIER_A_FROM_TAIL_CERTIFICATE
    (hdepth : ∀ K : Nat,
      Filter.liminf (cemeteryMass K) Filter.atTop = 0)
    (cert : ResidualCertificate cemeteryMass) :
    Filter.liminf (fun X => ⨆ k, cemeteryMass k X) Filter.atTop = 0 ∧
      FrontierA cemeteryMass := by
  have hcofinal : FixedDepthNull cemeteryMass := fun K =>
    cofinalSmall_of_liminf_eq_zero (cemeteryMass K)
      (cemeteryMass_le_one K) (hdepth K)
  constructor
  · exact residual_liminf_eq_zero cemeteryMass_nonnegative
      cemeteryMass_le_one hcofinal cert
  · exact residual_interchange cemeteryMass_nonnegative
      cemeteryMass_le_one hcofinal cert

/-- Deployment on the original source follows from the existing finite checker. -/
theorem WITNESS_IMPLIES_FRONTIER_A {d : Nat} (W : Witness d)
    (hW : check W = true) : FrontierA cemeteryMass :=
  zero_interchange (WITNESS_CEMETERY_MASS_ZERO W hW)

/-- The witness route gives exact zero at every cutoff and every depth. -/
theorem WITNESS_FRONTIER_A_ZERO_MASS {d : Nat} (W : Witness d)
    (hW : check W = true) : ∀ k X, cemeteryMass k X = 0 :=
  WITNESS_CEMETERY_MASS_ZERO W hW

/-- Boundedness, monotonicity, and fixed-depth nullity alone do not
give the genuine supremum/liminf interchange. -/
theorem FIXED_DEPTH_DOES_NOT_IMPLY_FRONTIER_A :
    (∀ k X, 0 ≤ delayedMass k X ∧ delayedMass k X ≤ 1) ∧
    (∀ X, Monotone (fun k => delayedMass k X)) ∧
    FixedDepthNull delayedMass ∧ ¬ FrontierA delayedMass := by
  exact ⟨fun k X => ⟨delayedMass_nonneg k X, delayedMass_le_one k X⟩,
    delayedMass_monotone, delayedMass_fixedDepthNull,
    delayedMass_not_frontierA⟩

/-- Both analytic inputs are supplied on the chosen cofinal scale. -/
theorem FRONTIER_A_FROM_COFINAL_SUBSEQUENCE (S : Nat → Nat)
    (hS : EventuallyCofinal S)
    (hdepth : ∀ K : Nat,
      Filter.liminf (fun j => cemeteryMass K (S j)) Filter.atTop = 0)
    (cert : ResidualCertificate (fun k j => cemeteryMass k (S j))) :
    FrontierA cemeteryMass := by
  have hsub : FixedDepthNull (fun k j => cemeteryMass k (S j)) := fun K =>
    cofinalSmall_of_liminf_eq_zero (fun j => cemeteryMass K (S j))
      (fun j => cemeteryMass_le_one K (S j)) (hdepth K)
  have hsmall := residual_uniformSmall_of_cofinal_subsequence
    cemeteryMass S hS (fun k j => cemeteryMass_le_one k (S j)) hsub cert
  have hglobal : FixedDepthNull cemeteryMass := by
    intro K ε hε X0
    obtain ⟨X, hX, hx⟩ := hsmall ε hε X0
    exact ⟨X, hX, hx K⟩
  exact le_of_eq
    ((uniformSmall_liminf_eq_zero cemeteryMass_nonnegative
      cemeteryMass_le_one hsmall).trans
      (fixedDepth_iSup_liminf_eq_zero cemeteryMass_nonnegative hglobal).symm)

/-- This is the frozen Frontier A lane; the inherited tower is separate. -/
def frontierScale (j : Nat) : Nat := 2 ^ (2 ^ j)

theorem frontierScale_eventuallyCofinal : EventuallyCofinal frontierScale := by
  intro X0
  refine ⟨X0, ?_⟩
  intro j hj
  have h1 := index_lt_two_pow j
  have h2 := index_lt_two_pow (2 ^ j)
  unfold frontierScale
  omega

/-- No fixed-depth subsequence input is inferred from a global liminf. -/
theorem FRONTIER_A_SUPERDYADIC_LANE
    (hdepth : ∀ K : Nat,
      Filter.liminf (fun j => cemeteryMass K (frontierScale j)) Filter.atTop = 0)
    (cert : ResidualCertificate (fun k j => cemeteryMass k (frontierScale j))) :
    FrontierA cemeteryMass :=
  FRONTIER_A_FROM_COFINAL_SUBSEQUENCE frontierScale
    frontierScale_eventuallyCofinal hdepth cert

end CollatzFiniteWitness.FrontierA

#print CollatzFiniteWitness.FrontierA.FrontierA
#print CollatzFiniteWitness.FrontierA.frontierScale
#check CollatzFiniteWitness.FrontierA.FRONTIER_A_FROM_TAIL_CERTIFICATE
#check CollatzFiniteWitness.FrontierA.WITNESS_IMPLIES_FRONTIER_A
#check CollatzFiniteWitness.FrontierA.WITNESS_FRONTIER_A_ZERO_MASS
#check CollatzFiniteWitness.FrontierA.FIXED_DEPTH_DOES_NOT_IMPLY_FRONTIER_A
#check CollatzFiniteWitness.FrontierA.FRONTIER_A_FROM_COFINAL_SUBSEQUENCE
#check CollatzFiniteWitness.FrontierA.FRONTIER_A_SUPERDYADIC_LANE
#print axioms CollatzFiniteWitness.FrontierA.FRONTIER_A_FROM_TAIL_CERTIFICATE
#print axioms CollatzFiniteWitness.FrontierA.WITNESS_IMPLIES_FRONTIER_A
#print axioms CollatzFiniteWitness.FrontierA.WITNESS_FRONTIER_A_ZERO_MASS
#print axioms CollatzFiniteWitness.FrontierA.FIXED_DEPTH_DOES_NOT_IMPLY_FRONTIER_A
#print axioms CollatzFiniteWitness.FrontierA.FRONTIER_A_FROM_COFINAL_SUBSEQUENCE
#print axioms CollatzFiniteWitness.FrontierA.FRONTIER_A_SUPERDYADIC_LANE
