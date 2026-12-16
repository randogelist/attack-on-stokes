import CX_01_OZDI.Spine.R04m_UpperAnnihilation
import CX_01_OZDI.Spine.R04l_FunctionalIdentification
import CX_01_OZDI.Spine.R04k_ResolventConvergence
import CX_01_OZDI.Spine.R04j_PolynomialChain
import CX_01_OZDI.Spine.R04i_AmbientBundle
import CX_01_OZDI.Spine.R04h_AmbientGenerating
import CX_01_OZDI.Spine.R04g_WeightedBundle
import CX_01_OZDI.Spine.R04f_WeightedDerivation
import CX_01_OZDI.Spine.R04e_LocalFiniteness
import CX_01_OZDI.Spine.R04d_BundledCoordinate
import CX_01_OZDI.Spine.R04c_NativeLaws
import CX_01_OZDI.Spine.R04b_NativeCoordinate
import CX_01_OZDI.Spine.R04a_FractionField
import CX_01_OZDI.Spine.R04_NativeField
import CX_01_OZDI.Spine.R03_FractionCarrier
import CX_01_OZDI.Spine.R02_FractionTransport
import CX_01_OZDI.Spine.R01_TransportLeibniz
import CX_01_OZDI.Spine.R00_FaithfulEvaluation
import CX_01_OZDI.Spine.R06_DualHB
import CX_01_OZDI.Spine.S02b_Separation
import CX_01_OZDI.Spine.S02a_Summability
import CX_01_OZDI.Spine.S06_Closure
import CX_01_OZDI.Spine.S04d_BoundaryBridge
namespace CX01OZDI
-- No claim that CX is the frozen CX_01; adapter must be supplied and proved.
theorem conditional_receiver (CX : Prop) (hCX : CX)
    (ha : AdmissionBridge CX) (hm : MinimalRelationBridge)
    (hs : SeparationBridge) (hb : SummabilityBridge)
    (hc : RecoveryBridge) : OZDI.Statement :=
  closure hm hs hb hc (ha hCX)
end CX01OZDI

namespace CX01OZDI
theorem conditional_receiver_bounded (CX : Prop) (hCX : CX)
    (ha : BoundedAdmissionBridge CX) (hm : MinimalRelationBridge)
    (hs : SeparationBridge) (hb : SummabilityBridge)
    (he : BoundaryEstimateBridge) : OZDI.Statement :=
  closure_bounded hm hs hb he (ha hCX)
end CX01OZDI

namespace CX01OZDI
-- R14: quantitative boundary estimate is internal, not an input.
theorem conditional_receiver_R14 (CX : Prop) (hCX : CX)
    (ha : BoundedAdmissionBridge CX) (hm : MinimalRelationBridge)
    (hs : SeparationBridge) (hb : SummabilityBridge) : OZDI.Statement :=
  closure_bounded hm hs hb boundary_estimate_derived (ha hCX)
end CX01OZDI

-- R15: the summability obligation is factored through a quadratic majorant.
namespace CX01OZDI
theorem conditional_receiver_R15 (CX : Prop) (hCX : CX)
    (ha : BoundedAdmissionBridge CX) (hm : MinimalRelationBridge)
    (hs : SeparationBridge) (hq : QuadraticMajorantBridge)
    (hp : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2)) : OZDI.Statement :=
  conditional_receiver_R14 CX hCX ha hm hs
    (summability_of_quadratic_majorant hq hp)
end CX01OZDI

namespace CX01OZDI
-- R16: finite majorant internal; shifted p-series API remains explicit.
theorem conditional_receiver_R16 (CX : Prop) (hCX : CX)
    (ha : BoundedAdmissionBridge CX) (hm : MinimalRelationBridge)
    (hs : SeparationBridge)
    (hp : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2)) : OZDI.Statement :=
  conditional_receiver_R15 CX hCX ha hm hs quadratic_majorant_derived hp
end CX01OZDI

namespace CX01OZDI
-- R17: summability is internal; no additional conjecture introduced.
theorem conditional_receiver_R17 (CX : Prop) (hCX : CX)
    (ha : BoundedAdmissionBridge CX) (hm : MinimalRelationBridge)
    (hs : SeparationBridge) : OZDI.Statement :=
  conditional_receiver_R14 CX hCX ha hm hs summability_derived
end CX01OZDI

namespace CX01OZDI
-- R23 candidate: arithmetic separation internalized.
theorem conditional_receiver_R23 (CX : Prop) (hCX : CX)
    (ha : BoundedAdmissionBridge CX) (hm : MinimalRelationBridge) : OZDI.Statement :=
  conditional_receiver_R17 CX hCX ha hm separation_derived
end CX01OZDI

namespace CX01OZDI
-- R24: generic minimal-degree descent internalized; polynomial step explicit.
theorem conditional_receiver_R24 (CX : Prop) (hCX : CX)
    (ha : BoundedAdmissionBridge CX) (hd : PolynomialDescentBridge) :
    OZDI.Statement :=
  conditional_receiver_R23 CX hCX ha (minimal_relation_of_descent hd)
end CX01OZDI

namespace CX01OZDI
-- R25: evaluation/constant contradiction implemented; two polynomial API facts explicit.
theorem conditional_receiver_R25 (CX : Prop) (hCX : CX)
    (ha : BoundedAdmissionBridge CX)
    (hc : ConstantOfZeroPartials) (hd : StrictPartialDegree) : OZDI.Statement :=
  conditional_receiver_R24 CX hCX ha (polynomial_descent_of_partial_facts hc hd)
end CX01OZDI

namespace CX01OZDI
-- R26: constant characterization reduced to the coefficient API identity.
theorem conditional_receiver_R26 (CX : Prop) (hCX : CX)
    (ha : BoundedAdmissionBridge CX) (hc : PartialCoefficientBridge)
    (hd : StrictPartialDegree) : OZDI.Statement :=
  conditional_receiver_R25 CX hCX ha (constant_of_partial_coefficients hc) hd
end CX01OZDI

namespace CX01OZDI
-- R27: coefficient identity internalized; strict degree remains explicit.
theorem conditional_receiver_R27 (CX : Prop) (hCX : CX)
    (ha : BoundedAdmissionBridge CX) (hd : StrictPartialDegree) : OZDI.Statement :=
  conditional_receiver_R26 CX hCX ha partial_coefficient_derived hd
end CX01OZDI

namespace CX01OZDI
-- R28: all non-admission bridges have candidate implementations.
theorem conditional_receiver_R28 (CX : Prop) (hCX : CX)
    (ha : BoundedAdmissionBridge CX) : OZDI.Statement :=
  conditional_receiver_R27 CX hCX ha strict_partial_degree_derived
end CX01OZDI

namespace CX01OZDI
-- R29: characterize the adapter; this does not discharge frozen CX_01.
theorem rigidity_of_ozdi (h : OZDI.Statement) : FunctionalRigidity := by
  have hi : Function.Injective evalP := by
    simpa [OZDI.Statement, AlgebraicIndependent, evalP] using h
  intro p hp z hz
  have hp0 : p = 0 := hi (by simpa [Relation] using hp)
  subst p
  simp [PFunctional, coefficient, gradient]

theorem boundary_bounded_iff_ozdi : BoundaryBounded ↔ OZDI.Statement := by
  constructor
  · intro h
    exact conditional_receiver_R28 BoundaryBounded h (fun x => x)
  · intro h
    exact bounded_of_rigidity (rigidity_of_ozdi h)

theorem rigidity_iff_ozdi : FunctionalRigidity ↔ OZDI.Statement := by
  constructor
  · intro h
    exact boundary_bounded_iff_ozdi.mp (bounded_of_rigidity h)
  · exact rigidity_of_ozdi

theorem admission_bridge_iff (CX : Prop) :
    BoundedAdmissionBridge CX ↔ (CX → OZDI.Statement) := by
  constructor
  · intro h hc
    exact boundary_bounded_iff_ozdi.mp (h hc)
  · intro h hc
    exact boundary_bounded_iff_ozdi.mpr (h hc)
end CX01OZDI

namespace CX01OZDI
theorem annihilation_iff_ozdi : FunctionalAnnihilation ↔ OZDI.Statement :=
  ⟨fun h => rigidity_iff_ozdi.mp (rigidity_of_annihilation h), annihilation_of_ozdi⟩

-- Both native adapters remain explicit; CX is not redefined.
theorem conditional_equivalence_R30 (CX : Prop)
    (hf : BoundedAdmissionBridge CX)
    (hr : FunctionalAnnihilation → CX) : CX ↔ OZDI.Statement :=
  ⟨fun h => conditional_receiver_R28 CX h hf,
    fun h => hr (annihilation_of_ozdi h)⟩
end CX01OZDI

namespace CX01OZDI
-- R48: explicitly integrate the long reverse route.
theorem upper_annihilation_iff_ozdi : UpperAnnihilation ↔ OZDI.Statement :=
  ⟨fun h => rigidity_iff_ozdi.mp (rigidity_of_upper_annihilation h),
    upper_annihilation_of_generating⟩

theorem upper_annihilation_iff_full : UpperAnnihilation ↔ FunctionalAnnihilation :=
  ⟨fun h => annihilation_of_ozdi (upper_annihilation_iff_ozdi.mp h),
    upper_annihilation_of_full⟩

theorem conditional_equivalence_R48 (CX : Prop)
    (hf : BoundedAdmissionBridge CX)
    (hr : UpperAnnihilation → CX) : CX ↔ OZDI.Statement :=
  ⟨fun h => conditional_receiver_R28 CX h hf,
    fun h => hr (upper_annihilation_of_generating h)⟩
end CX01OZDI
