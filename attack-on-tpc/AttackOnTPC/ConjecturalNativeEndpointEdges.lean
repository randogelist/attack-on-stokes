import AttackOnTPC.ConjecturalFactorialAnalytic
import AttackOnTPC.ShiftedHausdorffCore
import LanglandsAssembly.ATierableAxiomEndpoints

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology
open LanglandsAssembly
open AttackOnTPC.TraceReceiver
open AttackOnTPC.ShiftedHausdorff

namespace AttackOnTPC.ConjecturalClosure

/-!
Generic object-matching interfaces between the exact TPC Hausdorff moments and
the registered native project endpoints.

No selected matching object and no closure witness is asserted in this file.
Each identification fixes the exact sequence being compared.  The receiving
theorems then turn the already proved TPC moment-edge equivalence into
endpoint-specific equivalences.
-/

def BernsteinRadiusOne (B : HVRBernsteinGrowth) : Prop :=
  B.spectralRadius = 1

def PositiveHVRMomentEdge (H : HVRPositiveResolvent) : Prop :=
  Tendsto
    (fun k : ℕ => H.actualNormalizedMoment k ^ ((k : ℝ)⁻¹))
    atTop (𝓝 1)

def PrincipalAHVRTraceEdge (H : PrincipalAHVR) : Prop :=
  Tendsto
    (fun k : ℕ => H.referenceTrace k ^ ((k : ℝ)⁻¹))
    atTop (𝓝 1)

def PrincipalAHVRPNTZeroEdge
    (P : PrincipalAHVRPNT) (tests : ℕ → TestFunction) : Prop :=
  Tendsto
    (fun k : ℕ => P.zeroStatistic (tests k) ^ ((k : ℝ)⁻¹))
    atTop (𝓝 1)

structure BernsteinMomentIdentification
    (A : ℕ → ℝ) (B : HVRBernsteinGrowth) : Prop where
  rootScale_eq : B.rootScale = rootMoment A

structure PositiveHVRMomentIdentification
    (A : ℕ → ℝ) (H : HVRPositiveResolvent) : Prop where
  moment_eq : H.actualNormalizedMoment = moments A

structure PrincipalAHVRTraceIdentification
    (A : ℕ → ℝ) (H : PrincipalAHVR) : Prop where
  trace_eq : H.referenceTrace = moments A

structure PrincipalAHVRPNTZeroIdentification
    (A : ℕ → ℝ) (P : PrincipalAHVRPNT) where
  tests : ℕ → TestFunction
  zero_eq : ∀ k : ℕ, P.zeroStatistic (tests k) = moments A k

/-- Fixed-test AHVRPNT reconstruction is inherited directly from the endpoint.
It does not provide any moving-test or shifted-pair positivity statement. -/
theorem PRINCIPAL_AHVRPNT_FIXED_TEST_RECONSTRUCTION
    (A : ℕ → ℝ) (P : PrincipalAHVRPNT)
    (I : PrincipalAHVRPNTZeroIdentification A P) :
    ∀ k : ℕ,
      Tendsto (fun X : ℕ => P.primeStatistic X (I.tests k)) atTop
        (𝓝 (P.zeroStatistic (I.tests k))) :=
  fun k => P.reconstruction (I.tests k)

theorem EDGE_SATURATION_IFF_BERNSTEIN_RADIUS_ONE
    (A : ℕ → ℝ) (B : HVRBernsteinGrowth)
    (I : BernsteinMomentIdentification A B) :
    EdgeSaturation A ↔ BernsteinRadiusOne B := by
  constructor
  · intro hEdge
    have hB : Tendsto (rootMoment A) atTop (𝓝 B.spectralRadius) := by
      simpa only [I.rootScale_eq] using B.rootScale_tendsto
    exact tendsto_nhds_unique hB hEdge
  · intro hRadius
    unfold BernsteinRadiusOne at hRadius
    unfold EdgeSaturation
    simpa only [I.rootScale_eq, hRadius] using B.rootScale_tendsto

theorem EDGE_SATURATION_IFF_POSITIVE_HVR_MOMENT_EDGE
    (A : ℕ → ℝ) (H : HVRPositiveResolvent)
    (I : PositiveHVRMomentIdentification A H) :
    EdgeSaturation A ↔ PositiveHVRMomentEdge H := by
  unfold EdgeSaturation PositiveHVRMomentEdge rootMoment
  simpa only [I.moment_eq]

theorem EDGE_SATURATION_IFF_PRINCIPAL_AHVR_TRACE_EDGE
    (A : ℕ → ℝ) (H : PrincipalAHVR)
    (I : PrincipalAHVRTraceIdentification A H) :
    EdgeSaturation A ↔ PrincipalAHVRTraceEdge H := by
  unfold EdgeSaturation PrincipalAHVRTraceEdge rootMoment
  simpa only [I.trace_eq]

theorem EDGE_SATURATION_IFF_PRINCIPAL_AHVRPNT_ZERO_EDGE
    (A : ℕ → ℝ) (P : PrincipalAHVRPNT)
    (I : PrincipalAHVRPNTZeroIdentification A P) :
    EdgeSaturation A ↔ PrincipalAHVRPNTZeroEdge P I.tests := by
  unfold EdgeSaturation PrincipalAHVRPNTZeroEdge rootMoment
  simpa only [I.zero_eq]

def PrincipalAHVRPNTMomentClosure
    (P : PrincipalAHVRPNT) (tests : ℕ → TestFunction) : Prop :=
  PrincipalAHVRPNTZeroEdge P tests ∧
    ∀ k : ℕ,
      Tendsto (fun X : ℕ => P.primeStatistic X (tests k)) atTop
        (𝓝 (P.zeroStatistic (tests k)))

theorem TPC_IFF_BERNSTEIN_RADIUS_ONE
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (B : HVRBernsteinGrowth)
    (I : BernsteinMomentIdentification A B) :
    TwinPrimeConjecture ↔ BernsteinRadiusOne B :=
  (TPC_IFF_SHIFTED_EDGE_SATURATION A hA).trans
    (EDGE_SATURATION_IFF_BERNSTEIN_RADIUS_ONE A B I)

theorem TPC_IFF_POSITIVE_HVR_MOMENT_EDGE
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (H : HVRPositiveResolvent)
    (I : PositiveHVRMomentIdentification A H) :
    TwinPrimeConjecture ↔ PositiveHVRMomentEdge H :=
  (TPC_IFF_SHIFTED_EDGE_SATURATION A hA).trans
    (EDGE_SATURATION_IFF_POSITIVE_HVR_MOMENT_EDGE A H I)

theorem TPC_IFF_PRINCIPAL_AHVR_TRACE_EDGE
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (H : PrincipalAHVR)
    (I : PrincipalAHVRTraceIdentification A H) :
    TwinPrimeConjecture ↔ PrincipalAHVRTraceEdge H :=
  (TPC_IFF_SHIFTED_EDGE_SATURATION A hA).trans
    (EDGE_SATURATION_IFF_PRINCIPAL_AHVR_TRACE_EDGE A H I)

theorem TPC_IFF_PRINCIPAL_AHVRPNT_ZERO_EDGE
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (P : PrincipalAHVRPNT)
    (I : PrincipalAHVRPNTZeroIdentification A P) :
    TwinPrimeConjecture ↔ PrincipalAHVRPNTZeroEdge P I.tests :=
  (TPC_IFF_SHIFTED_EDGE_SATURATION A hA).trans
    (EDGE_SATURATION_IFF_PRINCIPAL_AHVRPNT_ZERO_EDGE A P I)

theorem TPC_IFF_PRINCIPAL_AHVRPNT_MOMENT_CLOSURE
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (P : PrincipalAHVRPNT)
    (I : PrincipalAHVRPNTZeroIdentification A P) :
    TwinPrimeConjecture ↔ PrincipalAHVRPNTMomentClosure P I.tests := by
  constructor
  · intro hTPC
    exact
      ⟨(TPC_IFF_PRINCIPAL_AHVRPNT_ZERO_EDGE A hA P I).mp hTPC,
        PRINCIPAL_AHVRPNT_FIXED_TEST_RECONSTRUCTION A P I⟩
  · rintro ⟨hEdge, _⟩
    exact (TPC_IFF_PRINCIPAL_AHVRPNT_ZERO_EDGE A hA P I).mpr hEdge

end AttackOnTPC.ConjecturalClosure
