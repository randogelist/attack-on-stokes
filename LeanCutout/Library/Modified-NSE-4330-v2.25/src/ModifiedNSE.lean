import ModifiedNSE.ViscosityUnionAB
import ModifiedNSE.BoxFourierMoment
import ModifiedNSE.PhysicalThresholdRay
import ModifiedNSE.SmallDataAB
import ModifiedNSE.NativeBoxViscosity
import ModifiedNSE.SobolevBallAdmission
import ModifiedNSE.FourierTimeLimit
import ModifiedNSE.PhysicalLimitVelocity
import ModifiedNSE.MonsterTheorem
import ModifiedNSE.MonsterEuclidean
import ModifiedNSE.SingleWindow
import ModifiedNSE.ViscosityUnion
import ModifiedNSE.Action
import ModifiedNSE.ClassEquality
import ModifiedNSE.CofinalAdmission
import ModifiedNSE.ShearExamples
import ModifiedNSE.TwoDimensionalCoverage
import ModifiedNSE.CoefficientCriterion
import ModifiedNSE.AllDimensions
import ModifiedNSE.Assembly
import ModifiedNSE.NativeAssembly
import ModifiedNSE.HalfNorm
import ModifiedNSE.Shear
import ModifiedNSE.Canonical
import ModifiedNSE.Coordinates
import ModifiedNSE.Dynamics
import ModifiedNSE.Boxes

/-! User-facing periodic endpoints and the exact scope of the A/B transfer. -/

set_option autoImplicit false
open SingularClosure MethbokeAddon.WeakFouriermanB
open scoped ENNReal

namespace ModifiedNSE
noncomputable section

/-- The ordinary cutoff coefficients in the prime-index coordinates of the
same smooth initial datum. -/
def PrimeCutoffFinite (ν : ℝ) (hν : 0 < ν) (a : Emperor.SmoothField) : Prop :=
  Coordinates.PrimeGalerkinFinite
    (fun N t => Emperor.toArithmetic (canonicalCoefficients ν hν a.val a.property N t))

/-- The local-in-time approximation estimate connects the canonical finite
ODEs to the actual maximal solution. After that estimate, the regularity and
both coordinate versions of the finiteness test agree datum by datum. -/
theorem modified_nse (ν : ℝ) (hν : 0 < ν) (a : Emperor.SmoothField)
    (u : Velocity) (p : Pressure) (τ : ℝ≥0∞)
    (front : MaximalClassicalFront ν a.val u p τ)
    (approximation : SmoothWindowApproximation ν hν a.val a.property u τ) :
    (Native.Regular3 ν a.val ↔ CanonicalFourierFinite ν hν a.val a.property) ∧
    (Native.Regular3 ν a.val ↔ PrimeCutoffFinite ν hν a) := by
  have ordinary := regular3_iff_canonicalFourierFinite ν hν a.val a.property
    u p τ front approximation
  exact ⟨ordinary, ordinary.trans (Coordinates.fourierFinite_iff_primeGalerkinFinite
    (canonicalCoefficients ν hν a.val a.property))⟩

/-- One maximal front per datum suffices. Approximation is required on that
front's compact smooth windows, with no assumption on its lifespan. -/
def ApproximationForSmoothData (ν : ℝ) (hν : 0 < ν) : Prop :=
  ∀ a : Emperor.SmoothField, ∃ (τ : ℝ≥0∞) (u : Velocity) (p : Pressure),
    MaximalClassicalFront ν a.val u p τ ∧
    SmoothWindowApproximation ν hν a.val a.property u τ

def CanonicalPrimeCoverage (ν : ℝ) (hν : 0 < ν) : Prop :=
  ∀ b : Emperor.ArithmeticField, PrimeCutoffFinite ν hν (Emperor.arithmeticEquiv.symm b)

theorem nseB_iff_canonicalPrimeCoverage (ν : ℝ) (hν : 0 < ν)
    (approximation : ApproximationForSmoothData ν hν) :
    MethbokeAddon.EhrenfestObstruction.NSE_B ν ↔ CanonicalPrimeCoverage ν hν := by
  have perDatum (a : Emperor.SmoothField) : Native.Regular3 ν a.val ↔ PrimeCutoffFinite ν hν a := by
    obtain ⟨τ, u, p, front, est⟩ := approximation a
    exact (modified_nse ν hν a u p τ front est).2
  constructor
  · intro hB b
    let a := Emperor.arithmeticEquiv.symm b
    exact (perDatum a).mp (hB a.val a.property)
  · intro hCharge a ha
    let b : Emperor.SmoothField := ⟨a, ha⟩
    apply (perDatum b).mpr
    have h := hCharge (Emperor.arithmeticEquiv b)
    rw [Equiv.symm_apply_apply] at h
    exact h

theorem nseA_iff_canonicalPrimeCoverage_iff_transfer (ν : ℝ) (hν : 0 < ν)
    (approximation : ApproximationForSmoothData ν hν) :
    (MethbokeAddon.R3Ehrenfest.NSE_A ν ↔ CanonicalPrimeCoverage ν hν) ↔
      (MethbokeAddon.NSEABReduction.WholeSpaceObstruction ν ↔
       MethbokeAddon.NSEABReduction.PeriodicObstruction ν) := by
  have hB := nseB_iff_canonicalPrimeCoverage ν hν approximation
  have hT := MethbokeAddon.NSEABReduction.equivalence_iff_obstruction_transfer ν hν
  exact ⟨fun h => hT.mp (h.trans hB.symm), fun h => (hT.mpr h).trans hB⟩

/-- The two universal tests in the working formulation. The expanding-domain
and sampling estimates identify the whole-space side. The smooth-window
estimate identifies periodic Galerkin coverage. The actual A/B reduction
then gives exactly the remaining obstruction-transfer proposition. -/
theorem boxCoverage_iff_primeCoverage_iff_transfer (ν : ℝ) (hν : 0 < ν)
    (domains : MethbokeAddon.NSEABReduction.ExpandingBoxCriterion ν)
    (sampling : Boxes.SamplingInputs ν)
    (approximation : ApproximationForSmoothData ν hν) :
    ((∀ a : MethbokeAddon.R3Ehrenfest.SmoothDatum,
        Boxes.SampledFourierFinite ν (Boxes.datumTransform a)) ↔ CanonicalPrimeCoverage ν hν) ↔
      (MethbokeAddon.NSEABReduction.WholeSpaceObstruction ν ↔
       MethbokeAddon.NSEABReduction.PeriodicObstruction ν) := by
  have hA := Boxes.nseA_iff_sampledFourierCoverage domains sampling
  have hT := nseA_iff_canonicalPrimeCoverage_iff_transfer ν hν approximation
  exact ⟨fun h => hT.mp (hA.trans h), fun h => hA.symm.trans (hT.mpr h)⟩

open MethbokeAddon in
/-- The A/B transfer and the small-data theorem in a single target. At the
fixed viscosity the remaining test ranges over the complement of the exact
archived admission predicate, with its regularity requirement intact. -/
theorem nseA_iff_remaining_torus_test (ν : ℝ) (hν : 0 < ν)
    (transfer : NSEABReduction.WholeSpaceObstruction ν ↔ NSEABReduction.PeriodicObstruction ν)
    (C3 C6 : ℝ) (endpoints : CInfSmall.AnalyticEndpoints C3 C6)
    (transport : NativeAssembly.EvolutionLift ν) :
    R3Ehrenfest.NSE_A ν ↔
      ∀ a : Field, SmoothSigmaZero a → NativeAssembly.onTorus a ∉ CInfSmall.Knu ν C3 →
        NativeAssembly.TorusFourierFinite ν a :=
  ((NSEABReduction.equivalence_iff_obstruction_transfer ν hν).mpr transfer).trans
    (NativeAssembly.nseB_iff_coverage_outside_Knu ν hν C3 C6 endpoints transport)

/-- At dimension three the new physical coefficients specialize to the native
fundamental-cube Fourier coefficients of the same velocity. -/
theorem physicalCoeff_three_onTorus (a : SingularClosure.Field) (k : Mode 3) (i : Fin 3) :
    Physical.coeff (NativeAssembly.onTorus a) k i = SingularClosure.datumFourierCoeff a k i :=
  NativeAssembly.onTorus_fourierCoeff a k i

end
end ModifiedNSE
