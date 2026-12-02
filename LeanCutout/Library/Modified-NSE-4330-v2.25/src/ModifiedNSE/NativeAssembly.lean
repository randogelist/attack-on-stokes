import ModifiedNSE.Native
import SingularClosure.PeriodicFourierRealization
import CInfSmall.Admission
import C_INF_SIGMA_ZERO_SMALL_GLOBAL_REGULARITY

/-! The two source developments describe periodic fields in different coordinates.
The quotient and cube coefficients below agree mode by mode. For the full
physical small-data solution, the translation of the evolution contracts is
an explicit hypothesis, separate from the coefficient identity. -/

set_option autoImplicit false

open Set SingularClosure MethbokeAddon.WeakFouriermanB
open scoped BigOperators ENNReal

namespace ModifiedNSE.NativeAssembly
noncomputable section

/-- Evaluate a Euclidean lift on the canonical representatives of the unit torus. -/
def onTorus (a : Field) : CInfSmall.Field :=
  fun θ => a (torusDatumRepresentative θ)

theorem lift_onTorus (a : Field) (hp : SpatialPeriodic a) :
    CInfSmall.liftField (onTorus a) = a := by
  funext x
  exact torusDatumRepresentative_periodic a hp x

theorem onTorus_lift (b : CInfSmall.Field) :
    onTorus (CInfSmall.liftField b) = b := by
  funext θ
  change b (CInfSmall.quotientPoint (torusDatumRepresentative θ)) = b θ
  apply congrArg b
  funext i
  exact torusDatumRepresentative_coe θ i

/-- Agreement between the Haar Fourier coefficient and the physical cube integral. -/
theorem onTorus_fourierCoeff (a : Field) (k : Frequency) (i : Fin 3) :
    CInfSmall.fourierCoeff (onTorus a) k i = datumFourierCoeff a k i :=
  torusDatumComponent_fourierCoeff a i k

theorem fourierCoeff_onTorus_eq (a : Field) :
    CInfSmall.fourierCoeff (onTorus a) = datumFourierCoeff a := by
  funext k i
  exact onTorus_fourierCoeff a k i

/-- Square-gradient charge evaluated on the quotient-torus coefficients. -/
def torusCharge (b : CInfSmall.Field) : ℝ :=
  (4 * Real.pi ^ 2) * FourierEnstrophy (CInfSmall.fourierCoeff b)

theorem torusCharge_onTorus (a : Field) :
    torusCharge (onTorus a) = Native.sliceFourierCharge a := by
  unfold torusCharge Native.sliceFourierCharge
  rw [fourierCoeff_onTorus_eq]

/-- On every native smooth solenoidal slice the Fourier sum genuinely converges. -/
theorem torusCharge_summable (a : Field) (ha : SmoothSigmaZero a) :
    Summable (FourierEnstrophyTerm (CInfSmall.fourierCoeff (onTorus a))) := by
  rw [fourierCoeff_onTorus_eq]
  exact smoothSigmaZero_fourierEnstrophy_summable a ha

theorem torusCharge_eq_dissipation (a : Field) (ha : SmoothSigmaZero a) :
    torusCharge (onTorus a) = physicalDissipation a :=
  (torusCharge_onTorus a).trans (Native.sliceFourierCharge_eq_dissipation a ha)

def TorusPeak (u : Velocity) (τ : ℝ≥0∞) (H : ℝ) : Prop :=
  ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) H, ENNReal.ofReal t < τ → torusCharge (onTorus (u t)) ≤ B

theorem torusPeak_iff_native (u : Velocity) (τ : ℝ≥0∞) (H : ℝ) :
    TorusPeak u τ H ↔ Native.FrontFourierBound u τ H := by
  simp only [TorusPeak, Native.FrontFourierBound, torusCharge_onTorus]

def TorusFourierFinite (ν : ℝ) (a : Field) : Prop :=
  ∃ (τ : ℝ≥0∞) (u : Velocity) (p : Pressure), MaximalClassicalFront ν a u p τ ∧
    TorusPeak u τ (QuasiFeffermanB.cutoff (criticalL2Representative a) ν)

theorem regular3_iff_torusFourierFinite (ν : ℝ) (hν : 0 < ν)
    (a : Field) (ha : SmoothSigmaZero a) :
    Native.Regular3 ν a ↔ TorusFourierFinite ν a := by
  simpa only [TorusFourierFinite, Native.PeriodicFourierFinite, torusPeak_iff_native] using
    Native.regular3_iff_periodicFourierFinite ν hν a ha

def TorusCoverage (ν : ℝ) : Prop :=
  ∀ a : Field, SmoothSigmaZero a → TorusFourierFinite ν a

theorem nseB_iff_torusCoverage (ν : ℝ) (hν : 0 < ν) :
    MethbokeAddon.EhrenfestObstruction.NSE_B ν ↔ TorusCoverage ν := by
  constructor
  · intro hb a ha
    exact (regular3_iff_torusFourierFinite ν hν a ha).mp (hb a ha)
  · intro h a ha
    exact (regular3_iff_torusFourierFinite ν hν a ha).mpr (h a ha)

open MethbokeAddon.NSEABReduction

theorem nseA_iff_torusCoverage_iff_transfer (ν : ℝ) (hν : 0 < ν) :
    (MethbokeAddon.R3Ehrenfest.NSE_A ν ↔ TorusCoverage ν) ↔
      (WholeSpaceObstruction ν ↔ PeriodicObstruction ν) := by
  have hb := nseB_iff_torusCoverage ν hν
  have ht := equivalence_iff_obstruction_transfer ν hν
  exact ⟨fun h => ht.mp (h.trans hb.symm), fun h => (ht.mpr h).trans hb⟩

/-- Transport of the quotient solution itself, including its pressure.
This is the extra calculus and measure comparison required by the small-data route. -/
def EvolutionLift (ν : ℝ) : Prop :=
  ∀ (b : CInfSmall.Field) (u : CInfSmall.Velocity) (p : CInfSmall.Pressure),
    CInfSmall.GlobalEvolution ν b u p →
      GlobalSmoothNSE ν (CInfSmall.liftField b)
        (fun t => CInfSmall.liftField (u t)) (fun t => CInfSmall.liftScalar (p t))

theorem regular3_of_mem_Knu (ν : ℝ) (hν : 0 < ν)
    (C3 C6 : ℝ) (endpoints : CInfSmall.AnalyticEndpoints C3 C6)
    (transport : EvolutionLift ν) (a : Field) (ha : SmoothSigmaZero a)
    (hsmall : onTorus a ∈ CInfSmall.Knu ν C3) : Native.Regular3 ν a := by
  obtain ⟨u, p, he, _, _⟩ :=
    CInfSmall.C_INF_SIGMA_ZERO_SMALL_GLOBAL_REGULARITY_OF_ENDPOINTS
      C3 C6 endpoints ν hν (onTorus a) hsmall
  have hg := transport (onTorus a) u p he
  rw [lift_onTorus a ha.periodic] at hg
  exact ⟨_, _, hg⟩

/-- When the archived analytic endpoints and the physical solution lift are
supplied, only data outside the archived small class need the Fourier test. -/
theorem nseB_iff_coverage_outside_Knu (ν : ℝ) (hν : 0 < ν)
    (C3 C6 : ℝ) (endpoints : CInfSmall.AnalyticEndpoints C3 C6)
    (transport : EvolutionLift ν) :
    MethbokeAddon.EhrenfestObstruction.NSE_B ν ↔
      ∀ a : Field, SmoothSigmaZero a → onTorus a ∉ CInfSmall.Knu ν C3 →
        TorusFourierFinite ν a := by
  constructor
  · intro hb a ha _
    exact (nseB_iff_torusCoverage ν hν).mp hb a ha
  · intro h a ha
    by_cases hs : onTorus a ∈ CInfSmall.Knu ν C3
    · exact regular3_of_mem_Knu ν hν C3 C6 endpoints transport a ha hs
    · exact (regular3_iff_torusFourierFinite ν hν a ha).mpr (h a ha hs)

end
end ModifiedNSE.NativeAssembly
