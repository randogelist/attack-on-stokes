import ModifiedNSE.CoefficientCriterion
import ModifiedNSE.NativeAssembly
import ModifiedNSE.Assembly

/-! Classes of smooth native periodic data at a fixed positive viscosity. -/

set_option autoImplicit false

namespace ModifiedNSE.NativeCoverage
noncomputable section

open SingularClosure MethbokeAddon MethbokeAddon.WeakFouriermanB
open scoped ENNReal

def smoothData : Set Field := {a | SmoothSigmaZero a}

/-- The canonical Galerkin coefficients have one uniform bound on the
datum's QFB window along arbitrarily large cutoffs. -/
def fourierClass (ν : ℝ) (hν : 0 < ν) : Set Field :=
  {a | ∃ ha : SmoothSigmaZero a,
    CoefficientCriterion.BoundedOn cutoffModes (canonicalCoefficients ν hν a ha)
      (QuasiFeffermanB.cutoff (criticalL2Representative a) ν)}

/-- The Fourier charge of a maximal physical solution is bounded throughout
the preterminal portion of the same datum-dependent window. -/
def physicalClass (ν : ℝ) : Set Field :=
  {a | SmoothSigmaZero a ∧ NativeAssembly.TorusFourierFinite ν a}

def HasComparison (ν : ℝ) (hν : 0 < ν) (a : Field) (ha : SmoothSigmaZero a) : Prop :=
  ∃ (τ : ℝ≥0∞) (u : Velocity) (p : Pressure), MaximalClassicalFront ν a u p τ ∧
    SmoothWindowApproximation ν hν a ha u τ

theorem fourierClass_subset_smoothData (ν : ℝ) (hν : 0 < ν) :
    fourierClass ν hν ⊆ smoothData := by
  rintro a ⟨ha, _⟩
  exact ha

theorem mem_fourierClass_iff_regular (ν : ℝ) (hν : 0 < ν)
    (a : Field) (ha : SmoothSigmaZero a) (w : HasComparison ν hν a ha) :
    a ∈ fourierClass ν hν ↔ Native.Regular3 ν a := by
  obtain ⟨τ, u, p, front, approx⟩ := w
  have h := CoefficientCriterion.regular3_iff_bounded_coefficients ν hν a ha u p τ front approx
  constructor
  · rintro ⟨_, hbound⟩
    exact h.mpr hbound
  · intro hreg
    exact ⟨ha, h.mp hreg⟩

theorem physicalClass_eq_smoothData_iff (ν : ℝ) (hν : 0 < ν) :
    physicalClass ν = smoothData ↔ EhrenfestObstruction.NSE_B ν := by
  constructor
  · intro heq
    apply (NativeAssembly.nseB_iff_torusCoverage ν hν).mpr
    intro a ha
    have hm : a ∈ physicalClass ν := by rw [heq]; exact ha
    exact hm.2
  · intro hb
    apply Set.ext
    intro a
    constructor
    · exact fun h => h.1
    · intro ha
      exact ⟨ha, (NativeAssembly.nseB_iff_torusCoverage ν hν).mp hb a ha⟩

theorem fourierClass_eq_physicalClass (ν : ℝ) (hν : 0 < ν)
    (w : ∀ (a : Field) (ha : SmoothSigmaZero a), HasComparison ν hν a ha) :
    fourierClass ν hν = physicalClass ν := by
  apply Set.ext
  intro a
  constructor
  · rintro ⟨ha, hbound⟩
    have hreg := (mem_fourierClass_iff_regular ν hν a ha (w a ha)).mp ⟨ha, hbound⟩
    exact ⟨ha, (NativeAssembly.regular3_iff_torusFourierFinite ν hν a ha).mp hreg⟩
  · rintro ⟨ha, hphys⟩
    exact (mem_fourierClass_iff_regular ν hν a ha (w a ha)).mpr
      ((NativeAssembly.regular3_iff_torusFourierFinite ν hν a ha).mpr hphys)

theorem fourierClass_eq_smoothData_iff (ν : ℝ) (hν : 0 < ν)
    (w : ∀ (a : Field) (ha : SmoothSigmaZero a), HasComparison ν hν a ha) :
    fourierClass ν hν = smoothData ↔ EhrenfestObstruction.NSE_B ν := by
  rw [fourierClass_eq_physicalClass ν hν w]
  exact physicalClass_eq_smoothData_iff ν hν

/-- The verified local Galerkin bound controls the whole closed QFB window
when its endpoint fits inside the common Galerkin existence time. -/
theorem mem_fourierClass_of_cutoff_le (ν R : ℝ) (hν : 0 < ν) (hR : 0 ≤ R)
    (a : Field) (ha : SmoothSigmaZero a) (hinit : physicalDissipation a ≤ R)
    (hfit : QuasiFeffermanB.cutoff (criticalL2Representative a) ν ≤ localGalerkinTime ν R) :
    a ∈ fourierClass ν hν := by
  refine ⟨ha, (CoefficientCriterion.boundedOn_iff _ _ _).mpr (cofinalPeakBound_of_peakBound ?_)⟩
  refine ⟨2 * (R + 1), ?_⟩
  intro N t ht htH
  rw [spectralSquare_three_eq_dissipation]
  exact (galerkin_uniform_local_enstrophy_accumulation ν R hν hR a ha hinit N
    (canonicalGalerkinSolution ν hν a ha N) t ⟨ht, htH.trans hfit⟩).1

def smallData (ν C3 : ℝ) : Set Field :=
  {a | SmoothSigmaZero a ∧ NativeAssembly.onTorus a ∈ CInfSmall.Knu ν C3}

theorem smallData_subset_physicalClass (ν : ℝ) (hν : 0 < ν)
    (C3 C6 : ℝ) (endpoints : CInfSmall.AnalyticEndpoints C3 C6)
    (transport : NativeAssembly.EvolutionLift ν) :
    smallData ν C3 ⊆ physicalClass ν := by
  rintro a ⟨ha, hs⟩
  exact ⟨ha, (NativeAssembly.regular3_iff_torusFourierFinite ν hν a ha).mp
    (NativeAssembly.regular3_of_mem_Knu ν hν C3 C6 endpoints transport a ha hs)⟩

theorem smallData_subset_fourierClass (ν : ℝ) (hν : 0 < ν)
    (C3 C6 : ℝ) (endpoints : CInfSmall.AnalyticEndpoints C3 C6)
    (transport : NativeAssembly.EvolutionLift ν)
    (w : ∀ (a : Field) (ha : SmoothSigmaZero a), NativeAssembly.onTorus a ∈ CInfSmall.Knu ν C3 →
      HasComparison ν hν a ha) :
    smallData ν C3 ⊆ fourierClass ν hν := by
  rintro a ⟨ha, hs⟩
  exact (mem_fourierClass_iff_regular ν hν a ha (w a ha hs)).mpr
    (NativeAssembly.regular3_of_mem_Knu ν hν C3 C6 endpoints transport a ha hs)

end
end ModifiedNSE.NativeCoverage
