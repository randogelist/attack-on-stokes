import ModifiedNSE.CofinalEnergy
import ModifiedNSE.CofinalLimit
import ModifiedNSE.ClassEquality
import ModifiedNSE.ParallelCoverage

/-! From a cofinal Fourier bound at the native observation horizon to a
global classical pair, using the same subsequence throughout compactness. -/

set_option autoImplicit false

namespace ModifiedNSE.NativeCoverage
noncomputable section
open Set Filter MeasureTheory SingularClosure MethbokeAddon.WeakFouriermanB
open scoped ENNReal Interval

theorem regular3_of_mem_fourierClass (ν : ℝ) (hν : 0 < ν)
    (a : Field) (haF : a ∈ fourierClass ν hν) : Native.Regular3 ν a := by
  obtain ⟨ha, hwindow⟩ := haF
  let H := QuasiFeffermanB.cutoff (criticalL2Representative a) ν
  have hH : 0 ≤ H := QuasiFeffermanB.CUTOFF_NONNEG (criticalL2Representative a) hν
  obtain ⟨K, hK⟩ := (CoefficientCriterion.boundedOn_iff _ _ _).mp hwindow
  let g := fun m : ℕ => canonicalGalerkinSolution ν hν a ha (m + 1)
  have hfreq : ∃ᶠ m : ℕ in atTop, ∀ t ∈ Icc (0 : ℝ) H,
      coefficientDissipation (m + 1) ((g m).coeff t) ≤ max K 0 := by
    apply frequently_atTop.mpr
    intro n
    obtain ⟨N, hN, hb⟩ := hK (n + 1)
    cases N with
    | zero => omega
    | succ m =>
      refine ⟨m, by omega, ?_⟩
      intro t ht
      have h := hb t ht.1 ht.2
      rw [spectralSquare_three_eq_dissipation] at h
      exact h.trans (le_max_left K 0)
  obtain ⟨φ, hφ, hcap⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨T, hHT, S, hS, h2⟩ := CofinalEnergy.h2_past_window hν φ
    (fun n => g (φ n)) hH (le_max_right K 0) hcap
  have hT := hH.trans_lt hHT
  obtain ⟨L, hL⟩ := Cofinal.local_sobolev_flow_of_cofinal_H2
    ν hν a ha φ hφ T hT S hS h2
  obtain ⟨U, P, hglobal, _⟩ := finite_cap_classical_admission ν T a L.velocity L.pressure
    hν hHT (L.initialClassicalFront hT a ha hL)
  exact ⟨U, P, hglobal⟩

theorem fourierClass_subset_physicalClass (ν : ℝ) (hν : 0 < ν) :
    fourierClass ν hν ⊆ physicalClass ν := by
  intro a hm
  have ha := fourierClass_subset_smoothData ν hν hm
  exact ⟨ha, (NativeAssembly.regular3_iff_torusFourierFinite ν hν a ha).mp
    (regular3_of_mem_fourierClass ν hν a hm)⟩

/-- No smooth-window comparison premise is needed for this direction. -/
theorem nseB_of_fourierClass_eq (ν : ℝ) (hν : 0 < ν) (hcov : fourierClass ν hν = smoothData) :
    MethbokeAddon.EhrenfestObstruction.NSE_B ν := by
  intro a ha
  apply regular3_of_mem_fourierClass ν hν a
  rw [hcov]
  exact ha

/-- Remaining data have a nonzero advective interaction among their initial
Fourier modes, fail the critical smallness test, and need a longer QFB window
than the initial enstrophy estimate supplies. -/
def RemainingHighTest (ν : ℝ) (hν : 0 < ν) (L : ℝ) : Prop :=
  ∀ (a : Field) (ha : SmoothSigmaZero a),
    ENNReal.ofReal (2 * Real.pi * ν ^ 2) ≤ QuasiFeffermanB.physicalHalfEnergy a →
    localGalerkinTime ν (physicalDissipation a) < QuasiFeffermanB.cutoff (criticalL2Representative a) ν →
    ¬ ParallelCoverage.ParallelData a →
    CoefficientCriterion.BoundedOn (HighModes.highModes L) (canonicalCoefficients ν hν a ha)
      (QuasiFeffermanB.cutoff (criticalL2Representative a) ν)

theorem fourierClass_eq_iff_remaining_interactions (ν : ℝ) (hν : 0 < ν) (L : ℝ) (hL : 0 ≤ L) :
    fourierClass ν hν = smoothData ↔ RemainingHighTest ν hν L := by
  constructor
  · intro heq a ha hs ht _
    exact (fourierClass_eq_iff_remaining_high ν hν L hL).mp heq a ha hs ht
  · intro rem
    apply (fourierClass_eq_iff_remaining_high ν hν L hL).mpr
    intro a ha hs ht
    by_cases hp : ParallelCoverage.ParallelData a
    · obtain ⟨_, hb⟩ := ParallelCoverage.mem_fourierClass ν hν a ha hp
      exact (HighModes.boundedOn_iff_high ν hν a ha L hL _).mp hb
    · exact rem a ha hs ht hp

theorem nseB_of_remaining_interactions (ν : ℝ) (hν : 0 < ν) (L : ℝ) (hL : 0 ≤ L)
    (h : RemainingHighTest ν hν L) : MethbokeAddon.EhrenfestObstruction.NSE_B ν :=
  nseB_of_fourierClass_eq ν hν ((fourierClass_eq_iff_remaining_interactions ν hν L hL).mpr h)

/-- For each proposed bound, a singular datum must exceed it in the high
modes at some time in every sufficiently large Galerkin cutoff. -/
theorem high_excursions_of_singularity (ν : ℝ) (hν : 0 < ν) (a : Field) (ha : SmoothSigmaZero a)
    (hsing : ¬ Native.Regular3 ν a) (L : ℝ) (hL : 0 ≤ L) (B : ℝ) :
    ∃ n : ℕ, ∀ N : ℕ, n ≤ N → ∃ t : ℝ, 0 ≤ t ∧
      t ≤ QuasiFeffermanB.cutoff (criticalL2Representative a) ν ∧
      B < spectralSquare (HighModes.highModes L N) (canonicalCoefficients ν hν a ha N t) := by
  classical
  have hbad : ¬ CofinalPeakBound (HighModes.highModes L) (canonicalCoefficients ν hν a ha)
      (QuasiFeffermanB.cutoff (criticalL2Representative a) ν) := by
    intro hb
    apply hsing
    apply regular3_of_mem_fourierClass ν hν a
    exact ⟨ha, (HighModes.boundedOn_iff_high ν hν a ha L hL _).mpr
      ((CoefficientCriterion.boundedOn_iff _ _ _).mpr hb)⟩
  by_contra hno
  apply hbad
  refine ⟨B, fun n => ?_⟩
  by_contra hc
  apply hno
  refine ⟨n, fun N hn => ?_⟩
  by_contra hall
  apply hc
  refine ⟨N, hn, fun t ht htH => le_of_not_gt ?_⟩
  exact fun hB => hall ⟨t, ht, htH, hB⟩

end
end ModifiedNSE.NativeCoverage
