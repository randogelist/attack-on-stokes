import MethbokeAddon.WeakFouriermanB.WeakFouriermanB
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The shared budget-to-cutoff argument for the torus and whole space.
The domain-specific Serrin estimate, continuation, and same-trajectory
gluing enter as hypotheses. -/

namespace PriorityBase.FouriermanExtension

open MeasureTheory
open scoped ENNReal

/-- An open time window restricts the time measure before integrating. -/
noncomputable def windowBudget (density : ℝ → ℝ≥0∞) (T : ℝ) : ℝ≥0∞ :=
  ∫⁻ t, density t ∂(volume.restrict (Set.Ioo 0 T))

/-- If the budget bounds the Serrin density up to the cutoff, a maximal
front cannot end at or before that cutoff. The inequality includes equality
of the lifetime and cutoff in the excluded case. -/
theorem cutoff_lt_lifetime
    (density majorant : ℝ → ℝ≥0∞) (lifetime cutoff : ℝ)
    (hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 lifetime)), density t ≤ majorant t)
    (hbudget : windowBudget majorant (min lifetime cutoff) < ∞)
    (hcontinuation : windowBudget density lifetime < ∞ → False) :
    cutoff < lifetime := by
  apply lt_of_not_ge
  intro h
  have hfinite : windowBudget majorant lifetime < ∞ := by
    simpa only [min_eq_left h] using hbudget
  apply hcontinuation
  exact lt_of_le_of_lt (lintegral_mono_ae hbound) hfinite

/-- For a finite front, the same-trajectory gluing theorem applies once the
front reaches beyond the QFB cutoff. -/
theorem global_of_budget
    (density majorant : ℝ → ℝ≥0∞) (lifetime cutoff : ℝ)
    (hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 lifetime)), density t ≤ majorant t)
    (hbudget : windowBudget majorant (min lifetime cutoff) < ∞)
    (hcontinuation : windowBudget density lifetime < ∞ → False)
    (Global : Prop) (hglue : cutoff < lifetime → Global) : Global :=
  hglue (cutoff_lt_lifetime density majorant lifetime cutoff hbound hbudget hcontinuation)

/-- The spatial Fourier-square density in dimension `d`. Use counting
measure on the nonzero lattice or Lebesgue measure on the whole space.
`amplitudeSq` is the squared norm of the Fourier coefficient or transform. -/
noncomputable def fourierSquareDensity {Frequency : Type*} [MeasurableSpace Frequency]
    (ρ : Measure Frequency) (d : ℕ) (radius : Frequency → ℝ)
    (amplitudeSq : ℝ → Frequency → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  (∫⁻ ξ, ENNReal.ofReal (radius ξ ^ (d - 1)) * amplitudeSq t ξ ∂ρ) ^ 2

/-- A finite Sobolev embedding constant transfers the Fourier budget to
the Serrin density on the full finite front if it ends by the cutoff. -/
theorem cutoff_lt_lifetime_of_fourier_budget
    {Frequency : Type*} [MeasurableSpace Frequency]
    (ρ : Measure Frequency) (d : ℕ) (radius : Frequency → ℝ)
    (amplitudeSq : ℝ → Frequency → ℝ≥0∞)
    (serrinDensity : ℝ → ℝ≥0∞) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (lifetime cutoff : ℝ)
    (hSobolev : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 lifetime)),
      serrinDensity t ≤ C * fourierSquareDensity ρ d radius amplitudeSq t)
    (hbudget : windowBudget (fourierSquareDensity ρ d radius amplitudeSq)
      (min lifetime cutoff) < ∞)
    (hcontinuation : windowBudget serrinDensity lifetime < ∞ → False) :
    cutoff < lifetime := by
  apply cutoff_lt_lifetime serrinDensity
    (fun t => C * fourierSquareDensity ρ d radius amplitudeSq t)
    lifetime cutoff hSobolev _ hcontinuation
  unfold windowBudget
  rw [lintegral_const_mul' C _ hC]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hC) hbudget

/-- A positive overlap can be chosen strictly after the cutoff, including
when the cutoff is zero. -/
theorem exists_positive_overlap {lifetime cutoff : ℝ}
    (hpos : 0 < lifetime) (hcutoff : cutoff < lifetime) :
    ∃ δ η : ℝ, 0 < δ ∧ cutoff < δ ∧ δ < η ∧ η < lifetime := by
  obtain ⟨δ, hδ, hδT⟩ := exists_between (max_lt hpos hcutoff)
  obtain ⟨η, hδη, hηT⟩ := exists_between hδT
  exact ⟨δ, η, (le_max_left 0 cutoff).trans_lt hδ,
    (le_max_right 0 cutoff).trans_lt hδ, hδη, hηT⟩

end PriorityBase.FouriermanExtension

namespace PriorityBase.FouriermanExtension

open MeasureTheory SingularClosure MethbokeAddon.WeakFouriermanB
open scoped ENNReal

local instance : MeasurableSpace FourierIndex := ⊤
local instance : MeasurableSingletonClass FourierIndex := ⟨fun _ => trivial⟩

/-- The three-dimensional counting-measure budget exactly recovers the
historical Fourier enstrophy budget, summing over modes and components. -/
theorem periodicThreeBudget_iff (c : ℝ → FourierCoeff) (T : ℝ) :
    windowBudget
      (fourierSquareDensity (Measure.count : Measure FourierIndex) 3
        (fun ki => Real.sqrt (galerkinFreqSq ki.1 : ℝ))
        (fun t ki => ENNReal.ofReal (Complex.normSq (c t ki.1 ki.2)))) T < ∞ ↔
      FourierBudgetFinite c T := by
  have hdensity (t : ℝ) :
      fourierSquareDensity (Measure.count : Measure FourierIndex) 3
        (fun ki => Real.sqrt (galerkinFreqSq ki.1 : ℝ))
        (fun t ki => ENNReal.ofReal (Complex.normSq (c t ki.1 ki.2))) t =
          ExtendedFourierEnstrophy (c t) ^ 2 := by
    unfold fourierSquareDensity ExtendedFourierEnstrophy
    rw [lintegral_count]
    congr 1
    apply tsum_congr
    intro ki
    have hk : (0 : ℝ) ≤ (galerkinFreqSq ki.1 : ℝ) := by
      exact_mod_cast galerkinFreqSq_nonneg ki.1
    change ENNReal.ofReal (Real.sqrt (galerkinFreqSq ki.1 : ℝ) ^ 2) *
        ENNReal.ofReal (Complex.normSq (c t ki.1 ki.2)) =
      ENNReal.ofReal ((galerkinFreqSq ki.1 : ℝ) * Complex.normSq (c t ki.1 ki.2))
    rw [Real.sq_sqrt hk, ENNReal.ofReal_mul hk]
  unfold windowBudget FourierBudgetFinite
  rw [show (fourierSquareDensity (Measure.count : Measure FourierIndex) 3
    (fun ki => Real.sqrt (galerkinFreqSq ki.1 : ℝ))
    (fun t ki => ENNReal.ofReal (Complex.normSq (c t ki.1 ki.2)))) =
      (fun t => ExtendedFourierEnstrophy (c t) ^ 2) from funext hdensity]

/-- The dimensional budget gives the full historical 3D periodic conclusion,
including equality of both velocity and normalized pressure on the front. -/
theorem periodicThree_global_of_dimensional_budget
    (ν : ℝ) (hν : 0 < ν) (a : Field) (ha : SmoothSigmaZero a)
    (u : Velocity) (p : Pressure) (Tmax : ℝ≥0∞)
    (H : MaximalClassicalFront ν a u p Tmax)
    (hbudget : windowBudget
      (fourierSquareDensity (Measure.count : Measure FourierIndex) 3
        (fun ki => Real.sqrt (galerkinFreqSq ki.1 : ℝ))
        (fun t ki => ENNReal.ofReal
          (Complex.normSq (datumFourierCoeff (u t) ki.1 ki.2))))
      (min Tmax (ENNReal.ofReal
        (QuasiFeffermanB.cutoff (criticalL2Representative a) ν))).toReal < ∞) :
    Tmax = ⊤ ∧ ∃ (U : Velocity) (P : Pressure), GlobalSmoothNSE ν a U P ∧
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tmax → U t = u t ∧ P t = p t := by
  apply Weak_Fourierman_B ν hν a ha u p Tmax H
  exact (periodicThreeBudget_iff _ _).mp hbudget

end PriorityBase.FouriermanExtension

#print axioms PriorityBase.FouriermanExtension.periodicThreeBudget_iff
#print axioms PriorityBase.FouriermanExtension.periodicThree_global_of_dimensional_budget
