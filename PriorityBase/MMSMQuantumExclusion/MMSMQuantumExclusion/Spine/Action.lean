import BTierLeanTreeMirror.QUANTUM_EXCLUSION.MMSMBridge
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
BX42. The time cut is implemented inside the nonnegative Lebesgue integral.
The physical continuation criterion remains a separate input.
-/

noncomputable section
open MeasureTheory Set BTierLeanTreeMirror
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open scoped ENNReal
set_option autoImplicit false

namespace MMSMQuantumExclusion

universe u

/-- The measured core, maximal lifetime and actual homogeneous Sobolev norm
must be supplied by the cell. The norm is sampled only before breakdown. -/
structure Evolution (D : Type u) where
  lifetime : D → ℝ≥0∞
  criticalNorm : D → ℝ → ℝ≥0∞

namespace Evolution

variable {D : Type u} (U : Evolution D)

/-- Index zero represents the closed physical window through time one. -/
def survives (n : ℕ) : Set D := {a | ((n + 1 : ℕ) : ℝ≥0∞) < U.lifetime a}

def regular : Set D := {a | U.lifetime a = ∞}

def active (n : ℕ) (a : D) (t : ℝ) : Prop :=
  0 ≤ t ∧ t < ((n + 1 : ℕ) : ℝ) ∧ ENNReal.ofReal t < U.lifetime a

/-- The velocity norm is the input at order (d-1)/2. No branch sets
the integral to infinity when the terminal time is finite. -/
def action (ν : MMSM.RealViscosity) : ActionProfile D := by
  classical
  exact fun n a => ((ENNReal.ofReal ν.val) ^ 3)⁻¹ *
    ∫⁻ t : ℝ, if U.active n a t then U.criticalNorm a t ^ 4 else 0

/-- BX29, equation (58), including a maximal endpoint exactly at n+1. -/
def Calibrated (ν : MMSM.RealViscosity) : Prop :=
  ∀ n a, U.action ν n a ≠ ∞ ↔ a ∈ U.survives n

theorem survives_antitone : Antitone U.survives := by
  intro m n hmn a ha
  have hc : ((m + 1 : ℕ) : ℝ≥0∞) ≤ ((n + 1 : ℕ) : ℝ≥0∞) :=
    Nat.cast_le.mpr (Nat.succ_le_succ hmn)
  exact lt_of_le_of_lt hc ha

theorem regular_iff_windows (a : D) :
    a ∈ U.regular ↔ ∀ n, a ∈ U.survives n := by
  change U.lifetime a = ∞ ↔ ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) < U.lifetime a
  constructor
  · intro h n
    rw [h]
    exact ENNReal.natCast_lt_top _
  · intro h
    by_contra hf
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hf
    have hc : (n : ℝ≥0∞) ≤ ((n + 1 : ℕ) : ℝ≥0∞) :=
      Nat.cast_le.mpr (Nat.le_succ n)
    exact (not_lt_of_ge (le_trans hc (h n).le)) hn

variable {ν : MMSM.RealViscosity}

theorem finite_eq (h : U.Calibrated ν) (n : ℕ) :
    finiteRegularity (U.action ν) n = U.survives n :=
  Set.ext (fun a => h n a)

theorem identify (h : U.Calibrated ν) :
    regularityDomain (U.action ν) = U.regular := by
  apply regularityDomain_eq_of_criterion
  intro a
  exact (forall_congr' (fun n => h n a)).trans (U.regular_iff_windows a).symm

theorem infinite_eq (h : U.Calibrated ν) (n : ℕ) :
    {a | U.action ν n a = ∞} = (U.survives n)ᶜ := by
  classical
  rw [← U.finite_eq h n]
  ext a
  simp only [mem_setOf_eq, mem_compl_iff, mem_finiteRegularity_iff, not_ne_iff]

variable [MeasurableSpace D] (μ : Measure D)

/-- The chart count and any mass hypothesis are absent from this identity. -/
theorem zero_iff_survival (h : U.Calibrated ν) :
    ZeroDefect μ (U.action ν) ↔ ∀ n, μ (U.survives n)ᶜ = 0 := by
  refine (zeroDefect_iff_horizon_null μ (U.action ν)).trans ?_
  apply forall_congr'
  intro n
  rw [U.infinite_eq h n]

theorem survival_full [IsProbabilityMeasure μ] (h : U.Calibrated ν)
    (hz : ZeroDefect μ (U.action ν)) (n : ℕ) (hm : MeasurableSet (U.survives n)) :
    μ (U.survives n) = 1 :=
  (NativeImports.Nativizer02.ProbabilityMass.prob_compl_eq_zero_iff hm).mp
    ((U.zero_iff_survival μ h).mp hz n)

end Evolution

/-- MM29 as a proposition, quantified over all registered cells. The law
has no viscosity, time or certificate argument. This is a hypothesis,
distinct from the project's theorem characterizing ZeroDefect. -/
def CX_quantum_exclusion (D : MMSM.Case → Type u) [∀ i, MeasurableSpace (D i)]
    (μ : ∀ i, Measure (D i))
    (U : ∀ i, MMSM.RealViscosity → Evolution (D i)) : Prop :=
  ∀ i ν, ZeroDefect (μ i) ((U i ν).action ν)

variable (D : MMSM.Case → Type u) [∀ i, MeasurableSpace (D i)]
  (μ : ∀ i, Measure (D i))
  (U : ∀ i, MMSM.RealViscosity → Evolution (D i))

theorem cx_iff_restriction :
    CX_quantum_exclusion D μ U ↔
      ∀ i ν, exclusionMeasure (μ i) ((U i ν).action ν) = 0 :=
  forall_congr' fun i => forall_congr' fun ν =>
    (exclusionMeasure_eq_zero_iff (μ i) ((U i ν).action ν)).symm

theorem cx_iff_windows (h : ∀ i ν, (U i ν).Calibrated ν) :
    CX_quantum_exclusion D μ U ↔ ∀ i ν n, (μ i) ((U i ν).survives n)ᶜ = 0 :=
  forall_congr' fun i => forall_congr' fun ν =>
    (U i ν).zero_iff_survival (μ i) (h i ν)

end MMSMQuantumExclusion
end
