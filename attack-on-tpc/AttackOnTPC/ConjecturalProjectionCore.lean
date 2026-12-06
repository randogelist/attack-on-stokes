import AttackOnTPC.ConjecturalClosureExtensions

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology
open AttackOnTPC.TraceReceiver
open AttackOnTPC.SignedMinorArc

namespace AttackOnTPC.ConjecturalClosure

/-!
Scalar lower approximants to the existing weighted twin correlation.
Pointwise capture fixes the arithmetic cutoff before selecting a projection
budget. The closure condition asks for an approximant that exceeds each
actual weighted prefix. It imposes no correlation growth rate.

A concrete Hilbert realization can supply the lower bound, capture, or error
limit separately. Every such assumption is explicit in the receiving theorems.
-/

def ProjectionLowerBound (A : ℕ → ℝ) (P : ℕ → ℕ → ℝ) : Prop :=
  ∀ N k : ℕ, P N k ≤ weightedCorrelation A N

def PointwiseProjectionCapture (A : ℕ → ℝ) (P : ℕ → ℕ → ℝ) : Prop :=
  ∀ N : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ k : ℕ, weightedCorrelation A N - ε < P N k

def FiniteExactProjectionCapture (A : ℕ → ℝ) (P : ℕ → ℕ → ℝ) : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, P N k = weightedCorrelation A N

def CofinalProjectionExcess (A : ℕ → ℝ) (P : ℕ → ℕ → ℝ) : Prop :=
  ∀ R : ℕ, ∃ N k : ℕ, prefixBound A R < P N k

def projectionError (A : ℕ → ℝ) (P : ℕ → ℕ → ℝ) (N k : ℕ) : ℝ :=
  weightedCorrelation A N - P N k

def ProjectionErrorTendsToZero (A : ℕ → ℝ) (P : ℕ → ℕ → ℝ) : Prop :=
  ∀ N : ℕ, Tendsto (projectionError A P N) atTop (𝓝 0)

theorem projectionError_nonneg (A : ℕ → ℝ) (P : ℕ → ℕ → ℝ)
    (hLower : ProjectionLowerBound A P) (N k : ℕ) :
    0 ≤ projectionError A P N k := by
  unfold projectionError
  exact sub_nonneg.mpr (hLower N k)

theorem PROJECTION_ERROR_DECOMPOSITION
    (A : ℕ → ℝ) (P : ℕ → ℕ → ℝ) (N k : ℕ) :
    weightedCorrelation A N = P N k + projectionError A P N k := by
  unfold projectionError
  ring

theorem WEIGHTED_EXHAUSTION_OF_PROJECTION_EXCESS
    (A : ℕ → ℝ) (P : ℕ → ℕ → ℝ)
    (hLower : ProjectionLowerBound A P) (hExcess : CofinalProjectionExcess A P) :
    WeightedTailExhaustion A := by
  intro R
  obtain ⟨N, k, hMargin⟩ := hExcess R
  exact ⟨N, hMargin.trans_le (hLower N k)⟩

/-- Choose a budget after fixing the cutoff and half of its positive
excess over the requested prefix. No simultaneous-cutoff limit is used. -/
theorem PROJECTION_EXCESS_OF_WEIGHTED_EXHAUSTION
    (A : ℕ → ℝ) (P : ℕ → ℕ → ℝ)
    (hCapture : PointwiseProjectionCapture A P)
    (hExhaustion : WeightedTailExhaustion A) : CofinalProjectionExcess A P := by
  intro R
  obtain ⟨N, hMargin⟩ := hExhaustion R
  have hGap : 0 < (weightedCorrelation A N - prefixBound A R) / 2 := by
    linarith
  obtain ⟨k, hk⟩ := hCapture N
    ((weightedCorrelation A N - prefixBound A R) / 2) hGap
  exact ⟨N, k, by linarith⟩

theorem WEIGHTED_EXHAUSTION_IFF_PROJECTION_EXCESS
    (A : ℕ → ℝ) (P : ℕ → ℕ → ℝ)
    (hLower : ProjectionLowerBound A P)
    (hCapture : PointwiseProjectionCapture A P) :
    WeightedTailExhaustion A ↔ CofinalProjectionExcess A P :=
  ⟨PROJECTION_EXCESS_OF_WEIGHTED_EXHAUSTION A P hCapture,
    WEIGHTED_EXHAUSTION_OF_PROJECTION_EXCESS A P hLower⟩

theorem TPC_OF_PROJECTION_EXCESS
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (P : ℕ → ℕ → ℝ)
    (hLower : ProjectionLowerBound A P) (hExcess : CofinalProjectionExcess A P) :
    TwinPrimeConjecture :=
  (TPC_IFF_WEIGHTED_TAIL_EXHAUSTION A hA).mpr
    (WEIGHTED_EXHAUSTION_OF_PROJECTION_EXCESS A P hLower hExcess)

theorem TPC_IFF_PROJECTION_EXCESS
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (P : ℕ → ℕ → ℝ)
    (hLower : ProjectionLowerBound A P)
    (hCapture : PointwiseProjectionCapture A P) :
    TwinPrimeConjecture ↔ CofinalProjectionExcess A P :=
  (TPC_IFF_WEIGHTED_TAIL_EXHAUSTION A hA).trans
    (WEIGHTED_EXHAUSTION_IFF_PROJECTION_EXCESS A P hLower hCapture)

theorem POINTWISE_CAPTURE_OF_FINITE_CAPTURE
    (A : ℕ → ℝ) (P : ℕ → ℕ → ℝ)
    (hFinite : FiniteExactProjectionCapture A P) : PointwiseProjectionCapture A P := by
  intro N ε hε
  obtain ⟨k, hk⟩ := hFinite N
  refine ⟨k, ?_⟩
  rw [hk]
  linarith

theorem TPC_IFF_PROJECTION_EXCESS_OF_FINITE_CAPTURE
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (P : ℕ → ℕ → ℝ)
    (hLower : ProjectionLowerBound A P)
    (hFinite : FiniteExactProjectionCapture A P) :
    TwinPrimeConjecture ↔ CofinalProjectionExcess A P :=
  TPC_IFF_PROJECTION_EXCESS A hA P hLower
    (POINTWISE_CAPTURE_OF_FINITE_CAPTURE A P hFinite)

theorem POINTWISE_CAPTURE_OF_ERROR_TENDSTO
    (A : ℕ → ℝ) (P : ℕ → ℕ → ℝ)
    (hError : ProjectionErrorTendsToZero A P) : PointwiseProjectionCapture A P := by
  intro N ε hε
  have hEventually : ∀ᶠ k : ℕ in atTop, projectionError A P N k < ε :=
    (tendsto_order.1 (hError N)).2 ε hε
  obtain ⟨k, hk⟩ := hEventually.exists
  refine ⟨k, ?_⟩
  unfold projectionError at hk
  linarith

theorem TPC_IFF_PROJECTION_EXCESS_OF_ERROR_TENDSTO
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (P : ℕ → ℕ → ℝ)
    (hLower : ProjectionLowerBound A P)
    (hError : ProjectionErrorTendsToZero A P) :
    TwinPrimeConjecture ↔ CofinalProjectionExcess A P :=
  TPC_IFF_PROJECTION_EXCESS A hA P hLower
    (POINTWISE_CAPTURE_OF_ERROR_TENDSTO A P hError)

theorem PROJECTION_LOWER_BOUND_OF_NONNEG_ERROR
    (A : ℕ → ℝ) (P E : ℕ → ℕ → ℝ)
    (hNonneg : ∀ N k : ℕ, 0 ≤ E N k)
    (hDecomposition : ∀ N k : ℕ, weightedCorrelation A N = P N k + E N k) :
    ProjectionLowerBound A P := by
  intro N k
  have hE := hNonneg N k
  have hC := hDecomposition N k
  linarith

theorem POINTWISE_CAPTURE_OF_ERROR_DECOMPOSITION
    (A : ℕ → ℝ) (P E : ℕ → ℕ → ℝ)
    (hDecomposition : ∀ N k : ℕ, weightedCorrelation A N = P N k + E N k)
    (hLimit : ∀ N : ℕ, Tendsto (E N) atTop (𝓝 0)) :
    PointwiseProjectionCapture A P := by
  intro N ε hε
  have hEventually : ∀ᶠ k : ℕ in atTop, E N k < ε :=
    (tendsto_order.1 (hLimit N)).2 ε hε
  obtain ⟨k, hk⟩ := hEventually.exists
  have hC := hDecomposition N k
  exact ⟨k, by linarith⟩

theorem TPC_IFF_PROJECTION_EXCESS_OF_ERROR_DECOMPOSITION
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (P E : ℕ → ℕ → ℝ)
    (hNonneg : ∀ N k : ℕ, 0 ≤ E N k)
    (hDecomposition : ∀ N k : ℕ, weightedCorrelation A N = P N k + E N k)
    (hLimit : ∀ N : ℕ, Tendsto (E N) atTop (𝓝 0)) :
    TwinPrimeConjecture ↔ CofinalProjectionExcess A P :=
  TPC_IFF_PROJECTION_EXCESS A hA P
    (PROJECTION_LOWER_BOUND_OF_NONNEG_ERROR A P E hNonneg hDecomposition)
    (POINTWISE_CAPTURE_OF_ERROR_DECOMPOSITION A P E hDecomposition hLimit)

/-- Both schedules are fixed functions of the requested prefix level. -/
def ScheduledProjectionExcess (A : ℕ → ℝ) (P : ℕ → ℕ → ℝ)
    (cutoff budget : ℕ → ℕ) : Prop :=
  ∀ R : ℕ, prefixBound A R < P (cutoff R) (budget R)

def ScheduledErrorCapture (A : ℕ → ℝ) (P : ℕ → ℕ → ℝ)
    (cutoff budget : ℕ → ℕ) : Prop :=
  ∀ R : ℕ, projectionError A P (cutoff R) (budget R) <
    weightedCorrelation A (cutoff R) - prefixBound A R

/-- Capture is measured against the actual positive prefix excess,
rather than against an unrelated absolute error tolerance. -/
theorem SCHEDULED_EXCESS_IFF_ERROR_CAPTURE
    (A : ℕ → ℝ) (P : ℕ → ℕ → ℝ) (cutoff budget : ℕ → ℕ) :
    ScheduledProjectionExcess A P cutoff budget ↔
      ScheduledErrorCapture A P cutoff budget := by
  constructor
  · intro h R
    have hR := h R
    unfold projectionError
    linarith
  · intro h R
    have hR := h R
    unfold projectionError at hR
    linarith

theorem PROJECTION_EXCESS_IFF_EXISTS_SCHEDULE
    (A : ℕ → ℝ) (P : ℕ → ℕ → ℝ) :
    CofinalProjectionExcess A P ↔
      ∃ cutoff budget : ℕ → ℕ, ScheduledProjectionExcess A P cutoff budget := by
  classical
  constructor
  · intro h
    unfold CofinalProjectionExcess at h
    choose cutoff budget hMargin using h
    exact ⟨cutoff, budget, hMargin⟩
  · rintro ⟨cutoff, budget, h⟩ R
    exact ⟨cutoff R, budget R, h R⟩

theorem TPC_OF_SCHEDULED_ERROR_CAPTURE
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (P : ℕ → ℕ → ℝ)
    (hLower : ProjectionLowerBound A P) (cutoff budget : ℕ → ℕ)
    (hCapture : ScheduledErrorCapture A P cutoff budget) : TwinPrimeConjecture := by
  have hSchedule : ScheduledProjectionExcess A P cutoff budget :=
    (SCHEDULED_EXCESS_IFF_ERROR_CAPTURE A P cutoff budget).mpr hCapture
  exact TPC_OF_PROJECTION_EXCESS A hA P hLower
    ((PROJECTION_EXCESS_IFF_EXISTS_SCHEDULE A P).mpr ⟨cutoff, budget, hSchedule⟩)

theorem TPC_IFF_EXISTS_CAPTURE_SCHEDULE
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (P : ℕ → ℕ → ℝ)
    (hLower : ProjectionLowerBound A P)
    (hCapture : PointwiseProjectionCapture A P) :
    TwinPrimeConjecture ↔
      ∃ cutoff budget : ℕ → ℕ, ScheduledErrorCapture A P cutoff budget := by
  constructor
  · intro hTPC
    obtain ⟨cutoff, budget, hSchedule⟩ :=
      (PROJECTION_EXCESS_IFF_EXISTS_SCHEDULE A P).mp
        ((TPC_IFF_PROJECTION_EXCESS A hA P hLower hCapture).mp hTPC)
    exact ⟨cutoff, budget,
      (SCHEDULED_EXCESS_IFF_ERROR_CAPTURE A P cutoff budget).mp hSchedule⟩
  · rintro ⟨cutoff, budget, hSchedule⟩
    exact TPC_OF_SCHEDULED_ERROR_CAPTURE A hA P hLower cutoff budget hSchedule

end AttackOnTPC.ConjecturalClosure
