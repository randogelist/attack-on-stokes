import Zeta7Spine.SeriesIsolation.Recovery_uncompiled
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# Parallel series-only strong conditional closure

All four research structures are copied from the original receiver, with only
the fixed real zeta value and moment-alias path transported. No original
module is overwritten. This new namespace has no compiler evidence.

# Self-contained ZETA7 Strong Conditional Closure

There are no global axioms in this module. Each RE input is an explicit
structure-valued theorem parameter. The final theorem is unconditional
relative to those parameters.

RE-01: weighted Kummer-Hankel finite-difference Smith control.
RE-02: transfer to the actual full harmonic pole-pencil denominator.
RE-03: exact cofinal aggregate recovery for the canonical denominator.
RE-04: positivity and arbitrary-slack analytic energy for the same family.
-/

set_option autoImplicit false
noncomputable section

open Polynomial

namespace Zeta7Spine.SeriesIsolation.Closure

def weightedMomentFiniteDifference (order step start : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (order + 1),
    (-1 : ℚ) ^ (order - i) *
      (Nat.choose order i : ℚ) *
        Zeta7Spine.AffineMomentDeterminant.monomialMoment
          (start + i * step)

structure Zeta7MomentFamily where
  dimension : ℕ → ℕ
  numerator : ℕ → ℚ[X]
  poles : (k : ℕ) → Fin (dimension k) → ℕ
  dimension_bound : ∀ k : ℕ, dimension k ≤ k

def actualNormalizedMoment (F : Zeta7MomentFamily) (k : ℕ) : ℚ[X] :=
  Zeta7Spine.SeriesIsolation.Moment.normalizedMoment
    (F.numerator k) (F.poles k)

def actualFullPencilDenominator (F : Zeta7MomentFamily) (k : ℕ) : ℕ :=
  Zeta7Spine.CanonicalNormalization.denominator
    (actualNormalizedMoment F k)

def actualFullPencilCost (F : Zeta7MomentFamily) (k p : ℕ) : ℕ :=
  (actualFullPencilDenominator F k).factorization p

/-- RE-01: weighted Kummer-Hankel finite-difference divisibility for
the actual degree-six-weighted Bernoulli moments on ordinary Kummer classes.
The denominator-unit premise is explicit; exceptional classes are accounted
for in the aggregate recovery input. -/
structure RE01_WeightedKummerSmith : Prop where
  finite_difference_divisibility :
    ∀ (p e r n : ℕ),
      Nat.Prime p → 7 < p → 1 ≤ e → 6 ≤ r →
      ¬ ((p - 1) ∣ (2 * n + 2)) →
      Nat.Coprime p
        (weightedMomentFiniteDifference
          r ((p - 1) * p ^ (e - 1)) n).den →
      p ^ (e * (r - 6)) ∣
        (weightedMomentFiniteDifference
          r ((p - 1) * p ^ (e - 1)) n).num.natAbs

/-- RE-02: transfer local weighted Smith bounds to the full actual
harmonic pole-pencil denominator. -/
structure RE02_FullPencilSmithTransfer
    (F : Zeta7MomentFamily) (kummerInput : RE01_WeightedKummerSmith) where
  localSmithBound : ℕ → ℕ → ℕ
  actual_full_pencil_cost :
    ∀ k p : ℕ,
      actualFullPencilCost F k p ≤ localSmithBound k p

/-- RE-03 data: the exact B11 recovery interface for the actual canonical
denominator. All filter, moving-prime and exceptional costs must be included
in this same cofinal defect. -/
structure RE03Data (F : Zeta7MomentFamily) where
  Lsmall Llarge q : ℕ → ℕ
  eta a e : ℕ → ℝ
  w : ℝ
  denominator_split :
    ∀ k : ℕ, actualFullPencilDenominator F k = Llarge k * Lsmall k
  nonnegative_w : 0 ≤ w
  strict_threshold : w < (25493 : ℝ) / 59940
  multiplier_bound :
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        a k ≤ (333 : ℝ) / 400 + ε
  vanishing_error :
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k → e k ≤ ε
  exact_readout :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      Real.log (Lsmall k : ℝ) / (k : ℝ) ^ (2 : ℕ) =
        a k * Zeta7Spine.RecoveryRateBudget.recoveryDefect q eta k + e k
  cofinal_recovery :
    ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
      0 ≤ Zeta7Spine.RecoveryRateBudget.recoveryDefect q eta k ∧
      Zeta7Spine.RecoveryRateBudget.recoveryDefect q eta k ≤ w

/-- RE-03 provider: a full-pencil Smith transfer plus its exact cofinal data. -/
structure RE03_AggregateProvider
    (F : Zeta7MomentFamily) (kummerInput : RE01_WeightedKummerSmith) where
  smith : RE02_FullPencilSmithTransfer F kummerInput
  data : RE03Data F

/-- RE-04: actual-zeta positivity and arbitrary-slack analytic energy
bound required by the current B11 receiver. -/
structure RE04_ActualAnalyticEnergy
    (F : Zeta7MomentFamily) (R : RE03Data F) : Prop where
  raw_positive :
    ∀ k : ℕ,
      0 < (Zeta7Spine.AffineMomentDeterminant.momentDeterminant
        (F.numerator k) (F.poles k)).eval₂
          (Rat.castHom ℝ) Zeta7Spine.SeriesIsolation.Value.value
  arbitrary_slack :
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        Real.log
          ((actualNormalizedMoment F k).eval₂
            (Rat.castHom ℝ) Zeta7Spine.SeriesIsolation.Value.value *
              (R.Llarge k : ℝ))
          ≤ -((25493 : ℝ) / 72000 - ε) * (k : ℝ) ^ (2 : ℕ)

/-- Strong Conditional Closure: the RE inputs are explicit parameters,
not global axioms. The proof composes directly with the existing B11 receiver. -/
theorem strongConditionalClosure
    (F : Zeta7MomentFamily)
    (kummerInput : RE01_WeightedKummerSmith)
    (aggregate : RE03_AggregateProvider F kummerInput)
    (analytic : RE04_ActualAnalyticEnergy F aggregate.data) :
    Irrational Zeta7Spine.SeriesIsolation.Value.value := by
  exact Zeta7Spine.SeriesIsolation.Recovery.series7_irrational_of_constructed_moment_recovery
    F.dimension F.numerator F.poles
    aggregate.data.Lsmall aggregate.data.Llarge aggregate.data.q
    aggregate.data.eta aggregate.data.a aggregate.data.e aggregate.data.w
    F.dimension_bound
    analytic.raw_positive
    aggregate.data.denominator_split
    analytic.arbitrary_slack
    aggregate.data.nonnegative_w
    aggregate.data.strict_threshold
    aggregate.data.multiplier_bound
    aggregate.data.vanishing_error
    aggregate.data.exact_readout
    aggregate.data.cofinal_recovery

end Zeta7Spine.SeriesIsolation.Closure
