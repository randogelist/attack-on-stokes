import ModifiedNSE.AllDimensions
import ModifiedNSE.Canonical

/-! A finite squared sum of the evolving, multiplier-weighted Fourier coefficients. -/

set_option autoImplicit false

namespace ModifiedNSE.CoefficientCriterion
noncomputable section
open SingularClosure MethbokeAddon.WeakFouriermanB
open scoped BigOperators ENNReal

variable {d : ℕ}

def weightedCoeff (v : Coeff d) (k : Mode d) (i : Fin d) : ℂ :=
  (Real.sqrt (frequencyWeight k) : ℂ) * v k i

theorem normSq_weightedCoeff (v : Coeff d) (k : Mode d) (i : Fin d) :
    Complex.normSq (weightedCoeff v k i) = frequencyWeight k * Complex.normSq (v k i) := by
  rw [weightedCoeff, Complex.normSq_mul, Complex.normSq_ofReal,
    ← pow_two (Real.sqrt (frequencyWeight k)), Real.sq_sqrt (frequencyWeight_nonneg k)]

/-- A single real bound works throughout the window along arbitrarily large cutoffs. -/
def BoundedOn (modes : ℕ → Finset (Mode d)) (c : Family d) (H : ℝ) : Prop :=
  ∃ B : ℝ, ∀ n : ℕ, ∃ N : ℕ, n ≤ N ∧ ∀ t : ℝ, 0 ≤ t → t ≤ H →
    (∑ k ∈ modes N, ∑ i : Fin d, Complex.normSq (weightedCoeff (c N t) k i)) ≤ B

theorem boundedOn_iff (modes : ℕ → Finset (Mode d)) (c : Family d) (H : ℝ) :
    BoundedOn modes c H ↔ CofinalPeakBound modes c H := by
  simp only [BoundedOn, CofinalPeakBound, spectralSquare, normSq_weightedCoeff]

/-- The periodic criterion for a datum with its maximal front, Galerkin tower,
Sobolev and continuation estimates, and preterminal approximation. -/
theorem regular_iff_bounded_coefficients {ν : ℝ} {a : AllDimensions.PeriodicDatum d}
    (p : AllDimensions.PeriodicInputs ν a) :
    Periodic.Regular ν a.val ↔
      ∀ h : ℕ, BoundedOn (unitModes d) p.tower.coeff ((h : ℝ) + 1) := by
  have each (H : ℝ) : BoundedOn (unitModes d) p.tower.coeff H ↔
      WindowComparison.peakLimit (Periodic.cutoffCharge p.tower) H < ⊤ :=
    (boundedOn_iff (unitModes d) p.tower.coeff H).trans
      (cofinalPeakBound_iff_liminf_lt_top (modes := unitModes d) (c := p.tower.coeff) H)
  have globalTest := WindowComparison.finite_iff_global
    (Periodic.comparisonInputs p.tower p.estimates p.approximation)
  constructor
  · intro hreg h
    exact (each _).mpr (globalTest.mpr ((Periodic.regular_iff_lifetime_top p.front).mp hreg) h)
  · intro hb
    exact (Periodic.regular_iff_lifetime_top p.front).mpr
      (globalTest.mp (fun h => (each _).mp (hb h)))

/-- In the native three-dimensional problem the single QFB window suffices. -/
theorem regular3_iff_bounded_coefficients (ν : ℝ) (hν : 0 < ν)
    (a : Field) (ha : SmoothSigmaZero a) (u : Velocity) (p : Pressure) (τ : ℝ≥0∞)
    (front : MaximalClassicalFront ν a u p τ)
    (approximation : SmoothWindowApproximation ν hν a ha u τ) :
    Native.Regular3 ν a ↔ BoundedOn cutoffModes (canonicalCoefficients ν hν a ha)
      (QuasiFeffermanB.cutoff (criticalL2Representative a) ν) :=
  (regular3_iff_canonicalQFBPeak ν hν a ha u p τ front approximation).trans
    (boundedOn_iff _ _ _).symm

end
end ModifiedNSE.CoefficientCriterion
