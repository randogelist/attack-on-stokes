import ModifiedNSE.Physical
import ModifiedNSE.WindowComparison
import ModifiedNSE.CutoffBounds

/-! Classical periodic NSE and the physical and Galerkin Fourier criteria.
Periodicity is built into the domain. The solution lift is used only to
express smoothness in Euclidean coordinates. -/

set_option autoImplicit false

namespace ModifiedNSE.Periodic
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators ENNReal ContDiff
open Physical (Field Velocity)

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Torus (d : ℕ) := UnitAddTorus (Fin d)
abbrev Pressure (d : ℕ) := ℝ → Torus d → ℝ

def quotientPoint {d : ℕ} (x : Space d) : Torus d := fun i => (x i : AddCircle (1 : ℝ))

def coordinateDerivative {d : ℕ} (f : Torus d → ℝ) (i : Fin d) (x : Torus d) : ℝ :=
  deriv (fun r : ℝ => f (Function.update x i (x i + (r : AddCircle (1 : ℝ))))) 0

def divergence {d : ℕ} (v : Field d) (x : Torus d) : ℝ :=
  ∑ i, coordinateDerivative (fun y => v y i) i x

def Admissible {d : ℕ} (a : Field d) : Prop :=
  ContDiff ℝ ∞ (fun x : Space d => a (quotientPoint x)) ∧
    (∀ x, divergence a x = 0) ∧ (∫ x, a x) = 0

def EquationAt {d : ℕ} (ν : ℝ) (u : Velocity d) (p : Pressure d) (t : ℝ) : Prop :=
  ∀ (x : Torus d) (i : Fin d),
    derivWithin (fun r : ℝ => u r x i) (Ici 0) t +
      (∑ j, u t x j * coordinateDerivative (fun y => u t y i) j x) +
      coordinateDerivative (p t) i x =
      ν * ∑ j, coordinateDerivative (fun y =>
        coordinateDerivative (fun z => u t z i) j y) j x

structure ClassicalOn {d : ℕ} (ν : ℝ) (a : Field d) (u : Velocity d)
    (p : Pressure d) (T : ℝ) : Prop where
  initial : u 0 = a
  smooth_velocity : ContDiffOn ℝ ∞ (fun z : ℝ × Space d => u z.1 (quotientPoint z.2))
    (Ico 0 T ×ˢ (univ : Set (Space d)))
  smooth_pressure : ContDiffOn ℝ ∞ (fun z : ℝ × Space d => p z.1 (quotientPoint z.2))
    (Ico 0 T ×ˢ (univ : Set (Space d)))
  equation : ∀ t ∈ Ico 0 T, EquationAt ν u p t
  solenoidal : ∀ t ∈ Ico 0 T, ∀ x, divergence (u t) x = 0
  mean_zero : ∀ t ∈ Ico 0 T, (∫ x, u t x) = 0
  pressure_mean_zero : ∀ t ∈ Ico 0 T, (∫ x, p t x) = 0

def Regular {d : ℕ} (ν : ℝ) (a : Field d) : Prop :=
  ∃ (u : Velocity d) (p : Pressure d), ∀ T : ℝ, 0 < T → ClassicalOn ν a u p T

structure MaximalFront {d : ℕ} (ν : ℝ) (a : Field d) (u : Velocity d)
    (p : Pressure d) (τ : ℝ≥0∞) : Prop where
  positive : 0 < τ
  classical : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < τ → ClassicalOn ν a u p T
  maximal : ∀ (T : ℝ) (v : Velocity d) (r : Pressure d),
    0 < T → ClassicalOn ν a v r T → ENNReal.ofReal T ≤ τ

variable {d : ℕ} {ν : ℝ} {a : Field d} {u : Velocity d} {p : Pressure d} {τ : ℝ≥0∞}

theorem regular_iff_lifetime_top (f : MaximalFront ν a u p τ) : Regular ν a ↔ τ = ⊤ := by
  constructor
  · rintro ⟨v, r, h⟩
    by_contra hne
    have hp : 0 < τ.toReal + 1 := by positivity
    have hlarge := f.maximal (τ.toReal + 1) v r hp (h _ hp)
    have hgt : τ < ENNReal.ofReal (τ.toReal + 1) := by
      calc
        τ = ENNReal.ofReal τ.toReal := (ENNReal.ofReal_toReal hne).symm
        _ < _ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr (by linarith)
    exact (not_lt_of_ge hlarge) hgt
  · intro ht
    refine ⟨u, p, fun T hT => f.classical T hT ?_⟩
    rw [ht]
    exact ENNReal.ofReal_lt_top

def cutoffCharge {b : Coeff d} (g : PeriodicGalerkinTower ν b) (N : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (spectralSquare (unitModes d N) (g.coeff N t))

/-- Bounds compare the actual velocity and the actual projected ODE tower
from the same initial datum. They are imposed only at preterminal times. -/
structure Approximation (g : PeriodicGalerkinTower ν (Physical.coeff a))
    (u : Velocity d) (τ : ℝ≥0∞) : Prop where
  upper : ∀ H : ℝ, 0 ≤ H → ENNReal.ofReal H < τ →
    ∀ᶠ N : ℕ in Filter.atTop, ∀ t ∈ Icc (0 : ℝ) H,
      cutoffCharge g N t ≤ Physical.charge (u t) + 1
  lower : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ →
    ∀ᶠ N : ℕ in Filter.atTop, Physical.charge (u t) ≤ cutoffCharge g N t + 1

/-- These are preterminal Sobolev and continuation estimates on one front.
The fourth power corresponds to the Serrin pair (4, 2d). -/
structure Estimates (u : Velocity d) (τ : ℝ≥0∞) : Prop where
  compact : Physical.CompactWindowBounds (fun t => Physical.charge (u t)) τ
  sobolev : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ →
    Physical.serrinDensity (u t) ≤ C * (Physical.charge (u t)) ^ 2
  serrin : τ < ⊤ → (∫⁻ t in Ico 0 τ.toReal, Physical.serrinDensity (u t)) = ⊤

theorem Estimates.escapes (w : Estimates u τ) :
    Physical.ChargeEscapes (fun t => Physical.charge (u t)) τ := by
  obtain ⟨C, hC, h⟩ := w.sobolev
  exact Physical.barrier_of_serrin hC h w.serrin

theorem regular_iff_physicalFourierFinite (f : MaximalFront ν a u p τ)
    (w : Estimates u τ) :
    Regular ν a ↔ ∀ H : ℝ, 0 < H → Physical.peak u τ H < ⊤ :=
  (regular_iff_lifetime_top f).trans (Physical.all_windows_iff_global w.compact w.escapes).symm

theorem comparisonInputs (g : PeriodicGalerkinTower ν (Physical.coeff a))
    (w : Estimates u τ) (approx : Approximation g u τ) :
    WindowComparison.Inputs (cutoffCharge g) (fun t => Physical.charge (u t)) τ :=
  ⟨w.compact, approx.upper, approx.lower, w.escapes⟩

/-- The normalized ordinary Fourier peak detects the lifetime on a single window. -/
theorem peak_lt_top_iff_before (g : PeriodicGalerkinTower ν (Physical.coeff a))
    (w : Estimates u τ) (approx : Approximation g u τ) {H : ℝ} (hν : 0 < ν) (hH : 0 < H) :
    WindowComparison.normalizedPeak (cutoffCharge g) ν H < ⊤ ↔ ENNReal.ofReal H < τ :=
  WindowComparison.normalizedPeak_lt_top_iff_before (comparisonInputs g w approx) hν hH

/-- The normalized Galerkin test with ordinary integer lattice frequencies. -/
def FourierFinite {b : Coeff d} (g : PeriodicGalerkinTower ν b) : Prop :=
  ∀ n : ℕ, WindowComparison.normalizedPeak (cutoffCharge g) ν ((n : ℝ) + 1) < ⊤

theorem regular_iff_fourierFinite (hν : 0 < ν) (f : MaximalFront ν a u p τ)
    (g : PeriodicGalerkinTower ν (Physical.coeff a)) (w : Estimates u τ)
    (approx : Approximation g u τ) : Regular ν a ↔ FourierFinite g :=
  (regular_iff_lifetime_top f).trans
    (WindowComparison.normalized_finite_iff_global (comparisonInputs g w approx) hν).symm

end
end ModifiedNSE.Periodic
