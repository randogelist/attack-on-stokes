import ModifiedNSE.WindowComparison
import ModifiedNSE.Physical
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Physical Euclidean NSE and the continuous-frequency Fourier criterion.
The angular variable is ξ. Mathlib's L² Fourier transform takes cycles per
unit length, so its argument is ξ/(2π). A cutoff on Euclidean space keeps a
ball of continuous frequencies. Existence of a maximal smooth solution,
existence of the Friedrichs evolutions, and their analytic estimates are
explicit inputs. -/

set_option autoImplicit false

namespace ModifiedNSE.Euclidean
noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal NNReal BigOperators

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Field (d : ℕ) := Space d → Space d
abbrev Velocity (d : ℕ) := ℝ → Field d
abbrev Pressure (d : ℕ) := ℝ → Space d → ℝ
abbrev Spectrum (d : ℕ) := Space d → Fin d → ℂ

variable {d : ℕ}

def vectorComponent (v : Field d) (i : Fin d) (x : Space d) : ℂ :=
  (v x i : ℂ)

def FiniteSlice (v : Field d) : Prop :=
  ∀ i : Fin d, MemLp (vectorComponent v i) 2 volume

def angularFourier (v : Field d) (h : FiniteSlice v) : Spectrum d :=
  fun ξ i => (Lp.fourierTransformₗᵢ (Space d) ℂ ((h i).toLp (vectorComponent v i)))
    ((2 * Real.pi)⁻¹ • ξ)

def inverseVolumeFactor (d : ℕ) : ℝ := ((2 * Real.pi) ^ d)⁻¹

/-- The angular Fourier moment of order m, i.e. the squared homogeneous
Sobolev norm of order m/2. Divergent tails have value infinity. -/
def spectralMoment (m : ℕ) (c : Spectrum d) : ℝ≥0∞ :=
  ENNReal.ofReal (inverseVolumeFactor d) *
    ∫⁻ ξ : Space d, ENNReal.ofReal (‖ξ‖ ^ m) *
      ∑ i : Fin d, ENNReal.ofReal (‖c ξ i‖ ^ 2)

def spectralCharge (c : Spectrum d) : ℝ≥0∞ := spectralMoment (d - 1) c

def fieldMoment (m : ℕ) (v : Field d) : ℝ≥0∞ := by
  classical
  exact if h : FiniteSlice v then spectralMoment m (angularFourier v h) else ⊤

def fieldCharge (v : Field d) : ℝ≥0∞ := fieldMoment (d - 1) v

theorem fieldCharge_of_finite (v : Field d) (h : FiniteSlice v) :
    fieldCharge v = spectralCharge (angularFourier v h) := by
  classical
  simp [fieldCharge, fieldMoment, spectralCharge, h]

def basis (i : Fin d) : Space d := EuclideanSpace.single i (1 : ℝ)

def spatialDerivative (v : Field d) (i : Fin d) (x : Space d) : Space d :=
  fderiv ℝ v x (basis i)

def divergence (v : Field d) (x : Space d) : ℝ :=
  ∑ i : Fin d, spatialDerivative v i x i

def laplacian (v : Field d) (x : Space d) : Space d :=
  ∑ i : Fin d, fderiv ℝ (spatialDerivative v i) x (basis i)

def gradient (p : Space d → ℝ) (x : Space d) : Space d :=
  WithLp.toLp 2 (fun i : Fin d => fderiv ℝ p x (basis i))

def Active (τ : ℝ≥0∞) (t : ℝ) : Prop := 0 ≤ t ∧ ENNReal.ofReal t < τ

structure Datum (d : ℕ) where
  value : SchwartzMap (Space d) (Space d)
  divergence_free : ∀ x, divergence value x = 0

/-- Unforced, smooth finite-energy NSE in physical coordinates. The right
derivative at time zero is taken on the nonnegative half-line. -/
structure Evolution (ν : ℝ) (a : Datum d) (u : Velocity d) (p : Pressure d)
    (τ : ℝ≥0∞) : Prop where
  positive : 0 < τ
  velocity_smooth : ContDiffOn ℝ ∞ (fun z : ℝ × Space d => u z.1 z.2)
    {z | Active τ z.1}
  pressure_smooth : ContDiffOn ℝ ∞ (fun z : ℝ × Space d => p z.1 z.2)
    {z | Active τ z.1}
  initial : u 0 = a.value
  solenoidal : ∀ t, Active τ t → ∀ x, divergence (u t) x = 0
  equation : ∀ t, Active τ t → ∀ x : Space d,
    derivWithin (fun s : ℝ => u s x) (Ici 0) t +
        fderiv ℝ (u t) x (u t x) + gradient (p t) x = ν • laplacian (u t) x
  finite_slices : ∀ t, Active τ t → FiniteSlice (u t)
  sobolev_windows : ∀ m : ℕ, Physical.CompactWindowBounds (fun t => fieldMoment m (u t)) τ
  energy_bound : ∃ B : ℝ≥0, ∀ t, Active τ t →
    (∫⁻ x : Space d, ENNReal.ofReal (‖u t x‖ ^ 2)) ≤ (B : ℝ≥0∞)

theorem Evolution.charge_compact {ν : ℝ} {a : Datum d} {u : Velocity d}
    {p : Pressure d} {τ : ℝ≥0∞} (e : Evolution ν a u p τ) :
    Physical.CompactWindowBounds (fun t => fieldCharge (u t)) τ :=
  e.sobolev_windows (d - 1)

def Regular (ν : ℝ) (a : Datum d) : Prop :=
  ∃ (u : Velocity d) (p : Pressure d), Evolution ν a u p ⊤

structure MaximalFront (ν : ℝ) (a : Datum d) (u : Velocity d) (p : Pressure d)
    (τ : ℝ≥0∞) : Prop extends Evolution ν a u p τ where
  maximal : ∀ (σ : ℝ≥0∞) (v : Velocity d) (r : Pressure d), Evolution ν a v r σ → σ ≤ τ

theorem regular_iff_top {ν : ℝ} {a : Datum d} {u : Velocity d} {p : Pressure d}
    {τ : ℝ≥0∞} (front : MaximalFront ν a u p τ) : Regular ν a ↔ τ = ⊤ := by
  constructor
  · rintro ⟨v, r, hg⟩
    exact top_unique (front.maximal ⊤ v r hg)
  · rintro rfl
    exact ⟨u, p, front.toEvolution⟩

/-- The projection perpendicular to a nonzero Euclidean wave vector. The
single value at the origin has zero Lebesgue measure. -/
def leray (ξ : Space d) (z : Fin d → ℂ) (i : Fin d) : ℂ := by
  classical
  exact if ξ = 0 then 0 else z i - (ξ i : ℂ) * (∑ j : Fin d, (ξ j : ℂ) * z j) /
    ((‖ξ‖ ^ 2 : ℝ) : ℂ)

/-- Transport in divergence form. Solenoidality permits the derivative
multiplier to be taken at the output frequency ξ. -/
def transportIntegrand (c : Spectrum d) (ξ : Space d) (i : Fin d) (η : Space d) : ℂ :=
  Complex.I * (∑ j : Fin d, (ξ j : ℂ) * c η j) * c (ξ - η) i

def rhs (ν : ℝ) (c : Spectrum d) (ξ : Space d) (i : Fin d) : ℂ :=
  -((ν * ‖ξ‖ ^ 2 : ℝ) : ℂ) * c ξ i -
    leray ξ (fun j => (inverseVolumeFactor d : ℂ) *
      ∫ η : Space d, transportIntegrand c ξ j η) i

/-- The witnesses solve the projected equation inside each cutoff ball and
vanish outside. Integrability belongs to the contract of the convolution. -/
structure FriedrichsFamily (ν : ℝ) (a : Datum d) where
  coeff : ℕ → ℝ → Spectrum d
  datum_finite : FiniteSlice a.value
  finite : ∀ (N : ℕ) (t : ℝ), 0 ≤ t → ∀ i : Fin d, MemLp (fun ξ => coeff N t ξ i) 2 volume
  support : ∀ N : ℕ, ∀ᵐ ξ : Space d, (N : ℝ) < ‖ξ‖ → ∀ t, 0 ≤ t → ∀ i, coeff N t ξ i = 0
  reality : ∀ (N : ℕ) (t : ℝ), 0 ≤ t → ∀ᵐ ξ : Space d, ∀ i, coeff N t (-ξ) i = star (coeff N t ξ i)
  solenoidal : ∀ (N : ℕ) (t : ℝ), 0 ≤ t → ∀ᵐ ξ : Space d, (∑ j : Fin d, (ξ j : ℂ) * coeff N t ξ j) = 0
  initial : ∀ N : ℕ, ∀ᵐ ξ : Space d, ∀ i, coeff N 0 ξ i =
    if ‖ξ‖ ≤ (N : ℝ) then angularFourier a.value datum_finite ξ i else 0
  integrable_transport : ∀ (N : ℕ) (t : ℝ), 0 ≤ t → ∀ᵐ ξ : Space d, ∀ i,
    Integrable (transportIntegrand (coeff N t) ξ i)
  equation : ∀ N : ℕ, ∀ᵐ ξ : Space d, ‖ξ‖ ≤ (N : ℝ) → ∀ t, 0 ≤ t → ∀ i,
    HasDerivWithinAt (fun s : ℝ => coeff N s ξ i)
      (rhs ν (coeff N t) ξ i) (Ici 0) t

def cutoffCharge {ν : ℝ} {a : Datum d} (g : FriedrichsFamily ν a)
    (N : ℕ) (t : ℝ) : ℝ≥0∞ := spectralCharge (g.coeff N t)

def peakLimit {ν : ℝ} {a : Datum d} (g : FriedrichsFamily ν a) (H : ℝ) : ℝ≥0∞ :=
  WindowComparison.peakLimit (cutoffCharge g) H

def FourierFinite {ν : ℝ} {a : Datum d} (g : FriedrichsFamily ν a) : Prop :=
  ∀ n : ℕ, WindowComparison.normalizedPeak (cutoffCharge g) ν ((n : ℝ) + 1) < ⊤

theorem peak_lt_top_iff_before {ν : ℝ} {a : Datum d} (g : FriedrichsFamily ν a)
    {u : Velocity d} {τ : ℝ≥0∞}
    (w : WindowComparison.Inputs (cutoffCharge g) (fun t => fieldCharge (u t)) τ)
    (H : ℝ) (hH : 0 ≤ H) :
    peakLimit g H < ⊤ ↔ ENNReal.ofReal H < τ :=
  WindowComparison.peak_lt_top_iff_before w H hH

theorem regular_iff_fourierFinite {ν : ℝ} (hν : 0 < ν) {a : Datum d}
    {u : Velocity d} {p : Pressure d} {τ : ℝ≥0∞} (front : MaximalFront ν a u p τ)
    (g : FriedrichsFamily ν a)
    (w : WindowComparison.Inputs (cutoffCharge g) (fun t => fieldCharge (u t)) τ) :
    Regular ν a ↔ FourierFinite g :=
  (regular_iff_top front).trans (WindowComparison.normalized_finite_iff_global w hν).symm

def serrinDensity (v : Field d) : ℝ≥0∞ :=
  (eLpNorm v ((2 * d : ℕ) : ℝ≥0∞) volume) ^ 4

/-- The additional estimates for the physical problem: approximation of its
charge, the spatial Sobolev estimate, and the divergence
of the Serrin integral at a putative finite maximal time. -/
structure Estimates {ν : ℝ} {a : Datum d} (g : FriedrichsFamily ν a)
    (u : Velocity d) (τ : ℝ≥0∞) : Prop where
  upper : ∀ H : ℝ, 0 ≤ H → ENNReal.ofReal H < τ →
    ∀ᶠ N : ℕ in atTop, ∀ t ∈ Icc (0 : ℝ) H, cutoffCharge g N t ≤ fieldCharge (u t) + 1
  lower : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ →
    ∀ᶠ N : ℕ in atTop, fieldCharge (u t) ≤ cutoffCharge g N t + 1
  sobolev : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ →
    serrinDensity (u t) ≤ C * (fieldCharge (u t)) ^ 2
  serrin : τ < ⊤ → (∫⁻ t in Ico (0 : ℝ) τ.toReal, serrinDensity (u t)) = ⊤

theorem Estimates.comparison {ν : ℝ} {a : Datum d} {g : FriedrichsFamily ν a}
    {u : Velocity d} {p : Pressure d} {τ : ℝ≥0∞} (e : Estimates g u τ)
    (flow : Evolution ν a u p τ) :
    WindowComparison.Inputs (cutoffCharge g) (fun t => fieldCharge (u t)) τ := by
  obtain ⟨C, hC, hs⟩ := e.sobolev
  exact ⟨flow.charge_compact, e.upper, e.lower, Physical.barrier_of_serrin hC hs e.serrin⟩

theorem regular_iff_fourierFinite_of_estimates {ν : ℝ} (hν : 0 < ν) {a : Datum d}
    {u : Velocity d} {p : Pressure d} {τ : ℝ≥0∞} (front : MaximalFront ν a u p τ)
    (g : FriedrichsFamily ν a) (e : Estimates g u τ) :
    Regular ν a ↔ FourierFinite g :=
  regular_iff_fourierFinite hν front g (e.comparison front.toEvolution)

/-- Finite windows have the normalization √H / ν^(3/2). -/
theorem normalizedPeak_lt_top_iff_before {ν : ℝ} (hν : 0 < ν) {a : Datum d}
    {g : FriedrichsFamily ν a} {u : Velocity d} {p : Pressure d} {τ : ℝ≥0∞}
    (flow : Evolution ν a u p τ) (e : Estimates g u τ)
    {H : ℝ} (hH : 0 < H) :
    WindowComparison.normalizedPeak (cutoffCharge g) ν H < ⊤ ↔ ENNReal.ofReal H < τ :=
  WindowComparison.normalizedPeak_lt_top_iff_before (e.comparison flow) hν hH

end
end ModifiedNSE.Euclidean
