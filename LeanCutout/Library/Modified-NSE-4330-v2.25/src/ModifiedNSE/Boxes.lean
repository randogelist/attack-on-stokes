import ModifiedNSE.Dynamics
import NSEABReduction

/-! Dyadic expanding boxes, evaluated with ordinary unit-torus Fourier modes.
The inter-domain analytic comparison is an explicit input. -/

set_option autoImplicit false

namespace ModifiedNSE.Boxes

noncomputable section
open scoped BigOperators
open MeasureTheory MethbokeAddon

/-- On the box of side L = 2^j, sample one fixed Euclidean transform and rescale
to the unit torus. The physical time window m+1 becomes (m+1)/L². The squared
Sobolev norm of order (d−1)/2 acquires exactly the factor L under this rescaling.
At fixed m and positive viscosity the omitted normalization √(m+1)/ν^(3/2)
is a positive constant independent of j. -/
def SampledBoundedBox {d : ℕ} (ν : ℝ) (aHat : (Fin d → ℝ) → Fin d → ℂ)
    (m j K : ℕ) : Prop :=
  let L := (2 : ℝ) ^ j
  let S := ((m : ℝ) + 1) / L ^ 2
  ∃ g : PeriodicGalerkinTower ν (sampledPeriodicCoeff L aHat),
    ∀ n : ℕ, ∃ N : ℕ, n ≤ N ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ S →
        spectralSquare (unitModes d N) (g.coeff N t) ≤ (K : ℝ) * L

/-- One common bound for arbitrarily large dyadic boxes at each horizon.
Within each fixed box the spatial cutoff goes to infinity first. -/
def SampledFourierFinite {d : ℕ} (ν : ℝ) (aHat : (Fin d → ℝ) → Fin d → ℂ) : Prop :=
  ∀ m : ℕ, NSEABReduction.CofinalBound (SampledBoundedBox ν aHat m)

/-- Componentwise Euclidean Fourier transform, with angular frequency ξ and
unnormalized physical volume. The native datum is a divergence-free Schwartz field. -/
def datumTransform (a : R3Ehrenfest.SmoothDatum) (ξ : Fin 3 → ℝ) (i : Fin 3) : ℂ :=
  ∫ x : SingularClosure.Vec,
    (((a.value x) i : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((∑ j : Fin 3, x j * ξ j : ℝ) : ℂ))

/-- Bounds may be enlarged and the first finitely many boxes discarded. The new
bound and starting box cannot depend on the varying dyadic index j. -/
def UniformBoxComparison (U V : ℕ → ℕ → Prop) : Prop :=
  ∀ K : ℕ, ∃ K' j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → U j K → V j K'

theorem cofinal_of_comparison {U V : ℕ → ℕ → Prop}
    (h : UniformBoxComparison U V) (hu : NSEABReduction.CofinalBound U) :
    NSEABReduction.CofinalBound V := by
  obtain ⟨K, hK⟩ := hu
  obtain ⟨K', j₀, htail⟩ := h K
  refine ⟨K', ?_⟩
  intro J
  obtain ⟨j, hj, hjU⟩ := hK (max J j₀)
  exact ⟨j, (le_max_left J j₀).trans hj, htail j ((le_max_right J j₀).trans hj) hjU⟩

/-- Quantitative analytic work to identify the periodized physical front with
its sampled Fourier–Galerkin peaks. The native condition involves both the
physical energy and the dissipation; its conversion is included in these bounds. -/
structure SamplingInputs (ν : ℝ) : Prop where
  toSpectral : ∀ (a : R3Ehrenfest.SmoothDatum) (m : ℕ),
    UniformBoxComparison (NSEABReduction.BoundedBox ν a m)
      (SampledBoundedBox ν (datumTransform a) m)
  toPhysical : ∀ (a : R3Ehrenfest.SmoothDatum) (m : ℕ),
    UniformBoxComparison (SampledBoundedBox ν (datumTransform a) m)
      (NSEABReduction.BoundedBox ν a m)

theorem global3_iff_sampledFourierFinite {ν : ℝ}
    (domains : NSEABReduction.ExpandingBoxCriterion ν) (sampling : SamplingInputs ν)
    (a : R3Ehrenfest.SmoothDatum) :
    (∃ (u : SingularClosure.Velocity) (p : SingularClosure.Pressure),
      R3Ehrenfest.GlobalSmoothNSE ν a u p) ↔ SampledFourierFinite ν (datumTransform a) := by
  constructor
  · intro ha m
    exact cofinal_of_comparison (sampling.toSpectral a m) ((domains a).mp ha m)
  · intro h
    apply (domains a).mpr
    intro m
    exact cofinal_of_comparison (sampling.toPhysical a m) (h m)

/-- The actual NSE-A contract becomes the countable sampled-box coverage
statement after the two specified analytic inputs are supplied. -/
theorem nseA_iff_sampledFourierCoverage {ν : ℝ}
    (domains : NSEABReduction.ExpandingBoxCriterion ν) (sampling : SamplingInputs ν) :
    R3Ehrenfest.NSE_A ν ↔
      ∀ a : R3Ehrenfest.SmoothDatum, SampledFourierFinite ν (datumTransform a) := by
  constructor
  · intro h a
    exact (global3_iff_sampledFourierFinite domains sampling a).mp (h a)
  · intro h a
    exact (global3_iff_sampledFourierFinite domains sampling a).mpr (h a)

end
end ModifiedNSE.Boxes
