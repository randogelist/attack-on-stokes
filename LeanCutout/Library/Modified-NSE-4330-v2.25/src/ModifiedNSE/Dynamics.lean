import ModifiedNSE.Fourier
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Period-one, dimension-parametric Fourier–Galerkin equations for unforced NSE. -/

namespace ModifiedNSE

noncomputable section
open scoped BigOperators ENNReal

/-- Orthogonal projection to the vectors perpendicular to a nonzero mode. -/
def lerayMode {d : ℕ} (k : Fin d → ℤ) (v : Fin d → ℂ) : Fin d → ℂ := by
  classical
  exact if k = 0 then 0 else fun i =>
    v i - (k i : ℂ) * (∑ j, (k j : ℂ) * v j) / (latticeSq k : ℂ)

/-- The transport coefficient on a state supported in unitModes d N. -/
def transportMode {d : ℕ} (N : ℕ) (v : Coeff d) (k : Fin d → ℤ)
    (i : Fin d) : ℂ :=
  ∑ p ∈ unitModes d N,
    (∑ j : Fin d, v p j * ((k j - p j : ℤ) : ℂ)) *
    ((2 * Real.pi : ℝ) : ℂ) * Complex.I * v (k - p) i

/-- The projected unforced vector field, evaluated at an active mode. -/
def periodicGalerkinRhs {d : ℕ} (ν : ℝ) (N : ℕ) (v : Coeff d)
    (k : Fin d → ℤ) (i : Fin d) : ℂ :=
  -((ν * (2 * Real.pi) ^ 2 * (latticeSq k : ℝ) : ℝ) : ℂ) * v k i -
    lerayMode k (transportMode N v k) i

/-- A witness supplies the actual ODE, initial coefficients and physical constraints. -/
structure PeriodicGalerkinTower {d : ℕ} (ν : ℝ) (a : Coeff d) where
  coeff : Family d
  support : ∀ (N : ℕ) (t : ℝ), 0 ≤ t → ∀ k : Fin d → ℤ,
    k ∉ unitModes d N → ∀ i : Fin d, coeff N t k i = 0
  reality : ∀ (N : ℕ) (t : ℝ), 0 ≤ t → ∀ (k : Fin d → ℤ) (i : Fin d),
    coeff N t (-k) i = star (coeff N t k i)
  solenoidal : ∀ (N : ℕ) (t : ℝ), 0 ≤ t → ∀ k : Fin d → ℤ,
    (∑ j : Fin d, (k j : ℂ) * coeff N t k j) = 0
  initial : ∀ (N : ℕ) (k : Fin d → ℤ) (i : Fin d),
    coeff N 0 k i = if k ∈ unitModes d N then a k i else 0
  equation : ∀ (N : ℕ) (t : ℝ), 0 ≤ t → ∀ k ∈ unitModes d N, ∀ i : Fin d,
    HasDerivWithinAt (fun s : ℝ => coeff N s k i)
      (periodicGalerkinRhs ν N (coeff N t) k i) (Set.Ici 0) t

/-- The finite-window predicate specialized to the ODE witness. -/
def PeriodicGalerkinTower.finiteCharge {d : ℕ} {ν : ℝ} {a : Coeff d}
    (g : PeriodicGalerkinTower ν a) : Prop :=
  FourierFinite (unitModes d) g.coeff

/-- The generic classification applied to this particular physical ODE family.
The hypotheses concern smooth-window approximation and the classical barrier. -/
theorem PeriodicGalerkinTower.finiteCharge_iff_global {d : ℕ} {ν : ℝ} {a : Coeff d}
    (g : PeriodicGalerkinTower ν a) {charge : ℝ → ℝ} {τ : ℝ≥0∞}
    (h : WindowInputs (unitModes d) g.coeff charge τ) :
    g.finiteCharge ↔ τ = ⊤ :=
  fourierFinite_iff_global h

/-- A concrete inhabitant at every dimension and viscosity. -/
def zeroPeriodicGalerkinTower (d : ℕ) (ν : ℝ) :
    PeriodicGalerkinTower ν (0 : Coeff d) where
  coeff := fun _ _ => 0
  support := by intros; rfl
  reality := by intros; simp
  solenoidal := by intros; simp
  initial := by intros; simp
  equation := by
    intro N t ht k hk i
    change HasDerivWithinAt (fun _ : ℝ => (0 : ℂ))
      (periodicGalerkinRhs ν N (0 : Coeff d) k i) (Set.Ici 0) t
    have hzero : periodicGalerkinRhs ν N (0 : Coeff d) k i = 0 := by
      by_cases hz : k = 0 <;> simp [periodicGalerkinRhs, lerayMode, transportMode, hz]
    rw [hzero]
    exact (hasDerivAt_const t (0 : ℂ)).hasDerivWithinAt

theorem zeroPeriodicGalerkinTower_finiteCharge (d : ℕ) (ν : ℝ) :
    (zeroPeriodicGalerkinTower d ν).finiteCharge :=
  zero_fourierFinite (unitModes d)

/-- Unit-torus coefficient after periodizing a Schwartz field in a box of side L
and rescaling by NSE similarity; the intended parameter range is L > 0.
The supplied function is its Euclidean Fourier transform in angular frequencies. -/
def sampledPeriodicCoeff {d : ℕ} (L : ℝ)
    (aHat : (Fin d → ℝ) → Fin d → ℂ) : Coeff d :=
  fun k i =>
    ((L / L ^ d : ℝ) : ℂ) * aHat (fun j => 2 * Real.pi * (k j : ℝ) / L) i

end
end ModifiedNSE
