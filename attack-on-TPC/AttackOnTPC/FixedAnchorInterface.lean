import AttackOnTPC.ArithmeticCore
import LanglandsAssembly.AHVRPNTSharpCutoffDuality
import Mathlib.NumberTheory.LSeries.Dirichlet

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped Topology CompactlySupported BigOperators
open LanglandsAssembly.AHVRPNTSharpCutoff

namespace AttackOnTPC.FixedAnchor

/-! Exact shared fixed-anchor definitions, extracted without changing their
names or bodies. This interface deliberately imports no TPC finite-dual,
quarter-frontier, or fixed-anchor proof module. -/

def anchorKernel (t γ : ℝ) : ℝ := 1 / (1 + (t - γ)^2)

def anchorTest (M : ℕ) (t : ℝ) : C_c(ℝ, ℝ) :=
  ⟨⟨fun γ => compactCutoff (M : ℝ) γ * anchorKernel t γ,
    (compactCutoff (M : ℝ)).continuous.mul (by
      unfold anchorKernel
      apply continuous_const.div
      · fun_prop
      · intro γ
        positivity)⟩,
    (compactCutoff (M : ℝ)).hasCompactSupport.mul_right⟩

def criticalAnchor (χ : DirichletCharacter ℂ 1) (t : ℝ) : ℝ :=
  ∑' γ : ℝ, (multiplicity χ γ : ℝ) * anchorKernel t γ

/-- Classically follows from the actual zero-counting bound. Native
summability of the literal analytic multiplicity family is kept explicit. -/
def AnchorSummable (χ : DirichletCharacter ℂ 1) : Prop :=
  ∀ t : ℝ, Summable (fun γ : ℝ =>
    (multiplicity χ γ : ℝ) * anchorKernel t γ)

/-- Two ordered limits: X tends to infinity for each fixed test, then
the compact support expands. No simultaneous moving-test assertion. -/
structure OrderedAnchor (χ : DirichletCharacter ℂ 1) where
  inner : ℝ → ℕ → ℝ
  value : ℝ → ℝ
  inner_limit : ∀ t M, Tendsto
    (fun X : ℕ => primeStatistic χ X (anchorTest M t))
    atTop (𝓝 (inner t M))
  outer_limit : ∀ t, Tendsto (inner t) atTop (𝓝 (value t))

def frequency (n : ℕ) : ℝ := Real.log (n : ℝ)

/-- Rational Abel frequency kernel, extended at epsilon=0. -/
def abelKernel (ε u : ℝ) : ℝ :=
  if u = 0 then 1 else ε^2 / (ε^2 + u^2)

/-- Absolute coefficients of the actual von Mangoldt L-series at 3/2. -/
def anchorCoeff (n : ℕ) : ℝ :=
  ‖LSeries.term (fun m : ℕ => (ArithmeticFunction.vonMangoldt m : ℂ))
    (((3 : ℝ) / 2 : ℝ) : ℂ) n‖

def coefficientAbel (n : ℕ) (ε : ℝ) : ℝ :=
  ∑' m : ℕ, anchorCoeff m *
    (abelKernel ε (frequency m - frequency n) +
      abelKernel ε (frequency m + frequency n))

def anchorSignal (χ : DirichletCharacter ℂ 1) (R : ℝ → ℝ) (t : ℝ) : ℝ :=
  (completionCorrection χ (point 1 t) + (point 1 t - 1)⁻¹).re - R t

def spectralAbel (χ : DirichletCharacter ℂ 1) (R : ℝ → ℝ)
    (n : ℕ) (ε : ℝ) : ℝ :=
  ∫ t : ℝ, ε * Real.exp (-ε * |t|) * Real.cos (t * frequency n) *
    anchorSignal χ R t

/-- The outstanding fixed-anchor matching: classically derived on paper
from the critical-line Hadamard resolvent, the Euler log derivative,
and the elementary Abel cosine integral. It is not a consequence of
fixed-test reconstruction without the additional resolvent bridge. -/
def AnchorWindowIdentity (χ : DirichletCharacter ℂ 1) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε →
    spectralAbel χ (criticalAnchor χ) n ε = coefficientAbel n ε

def anchorScale (n : ℕ) : ℝ :=
  (n : ℝ) ^ (3 / 2 : ℝ) / frequency n

def normalizedReadout (χ : DirichletCharacter ℂ 1) (R : ℝ → ℝ)
    (n : ℕ) (ε : ℝ) : ℝ := anchorScale n * spectralAbel χ R n ε

/-- Pure spectral test of the limit, no moving dual error threshold. -/
def SpectralPrime (χ : DirichletCharacter ℂ 1) (R : ℝ → ℝ) (n : ℕ) : Prop :=
  ∃ r : ℝ, (1 / 2 : ℝ) < r ∧
    Tendsto (normalizedReadout χ R n) (𝓝[>] 0) (𝓝 r)

def CofinalSpectralPairs (χ : DirichletCharacter ℂ 1) (R : ℝ → ℝ) : Prop :=
  ∀ B : ℕ, ∃ n : ℕ, max B 2 ≤ n ∧ SpectralPrime χ R n ∧ SpectralPrime χ R (n + 2)

end AttackOnTPC.FixedAnchor
