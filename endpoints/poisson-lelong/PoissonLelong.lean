import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Tactic.Linarith

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace PoissonLelong

/-!
Frozen endpoint: POISSON_LELONG_SPECTRAL_IDENTITY (PLSI).
This module is a conditional weak-distribution assembly, not a proof of
the analytic providers or of GRH. There are no new axiom declarations.
The test jets, evolution measure and zero-divisor measure are supplied
by the analytic provider. The README specifies their intended meaning.
-/

abbrev Plane := ℝ × ℝ

/-- Weak test data: value, b-derivative, |D_t|, and plane Laplacian. -/
structure WeakTest where
  value : Plane → ℝ
  db : Plane → ℝ
  absDt : Plane → ℝ
  laplacian : Plane → ℝ

def rightHalf : Set Plane := {p | 0 < p.1}

def SupportedRight (φ : WeakTest) : Prop :=
  ∀ p : Plane, p.1 ≤ 0 → φ.value p = 0

/-- Centered completion and the two positive measures of the identity. -/
structure Datum where
  F : ℂ → ℂ
  nu : ℝ → Measure ℝ
  divisor : Measure Plane
  isTest : WeakTest → Prop
  multiplicity : ℂ → ℕ

/-- Weak pairing with (∂_b + |D_t|)ν. -/
def weakEvolution (D : Datum) (φ : WeakTest) : ℝ :=
  ∫ b : ℝ, (∫ t : ℝ, -φ.db (b, t) + φ.absDt (b, t) ∂(D.nu b))

/-- Weak pairing with (2π)⁻¹ Δ log |F|. -/
def weakLelong (D : Datum) (φ : WeakTest) : ℝ :=
  (1 / (2 * Real.pi)) *
    (∫ p : Plane, Real.log ‖D.F (Complex.mk p.1 p.2)‖ * φ.laplacian p)

/-- Weak pairing with the positive zero-divisor measure. -/
def weakSource (D : Datum) (φ : WeakTest) : ℝ :=
  ∫ p : Plane, φ.value p ∂D.divisor

def offZero (D : Datum) : Set Plane :=
  {p | D.F (Complex.mk p.1 p.2) ≠ 0}

def RightSourceNull (D : Datum) : Prop :=
  D.divisor rightHalf = 0

def NoPositiveZero (D : Datum) : Prop :=
  ∀ z : ℂ, D.F z = 0 → z.re ≤ 0

def CriticalLine (D : Datum) : Prop :=
  ∀ z : ℂ, D.F z = 0 → z.re = 0

/-- The frozen identity, tested against every admissible test. -/
def PLSI (D : Datum) : Prop :=
  ∀ φ : WeakTest, D.isTest φ → weakEvolution D φ = weakLelong D φ

def SpectralConservation (D : Datum) : Prop :=
  ∀ φ : WeakTest, D.isTest φ → SupportedRight φ → weakEvolution D φ = 0

/--
Explicit external analytic obligations. In particular, evolution_pairing
is the weak Duhamel/Poisson source theorem, and lelong_pairing is the
one-variable Poincaré–Lelong theorem with the indicated normalization.
The tests and their jets must be the genuine smooth compactly supported
test system with the stated derivatives. Separation and integrability
are explicit obligations, not consequences of arbitrary test data.
-/
structure AnalyticProviders (D : Datum) : Prop where
  entire : Differentiable ℂ D.F
  nonzero : ∃ z : ℂ, D.F z ≠ 0
  inner_integrable : ∀ φ : WeakTest, D.isTest φ → ∀ b : ℝ,
    Integrable (fun t : ℝ => -φ.db (b, t) + φ.absDt (b, t)) (D.nu b)
  outer_integrable : ∀ φ : WeakTest, D.isTest φ →
    Integrable (fun b : ℝ =>
      ∫ t : ℝ, -φ.db (b, t) + φ.absDt (b, t) ∂(D.nu b))
  lelong_integrable : ∀ φ : WeakTest, D.isTest φ →
    Integrable (fun p : Plane =>
      Real.log ‖D.F (Complex.mk p.1 p.2)‖ * φ.laplacian p)
  source_integrable : ∀ φ : WeakTest, D.isTest φ →
    Integrable φ.value D.divisor
  evolution_pairing : ∀ φ : WeakTest, D.isTest φ →
    weakEvolution D φ = weakSource D φ
  lelong_pairing : ∀ φ : WeakTest, D.isTest φ →
    weakLelong D φ = weakSource D φ
  atom_multiplicity : ∀ z : ℂ,
    D.divisor ({(z.re, z.im)} : Set Plane) = (D.multiplicity z : ℝ≥0∞)
  multiplicity_exact : ∀ z : ℂ, D.F z = 0 ↔ 0 < D.multiplicity z
  atom_positive : ∀ z : ℂ, D.F z = 0 →
    0 < D.divisor ({(z.re, z.im)} : Set Plane)
  offzero_null : D.divisor (offZero D) = 0
  reflected_zero : ∀ z : ℂ, D.F z = 0 →
    D.F (Complex.mk (-z.re) z.im) = 0
  right_tests_separate :
    (∀ φ : WeakTest, D.isTest φ → SupportedRight φ →
      weakSource D φ = 0) → RightSourceNull D
  right_tests_vanish : RightSourceNull D →
    ∀ φ : WeakTest, D.isTest φ → SupportedRight φ → weakSource D φ = 0

/-- Combine the two independent source identities. -/
theorem POISSON_LELONG_SPECTRAL_IDENTITY
    (D : Datum) (P : AnalyticProviders D) : PLSI D := by
  intro φ ht
  exact (P.evolution_pairing φ ht).trans (P.lelong_pairing φ ht).symm

/-- Measure monotonicity and positive atoms exclude cancellation. -/
theorem rightSourceNull_iff_noPositiveZero
    (D : Datum) (P : AnalyticProviders D) :
    RightSourceNull D ↔ NoPositiveZero D := by
  constructor
  · intro hn z hz
    by_contra h
    have hpos : 0 < z.re := lt_of_not_ge h
    have hs : ({(z.re, z.im)} : Set Plane) ⊆ rightHalf := by
      intro p hp
      have he : p = (z.re, z.im) := Set.mem_singleton_iff.mp hp
      subst p
      exact hpos
    have hle : D.divisor ({(z.re, z.im)} : Set Plane) ≤ D.divisor rightHalf :=
      measure_mono hs
    change D.divisor rightHalf = 0 at hn
    rw [hn] at hle
    exact (not_lt_of_ge hle) (P.atom_positive z hz)
  · intro h
    have hs : rightHalf ⊆ offZero D := by
      intro p hp hzero
      have hle := h (Complex.mk p.1 p.2) hzero
      exact (not_lt_of_ge hle) hp
    change D.divisor rightHalf = 0
    have hle : D.divisor rightHalf ≤ D.divisor (offZero D) := measure_mono hs
    rw [P.offzero_null] at hle
    exact le_antisymm hle zero_le

/-- Reflection excludes the opposite half-plane, without assuming RH. -/
theorem noPositiveZero_iff_criticalLine
    (D : Datum) (P : AnalyticProviders D) :
    NoPositiveZero D ↔ CriticalLine D := by
  constructor
  · intro h z hz
    have hr : z.re ≤ 0 := h z hz
    have hl := h (Complex.mk (-z.re) z.im) (P.reflected_zero z hz)
    change -z.re ≤ 0 at hl
    exact le_antisymm hr (by linarith)
  · intro h z hz
    exact le_of_eq (h z hz)

/-- Positive source conservation is the exact RH obstruction. -/
theorem spectralConservation_iff_rightSourceNull
    (D : Datum) (P : AnalyticProviders D) :
    SpectralConservation D ↔ RightSourceNull D := by
  constructor
  · intro h
    apply P.right_tests_separate
    intro φ ht hs
    exact (P.evolution_pairing φ ht).symm.trans (h φ ht hs)
  · intro h φ ht hs
    exact (P.evolution_pairing φ ht).trans (P.right_tests_vanish h φ ht hs)

/-- Conditional endpoint equivalence, not an unconditional RH assertion. -/
theorem PLSI_SPECTRAL_CONSERVATION_IFF_CRITICAL_LINE
    (D : Datum) (P : AnalyticProviders D) :
    SpectralConservation D ↔ CriticalLine D :=
  (spectralConservation_iff_rightSourceNull D P).trans
    ((rightSourceNull_iff_noPositiveZero D P).trans
      (noPositiveZero_iff_criticalLine D P))

/-- Universal family form. -/
theorem PLSI_UNIVERSAL_CONSERVATION_IFF_CRITICAL_LINE
    {ι : Type} (D : ι → Datum) (P : ∀ i, AnalyticProviders (D i)) :
    (∀ i, SpectralConservation (D i)) ↔ (∀ i, CriticalLine (D i)) := by
  constructor
  · intro h i
    exact (PLSI_SPECTRAL_CONSERVATION_IFF_CRITICAL_LINE (D i) (P i)).mp (h i)
  · intro h i
    exact (PLSI_SPECTRAL_CONSERVATION_IFF_CRITICAL_LINE (D i) (P i)).mpr (h i)

/-- The literal primitive Dirichlet GRH proposition in the open critical strip. -/
def PrimitiveDirichletGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      DirichletCharacter.LFunction χ ρ = 0 → ρ.re = (1 : ℝ) / 2

def center (ρ : ℂ) : ℂ :=
  Complex.mk (ρ.re - (1 : ℝ) / 2) ρ.im

/--
Exact Dirichlet normalization adapter. Both directions of zero readout
are explicit. The analytic providers are not populated by this module.
-/
structure DirichletHarness {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) where
  data : Datum
  analytic : AnalyticProviders data
  zero_readout : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
    DirichletCharacter.LFunction χ ρ = 0 → data.F (center ρ) = 0
  no_extra_zeros : ∀ z : ℂ, data.F z = 0 →
    ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧
      DirichletCharacter.LFunction χ ρ = 0 ∧ z = center ρ

/-- Single-character conditional GRH implication. -/
theorem PLSI_TO_DIRICHLET_CRITICAL_LINE {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (H : DirichletHarness χ)
    (h : SpectralConservation H.data) :
    ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      DirichletCharacter.LFunction χ ρ = 0 → ρ.re = (1 : ℝ) / 2 := by
  intro ρ hlo hhi hz
  have hc := (PLSI_SPECTRAL_CONSERVATION_IFF_CRITICAL_LINE H.data H.analytic).mp h
    (center ρ) (H.zero_readout ρ hlo hhi hz)
  change ρ.re - (1 : ℝ) / 2 = 0 at hc
  linarith

/-- Reverse direction uses the exact no-extra-zeros normalization. -/
theorem dirichlet_critical_line_to_PLSI {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (H : DirichletHarness χ)
    (h : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      DirichletCharacter.LFunction χ ρ = 0 → ρ.re = (1 : ℝ) / 2) :
    SpectralConservation H.data := by
  apply (PLSI_SPECTRAL_CONSERVATION_IFF_CRITICAL_LINE H.data H.analytic).mpr
  intro z hz
  obtain ⟨ρ, hlo, hhi, hzero, he⟩ := H.no_extra_zeros z hz
  rw [he]
  change ρ.re - (1 : ℝ) / 2 = 0
  rw [h ρ hlo hhi hzero, sub_self]

/-- GRH equivalence for a supplied family of exact primitive adapters. -/
theorem PLSI_SPECTRAL_CONSERVATION_IFF_PRIMITIVE_DIRICHLET_GRH
    (H : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → DirichletHarness χ) :
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (hp : χ.IsPrimitive), SpectralConservation (H q χ hp).data) ↔
      PrimitiveDirichletGRH := by
  constructor
  · intro h q hq χ hp
    exact PLSI_TO_DIRICHLET_CRITICAL_LINE (H q χ hp) (h q χ hp)
  · intro h q hq χ hp
    exact dirichlet_critical_line_to_PLSI (H q χ hp) (h q χ hp)

end PoissonLelong
