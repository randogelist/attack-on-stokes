/-
Port of FormalConjecturesForMathlib/Analysis/Fourier/SpectralSets.lean
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0).
Source blob 5f2098d5aa4410777edbbc2d49b5b8671eec7835.
Only namespace, explicit imports, and proposition receivers are adapted.
The conjectural theorem is represented as a Prop, never admitted.
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace NowhereDenseSpectralNative

open Real Set Complex MeasureTheory
open scoped InnerProductSpace BigOperators ENNReal

noncomputable section

def translateSet {d : ℕ} (Ω : Set (Fin d → ℝ)) (t : Fin d → ℝ) :
    Set (Fin d → ℝ) :=
  {x | x - t ∈ Ω}

def exponentialCharacter {d : ℕ} (ξ x : Fin d → ℝ) : ℂ :=
  Complex.exp (2 * π * Complex.I * (∑ i, ξ i * x i))

theorem continuous_exponentialCharacter {d : ℕ} (ξ : Fin d → ℝ) :
    Continuous (exponentialCharacter ξ) := by
  unfold exponentialCharacter
  continuity

theorem norm_exponentialCharacter {d : ℕ} (ξ x : Fin d → ℝ) :
    ‖exponentialCharacter ξ x‖ = 1 := by
  unfold exponentialCharacter
  have h_simp :
      2 * π * Complex.I * (∑ i, ξ i * x i) =
        Complex.I * ((2 * π * ∑ i, ξ i * x i) : ℝ) := by
    simp
    ring
  rw [h_simp, Complex.norm_exp_I_mul_ofReal]

theorem exponentialCharacter_memLp {d : ℕ} {Ω : Set (Fin d → ℝ)}
    (hΩ_finite : volume Ω ≠ ⊤) (ξ : Fin d → ℝ) :
    MemLp (exponentialCharacter ξ) 2 (volume.restrict Ω) := by
  rw [MeasureTheory.memLp_two_iff_integrable_sq_norm
    (continuous_exponentialCharacter ξ).aestronglyMeasurable]
  simp_rw [norm_exponentialCharacter]
  change IntegrableOn (fun _ ↦ (1 : ℝ) ^ 2) Ω volume
  simpa using
    (MeasureTheory.integrableOn_const (μ := volume) (s := Ω) (C := (1 : ℝ)) hΩ_finite)

/-- Literal port of the public spectral-pair predicate. -/
def spectralPair {d : ℕ} (Ω Λ : Set (Fin d → ℝ)) : Prop :=
  NullMeasurableSet Ω volume ∧ 0 < volume Ω ∧
  ∃ hΩ_finite : volume Ω ≠ ⊤,
    let e : (Fin d → ℝ) → MeasureTheory.Lp ℂ 2 (volume.restrict Ω) := fun ξ ↦
      MeasureTheory.MemLp.toLp (exponentialCharacter ξ) (exponentialCharacter_memLp hΩ_finite ξ)
    (∀ ξ₁ ∈ Λ, ∀ ξ₂ ∈ Λ, ξ₁ ≠ ξ₂ → ⟪e ξ₁, e ξ₂⟫_ℂ = 0) ∧
    Submodule.topologicalClosure (Submodule.span ℂ (Set.range fun (ξ : Λ) ↦ e ξ.1)) = ⊤

def isSpectral {d : ℕ} (Ω : Set (Fin d → ℝ)) : Prop :=
  ∃ Λ : Set (Fin d → ℝ), spectralPair Ω Λ

/-- KLM Problem 7.1, exactly the public existential statement as a Prop. -/
def RemoteEndpoint : Prop :=
  ∃ d : ℕ, 2 ≤ d ∧
    ∃ Ω : Set (Fin d → ℝ), Bornology.IsBounded Ω ∧ MeasurableSet Ω ∧
      IsNowhereDense Ω ∧ 0 < volume Ω ∧ isSpectral Ω

/-- Same exact L² character representation, without the dense-span condition. -/
def orthogonalPair {d : ℕ} (Ω Λ : Set (Fin d → ℝ)) : Prop :=
  NullMeasurableSet Ω volume ∧ 0 < volume Ω ∧
    ∃ hΩ_finite : volume Ω ≠ ⊤,
      let e : (Fin d → ℝ) → MeasureTheory.Lp ℂ 2 (volume.restrict Ω) := fun ξ ↦
        MeasureTheory.MemLp.toLp (exponentialCharacter ξ) (exponentialCharacter_memLp hΩ_finite ξ)
      ∀ ξ₁ ∈ Λ, ∀ ξ₂ ∈ Λ, ξ₁ ≠ ξ₂ → ⟪e ξ₁, e ξ₂⟫_ℂ = 0

/-- R7 intermediate target. No proof of this proposition is asserted here. -/
def InfiniteOrthogonalityEndpoint : Prop :=
  ∃ d : ℕ, 2 ≤ d ∧
    ∃ Ω Λ : Set (Fin d → ℝ), Bornology.IsBounded Ω ∧ MeasurableSet Ω ∧
      IsNowhereDense Ω ∧ 0 < volume Ω ∧ Λ.Infinite ∧ orthogonalPair Ω Λ

theorem spectralPair_orthogonalPair {d : ℕ} {Ω Λ : Set (Fin d → ℝ)}
    (h : spectralPair Ω Λ) : orthogonalPair Ω Λ := by
  rcases h with ⟨hm, hp, hf, ho, _⟩
  exact ⟨hm, hp, hf, ho⟩

#check RemoteEndpoint
#check InfiniteOrthogonalityEndpoint
#print axioms RemoteEndpoint
#print axioms InfiniteOrthogonalityEndpoint
#print axioms spectralPair_orthogonalPair

end
end NowhereDenseSpectralNative
