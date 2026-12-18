import PreLean.Spine.Arithmetic.GPFiniteGram
import SecondgenFdsp.BoundaryJetCoefficients
import Mathlib.Data.Matrix.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FDSP2–GP–HVR finite Gram pencil

This is a finite-truncation source layer. It reuses the GP feature and
weight definitions from the secondgen arithmetic package and the exact
FDSP2 boundary-coefficient adapter from SecondgenFdsp.

The Mangoldt-weighted Gram is kept distinct from the GP Gram. No
identification with the AHVRPNT zero-counting measure is asserted.

The source proves finite positive semidefiniteness and symmetry. Strict
positive definiteness is recorded as an on-paper eventual-truncation
derivation in the accompanying B-Tier ledger; it is not claimed here as
Lean-verified.
-/

noncomputable section

open scoped BigOperators

namespace Secondgen.FDSPGram

open NumberTheory.Frontdoor

/-- Re-expose the parent FDSP₂ boundary coefficient identity at the
finite Gram-pencil integration layer. This is a coefficient formula,
not a numerical-independence transfer. -/
theorem fdspBoundaryCoeff_formula
    (b : ℕ) (σ : ℝ) (c : ℕ → ℕ)
    (hb : 2 ≤ b) (hc : Admissible b σ c) (m l n : ℕ) :
    Secondgen.FDSP.boundaryCoeff b c m l n =
      if n = 0 then 0 else
        (-Complex.log (n : ℂ)) ^ m *
          (((l.factorial : ℂ) * (NumberTheory.Frontdoor.coeff b c l : ℂ)) /
            (((n : ℂ) ^ 2) ^ l)) :=
  Secondgen.FDSP.boundaryCoeff_eq b σ c hb hc m l n

/-- The von-Mangoldt weight at the GP support point indexed by n+1. -/
def mangoldtWeight (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt (n + 1)

theorem mangoldtWeight_nonneg (n : ℕ) : 0 ≤ mangoldtWeight n := by
  dsimp [mangoldtWeight]
  exact ArithmeticFunction.vonMangoldt_nonneg

/-- Finite Mangoldt-weighted Gram entry on the existing GP features. -/
def hvrGramFinite (N : ℕ) (α β : ℕ × ℕ) : ℝ :=
  ∑ n ∈ Finset.range N,
    Secondgen.GP.weight n * mangoldtWeight n *
      Secondgen.GP.feature α.1 α.2 n *
      Secondgen.GP.feature β.1 β.2 n

/-- Feature-map quadratic form for the finite HVR Gram truncation. -/
def hvrGramQuadratic (N : ℕ) (I : Finset (ℕ × ℕ))
    (c : ℕ × ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.range N,
    Secondgen.GP.weight n * mangoldtWeight n *
      (∑ α ∈ I, c α * Secondgen.GP.feature α.1 α.2 n) ^ 2

/-- Every finite HVR feature-map quadratic is nonnegative. -/
theorem hvrGramQuadratic_nonneg (N : ℕ) (I : Finset (ℕ × ℕ))
    (c : ℕ × ℕ → ℝ) :
    0 ≤ hvrGramQuadratic N I c := by
  unfold hvrGramQuadratic
  apply Finset.sum_nonneg
  intro n hn
  exact mul_nonneg
    (mul_nonneg (Secondgen.GP.weight_nonneg n) (mangoldtWeight_nonneg n))
    (sq_nonneg _)

/-- Every diagonal entry of the finite HVR Gram is nonnegative. -/
theorem hvrGramFinite_diag_nonneg (N : ℕ) (α : ℕ × ℕ) :
    0 ≤ hvrGramFinite N α α := by
  unfold hvrGramFinite
  apply Finset.sum_nonneg
  intro n hn
  have hw := Secondgen.GP.weight_nonneg n
  have hΛ := mangoldtWeight_nonneg n
  have hs : 0 ≤ (Secondgen.GP.feature α.1 α.2 n) ^ 2 := sq_nonneg _
  positivity

/-- The finite HVR Gram kernel is symmetric. -/
theorem hvrGramFinite_symm (N : ℕ) (α β : ℕ × ℕ) :
    hvrGramFinite N α β = hvrGramFinite N β α := by
  unfold hvrGramFinite
  apply Finset.sum_congr rfl
  intro n hn
  ring

/-- Entry of the finite GP/HVR generalized Gram pencil. -/
def gramPencilEntry (N : ℕ) (λ : ℝ) (α β : ℕ × ℕ) : ℝ :=
  hvrGramFinite N α β - λ * Secondgen.GP.gramFinite N α β

/-- The finite GP/HVR pencil entry is symmetric in its feature indices. -/
theorem gramPencilEntry_symm (N : ℕ) (λ : ℝ)
    (α β : ℕ × ℕ) :
    gramPencilEntry N λ α β = gramPencilEntry N λ β α := by
  simp [gramPencilEntry, hvrGramFinite_symm,
    Secondgen.GP.gramFinite_symm]

/-- Finite coordinate type for a selected GP/FDSP jet block. -/
abbrev CoordinateIndex (I : Finset (ℕ × ℕ)) :=
  {i : ℕ × ℕ // i ∈ I}

/-- Matrix form of the finite GP/HVR pencil on a selected coordinate block. -/
def gramPencilMatrix (N : ℕ) (I : Finset (ℕ × ℕ)) (λ : ℝ) :
    Matrix (CoordinateIndex I) (CoordinateIndex I) ℝ :=
  fun i j => gramPencilEntry N λ i.1 j.1

end Secondgen.FDSPGram
