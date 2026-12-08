import FRONTDOOR_SPECIALISATION_2.Endpoint_uncompiled
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! Exact KINGS target vocabulary; prepared source, not native-verified. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2

/-- All the generated coordinates, including the original real parameter. -/
def generatedFamily (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ) :
    Option DirichletLIndex → ℂ
  | none => (NumberTheory.Frontdoor.value b c.1 : ℂ)
  | some i => dirichletLSeries b σ c i

/-- The actual field generated over K, not the ambient complex field. -/
def generatedField (K : Type*) [Field K] [Algebra K ℂ]
    (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ) : IntermediateField K ℂ :=
  IntermediateField.adjoin K (Set.range (generatedFamily b σ c))

/-- The frozen main target keeps the entire parent theorem. -/
def KINGS_THEOREM_TARGET (K : Type*) [Field K] [Algebra K ℂ] [Countable K] : Prop :=
  ∀ b : ℕ, 2 ≤ b →
    NumberTheory.Frontdoor.Statement b ∧
    ∃ E : Set ℝ, E.Countable ∧ E ⊆ NumberTheory.Frontdoor.H b 1 ∧
      ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 →
        DirichletLSeriesSummable b σ ∧
        ∀ c : FrontdoorCode b σ,
          NumberTheory.Frontdoor.value b c.1 ∉ E →
            Algebra.trdeg K (↥(generatedField K b σ c)) = Cardinal.aleph0

/-- KX01 supply: full-range summability. Code transport and tail bounds
are supporting obligations in the KX01 index. -/
def FullRangeSummability : Prop :=
  ∀ (b : ℕ) (σ : ℝ), 2 ≤ b → 0 ≤ σ → σ ≤ 1 →
    DirichletLSeriesSummable b σ

/-- KX05 supply: one real exceptional set works throughout the nesting. -/
def UniformAlgebraicIndependence (K : Type*) [Field K] [Algebra K ℂ]
    [Countable K] : Prop :=
  ∀ b : ℕ, 2 ≤ b →
    ∃ E : Set ℝ, E.Countable ∧ E ⊆ NumberTheory.Frontdoor.H b 1 ∧
      ∀ (σ : ℝ), 0 ≤ σ → σ ≤ 1 → ∀ c : FrontdoorCode b σ,
        NumberTheory.Frontdoor.value b c.1 ∉ E →
          AlgebraicIndependent K (dirichletLSeries b σ c)

/-- KX06 supply: only the L-coordinates need be algebraically independent. -/
def TrdegTransfer (K : Type*) [Field K] [Algebra K ℂ] : Prop :=
  ∀ (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ),
    AlgebraicIndependent K (dirichletLSeries b σ c) →
      Algebra.trdeg K (↥(generatedField K b σ c)) = Cardinal.aleph0

end NumberTheory.FrontdoorSpecialisation2.Kings
