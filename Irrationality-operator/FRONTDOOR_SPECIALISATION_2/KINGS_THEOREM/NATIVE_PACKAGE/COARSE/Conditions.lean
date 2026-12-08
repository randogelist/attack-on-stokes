import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.NATIVE_PACKAGE.Core_uncompiled

/-! Coarse conditional construction. All unresolved mathematics is explicit.
No native work pass is claimed by this source. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2

/-- KX01: transport an admissible code to the full family. The existing
FullRangeSummability contract supplies the other KX01 component. -/
def CoarseCodeAdmission : Prop :=
  ∀ (b : ℕ) (σ : ℝ), 2 ≤ b → 0 ≤ σ → σ ≤ 1 →
    ∀ c : ℕ → ℕ, NumberTheory.Frontdoor.Admissible b σ c →
      NumberTheory.Frontdoor.Admissible b 1 c

/-- KX02–KX04: deliberately coarse algebraic-independence provider.
The detailed polynomial zero-fiber, derivative and asymptotic spine
will subsequently discharge this condition. It is not assumed as an axiom. -/
def CoarseFullCodeIndependence (K : Type*) [Field K] [Algebra K ℂ]
    [Countable K] : Prop :=
  ∀ b : ℕ, 2 ≤ b →
    ∃ B : Set (FrontdoorCode b 1), B.Countable ∧
      ∀ c : FrontdoorCode b 1, c ∉ B →
        AlgebraicIndependent K (dirichletLSeries b 1 c)

/-- KX07 parent input. The full original statement is preserved. -/
def CoarseParentFrontdoor : Prop :=
  ∀ b : ℕ, 2 ≤ b → NumberTheory.Frontdoor.Statement b

end NumberTheory.FrontdoorSpecialisation2.Kings
