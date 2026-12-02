import Spine.Bridges.Prelude
import Spine.M02.HeatBudgetAdmission
import Spine.M07.ConditionalPackage

/-! # B13 · Heat-budget admission

Implementation brief: Spine/bridges/B13.md. Candidate source awaiting elaboration.
-/

namespace AttackOnStokes.Bridges.B13

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace BigOperators ENNReal

def conclusion {A X : Type*} [Add X] (a : A) (U w : X) (trace : X → A)
    (nativeOn : ℝ → X → Prop) (normSq D paid θ : ℝ → ℝ) (r T : ℝ) : Prop :=
  0 < r → 0 < T → D 0 ≤ r ^ 2 →
    (∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ normSq t ∧ normSq t ≤ D t ∧
      0 ≤ paid t ∧ D t + paid t ≤ D 0) →
    (∀ x ∈ Set.Icc (0 : ℝ) (r ^ 2), θ x = 1) →
    ((∀ t ∈ Set.Icc (0 : ℝ) T, θ (normSq t) = 1) → nativeOn T (U + w) ∧ trace (U + w) = a) →
    (∀ t ∈ Set.Icc (0 : ℝ) T, normSq t ≤ r ^ 2 ∧ θ (normSq t) = 1) ∧
    nativeOn T (U + w) ∧ trace (U + w) = a ∧
    (D 0 = r ^ 2 → ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < paid t → D t / r ^ 2 < 1)

/-- Closed admission includes the boundary. Payment at the specified time makes it strict. -/
theorem ofClosedBudget {A X : Type*} [Add X] (a : A) (U w : X) (trace : X → A)
    (nativeOn : ℝ → X → Prop) (normSq D paid θ : ℝ → ℝ) (r T : ℝ) :
    conclusion a U w trace nativeOn normSq D paid θ r T := by
  intro hr _ hinit hlaw hθ readout
  have inside (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
      normSq t ≤ r ^ 2 ∧ θ (normSq t) = 1 := by
    obtain ⟨hn, hd, hp, hb⟩ := hlaw t ht
    have bound : normSq t ≤ r ^ 2 := by linarith
    exact ⟨bound, hθ _ ⟨hn, bound⟩⟩
  obtain ⟨hnative, htrace⟩ := readout (fun t ht => (inside t ht).2)
  refine ⟨inside, hnative, htrace, ?_⟩
  intro heq t ht hpaid
  have hb := (hlaw t ht).2.2.2
  apply (div_lt_iff₀ (sq_pos_of_pos hr)).2
  linarith

end

end AttackOnStokes.Bridges.B13
