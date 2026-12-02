import Mathlib.Tactic.Linarith
import Spine.Bridges.Prelude
import Spine.Bridges.M3_2

/-! # B10 · Globalization

Implementation brief: Spine/bridges/B10.md. Candidate source awaiting elaboration.
-/

namespace AttackOnStokes.Bridges.B10

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace BigOperators ENNReal

/-- A path carries velocity and pressure in the selected native gauge. -/
def conclusion {A V P : Type*} (nativeOn : ℝ → A → (ℝ → V × P) → Prop)
    (a : A) (T : ℕ → ℝ)
    (pair : ℕ → ℝ → V × P) (tailFrom : ℝ → (ℝ → V × P) → Prop) : Prop :=
  let regularEverywhere : (ℝ → V × P) → Prop := fun U => ∀ s : ℝ, 0 < s → nativeOn s a U
  (∀ s t U V, 0 < s → s ≤ t → nativeOn t a V → Set.EqOn U V (Set.Ico 0 s) → nativeOn s a U) →
  (∀ (δ t : ℝ) front tail U, nativeOn t a front → tailFrom δ tail →
    Set.EqOn U front (Set.Ico 0 t) → Set.EqOn U tail (Set.Ioi δ) → regularEverywhere U) →
  ((∀ n, 0 < T n ∧ nativeOn (T n) a (pair n)) →
    Filter.Tendsto T Filter.atTop Filter.atTop →
    (∀ i j, Set.EqOn (pair i) (pair j) (Set.Ico 0 (min (T i) (T j)))) →
    ∃ U, regularEverywhere U ∧ ∀ n, Set.EqOn U (pair n) (Set.Ico 0 (T n))) ∧
  (∀ δ η t front tail, 0 ≤ δ → δ < η → η < t → nativeOn t a front → tailFrom δ tail →
    Set.EqOn front tail (Set.Ioo δ t) →
    ∃ U, regularEverywhere U ∧ Set.EqOn U front (Set.Ico 0 t) ∧ Set.EqOn U tail (Set.Ioi δ))

/-- Choose a value from a covering horizon. Agreement on overlaps makes the choice immaterial. -/
theorem glueCofinal {Z : Type*} (T : ℕ → ℝ) (path : ℕ → ℝ → Z)
    (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
    (compatible : ∀ i j, Set.EqOn (path i) (path j) (Set.Ico 0 (min (T i) (T j)))) :
    ∃ U : ℝ → Z, (∀ n, Set.EqOn U (path n) (Set.Ico 0 (T n))) ∧
      ∀ V, (∀ n, Set.EqOn V (path n) (Set.Ico 0 (T n))) → Set.EqOn V U (Set.Ici 0) := by
  classical
  have cover (t : ℝ) : ∃ n, t < T n := by
    obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.1 hT (t + 1)).exists
    exact ⟨n, by linarith⟩
  let index := fun t => Classical.choose (cover t)
  have covers (t : ℝ) : t < T (index t) := Classical.choose_spec (cover t)
  let U := fun t => path (index t) t
  have agrees (n : ℕ) : Set.EqOn U (path n) (Set.Ico 0 (T n)) := by
    intro t ht
    exact compatible (index t) n ⟨ht.1, lt_min (covers t) ht.2⟩
  refine ⟨U, agrees, ?_⟩
  intro V hv t ht
  exact hv (index t) ⟨ht, covers t⟩

/-- Finite-horizon regularity transfers along restrictions of the assembled representative. -/
theorem nativeOnEveryHorizon {Z : Type*} (T : ℕ → ℝ) (path : ℕ → ℝ → Z)
    (nativeOn : ℝ → (ℝ → Z) → Prop) (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
    (front : ∀ n, nativeOn (T n) (path n))
    (compatible : ∀ i j, Set.EqOn (path i) (path j) (Set.Ico 0 (min (T i) (T j))))
    (restricts : ∀ s t U V, 0 < s → s ≤ t → nativeOn t V →
      Set.EqOn U V (Set.Ico 0 s) → nativeOn s U) :
    ∃ U, (∀ s : ℝ, 0 < s → nativeOn s U) ∧ ∀ n, Set.EqOn U (path n) (Set.Ico 0 (T n)) := by
  obtain ⟨U, hu, _⟩ := glueCofinal T path hT compatible
  refine ⟨U, ?_, hu⟩
  intro s hs
  obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.1 hT s).exists
  apply restricts s (T n) U (path n) hs hn (front n)
  intro t ht
  exact hu n ⟨ht.1, lt_of_lt_of_le ht.2 hn⟩

/-- The cut lies strictly inside the overlap, so the pair agrees even at the cut. -/
theorem spliceAtOverlap {Z : Type*} (front tail : ℝ → Z) {δ η T : ℝ}
    (hδη : δ < η) (hηT : η < T) (agree : Set.EqOn front tail (Set.Ioo δ T)) :
    ∃ U : ℝ → Z, Set.EqOn U front (Set.Ico 0 T) ∧ Set.EqOn U tail (Set.Ioi δ) := by
  let U := fun t : ℝ => if t < η then front t else tail t
  refine ⟨U, ?_, ?_⟩
  · intro t ht
    by_cases h : t < η
    · simp [U, h]
    · simpa [U, h] using (agree ⟨lt_of_lt_of_le hδη (le_of_not_gt h), ht.2⟩).symm
  · intro t ht
    by_cases h : t < η
    · simpa [U, h] using agree ⟨ht, h.trans hηT⟩
    · simp [U, h]

theorem ofLocality {A V P : Type*} (nativeOn : ℝ → A → (ℝ → V × P) → Prop)
    (a : A) (T : ℕ → ℝ) (pair : ℕ → ℝ → V × P) (tailFrom : ℝ → (ℝ → V × P) → Prop) :
    conclusion nativeOn a T pair tailFrom := by
  intro restricts locality
  constructor
  · intro front hT compatible
    exact nativeOnEveryHorizon T pair (fun t U => nativeOn t a U) hT
      (fun n => (front n).2) compatible restricts
  · intro δ η t front tail _ hδη hηt hfront htail agree
    obtain ⟨U, hf, ht⟩ := spliceAtOverlap front tail hδη hηt agree
    exact ⟨U, locality δ t front tail U hfront htail hf ht, hf, ht⟩

end

end AttackOnStokes.Bridges.B10
