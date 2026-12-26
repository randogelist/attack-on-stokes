import Spine

/-! The exact goal and a conditional assembly of its two conclusions.
All three geometric estimates remain explicit inputs. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

def Target : Prop := OMA.S_disk_minimization_conjecture_odd_stecklov_neumann.Goal

def Admissible (α : ℝ) (Γ : Set ℝ) : Prop :=
  Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ MeasurableSet Γ ∧
    volume Γ = ENNReal.ofReal (2 * Real.pi * α)

/-- A common lower bound, a matching upper bound and equality rigidity suffice.
The two null-set differences are retained separately. -/
theorem target_of_estimates (L : ℕ → ℝ → ℝ)
    (hlower : ∀ k : ℕ, 3 ≤ k → Odd k → ∀ α : ℝ, 0 < α → α < 1 →
      ∀ Γ, Admissible α Γ → L k α ≤ steklovEig k Γ)
    (hupper : ∀ k : ℕ, 3 ≤ k → Odd k → ∀ α : ℝ, 0 < α → α < 1 →
      steklovEig k (symArcs α (k + 1)) ≤ L k α)
    (hrigid : ∀ k : ℕ, 3 ≤ k → Odd k → ∀ α : ℝ, 0 < α → α < 1 →
      ∀ Γ, Admissible α Γ → steklovEig k Γ = L k α →
        ∃ ϕ : ℝ, volume (Γ \ rotSet ϕ (symArcs α (k + 1))) = 0 ∧
          volume (rotSet ϕ (symArcs α (k + 1)) \ Γ) = 0) :
    Target := by
  intro k hk ho α hα hα' Γ hsub hmeas hvol
  have had : Admissible α Γ := ⟨hsub, hmeas, hvol⟩
  have hl := hlower k hk ho α hα hα' Γ had
  have hu := hupper k hk ho α hα hα'
  refine ⟨hu.trans hl, ?_⟩
  intro heq
  exact hrigid k hk ho α hα hα' Γ had (le_antisymm (heq.le.trans hu) hl)

/-- For a fixed odd index, this combines the moving-sector witness on Γ with
finite approximants on the symmetric arcs. At equality the common quotient
must attain π/q, the input needed for the geometric rigidity argument. -/
theorem comparison_of_moving_trials {k : ℕ} (hk : Odd k) {Γ : Set ℝ} {α : ℝ}
    {F : ℝ → ℝ} {q : ℝ} (hq : 0 < q)
    (hne : ∃ u : Fin (k + 1) → TrigPoly, TrialInjective Γ u)
    (hcont : ∀ u : Fin (k + 1) → TrigPoly, TrialInjective Γ u →
      ContinuousOn (trialQuot Γ u) (Metric.sphere 0 1))
    (hmove : ∀ u : Fin (k + 1) → TrigPoly, TrialInjective Γ u →
      ∃ A : ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ,
        ContinuousOn A (Set.Icc 0 q) ∧
        (∀ i j, A q i j = A 0 (finRotate (k + 1) i) j) ∧
        ∀ z ∈ Set.Icc (0 : ℝ) q, ∀ c : Fin (k + 1) → ℝ, c ≠ 0 →
          (∀ i, ∑ j, A z i j * c j = 0) →
          SectorEstimate (k + 1) Γ (∑ j, c j • u j) F q)
    (htrials : ∀ ε : ℝ, 0 < ε → ∃ u : Fin (k + 1) → TrigPoly,
      TrialInjective (symArcs α (k + 1)) u ∧
        ∀ c : Fin (k + 1) → ℝ, c ≠ 0 →
          trialQuot (symArcs α (k + 1)) u c ≤ Real.pi / q + ε) :
    steklovEig k (symArcs α (k + 1)) ≤ steklovEig k Γ ∧
      (steklovEig k Γ = steklovEig k (symArcs α (k + 1)) →
        steklovEig k Γ = Real.pi / q) := by
  have hl : Real.pi / q ≤ steklovEig k Γ :=
    lower_of_moving_sectors hk hq hne
      (fun u hu => trialValues_bdd_of_continuous u (hcont u hu)) hmove
  have hu : steklovEig k (symArcs α (k + 1)) ≤ Real.pi / q :=
    steklovEig_upper_of_trials htrials
  exact ⟨hu.trans hl, fun heq => le_antisymm (heq.le.trans hu) hl⟩

end SteklovOdd
