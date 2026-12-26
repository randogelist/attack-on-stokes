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

end SteklovOdd
