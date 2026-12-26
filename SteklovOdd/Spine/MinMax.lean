import Spine.Statement
import Mathlib.Tactic.Linarith

/-!
Comparison lemmas for the literal infimum and supremum in the disk problem.
All witness and boundedness requirements are explicit.
-/

namespace SteklovOdd

open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

variable {k : ℕ} {Γ : Set ℝ} {L : ℝ}

/-- Injectivity into the boundary space, in the statement's coordinates. -/
def TrialInjective (Γ : Set ℝ) (u : Fin (k + 1) → TrigPoly) : Prop :=
  ∀ c : Fin (k + 1) → ℝ, c ≠ 0 →
    0 < bdryL2 Γ (∑ j : Fin (k + 1), c j • u j)

noncomputable def trialQuot (Γ : Set ℝ) (u : Fin (k + 1) → TrigPoly)
    (c : Fin (k + 1) → ℝ) : ℝ :=
  dirichletEnergy (∑ j : Fin (k + 1), c j • u j) /
    bdryL2 Γ (∑ j : Fin (k + 1), c j • u j)

def trialValues (Γ : Set ℝ) (u : Fin (k + 1) → TrigPoly) : Set ℝ :=
  {r | ∃ c : Fin (k + 1) → ℝ, c ≠ 0 ∧ r = trialQuot Γ u c}

def trialMaxima (k : ℕ) (Γ : Set ℝ) : Set ℝ :=
  {m | ∃ u : Fin (k + 1) → TrigPoly, TrialInjective Γ u ∧ m = rayleighMax k Γ u}

/-- The lower estimate needs a single good vector in every admissible tuple. -/
theorem steklovEig_lower
    (hne : ∃ u : Fin (k + 1) → TrigPoly, TrialInjective Γ u)
    (hbd : ∀ u : Fin (k + 1) → TrigPoly, TrialInjective Γ u →
      BddAbove (trialValues Γ u))
    (hw : ∀ u : Fin (k + 1) → TrigPoly, TrialInjective Γ u →
      ∃ c : Fin (k + 1) → ℝ, c ≠ 0 ∧ L ≤ trialQuot Γ u c) :
    L ≤ steklovEig k Γ := by
  change L ≤ sInf (trialMaxima k Γ)
  obtain ⟨v, hv⟩ := hne
  refine le_csInf ⟨rayleighMax k Γ v, v, hv, rfl⟩ ?_
  rintro m ⟨u, hu, rfl⟩
  obtain ⟨c, hc, hq⟩ := hw u hu
  change L ≤ sSup (trialValues Γ u)
  exact hq.trans (le_csSup (hbd u hu) ⟨c, hc, rfl⟩)

/-- An approximating tuple for each positive tolerance gives the upper estimate.
No minimizer in the class of finite trigonometric polynomials is assumed. -/
theorem steklovEig_upper
    (hbd : BddBelow (trialMaxima k Γ))
    (hw : ∀ ε : ℝ, 0 < ε → ∃ u : Fin (k + 1) → TrigPoly,
      TrialInjective Γ u ∧
        ∀ c : Fin (k + 1) → ℝ, c ≠ 0 → trialQuot Γ u c ≤ L + ε) :
    steklovEig k Γ ≤ L := by
  change sInf (trialMaxima k Γ) ≤ L
  by_contra hn
  have hlt : L < sInf (trialMaxima k Γ) := lt_of_not_ge hn
  let ε := (sInf (trialMaxima k Γ) - L) / 2
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨u, hu, hq⟩ := hw ε hε
  have hmin : sInf (trialMaxima k Γ) ≤ rayleighMax k Γ u :=
    csInf_le hbd ⟨u, hu, rfl⟩
  have hmax : rayleighMax k Γ u ≤ L + ε := by
    change sSup (trialValues Γ u) ≤ L + ε
    have hc : (fun _ : Fin (k + 1) => (1 : ℝ)) ≠ 0 := by
      intro h
      exact (one_ne_zero : (1 : ℝ) ≠ 0) (congrFun h 0)
    refine csSup_le ⟨trialQuot Γ u (fun _ => 1), (fun _ => 1), hc, rfl⟩ ?_
    rintro r ⟨c, hc', rfl⟩
    exact hq c hc'
  unfold ε at hmax
  linarith

end SteklovOdd
