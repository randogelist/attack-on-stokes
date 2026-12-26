import Spine.ConstantMode
import Spine.DiagonalTrials
import Spine.SeriesEnergy

/-! The first positive eigenvalue tested on a centered polynomial and a constant. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

/-- Use the two-dimensional trial spanned by the constant mode and the centered
trace. If the boundary mass vanishes the estimate follows from energy positivity. -/
theorem first_mul_mass_le {Γ : Set ℝ} (hsub : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hm : MeasurableSet Γ) (_hv : 0 < volume Γ) (p : TrigPoly)
    (hz : (∫ x in Γ, trigEval p x) = 0) :
    steklovEig 1 Γ * bdryL2 Γ p ≤ dirichletEnergy p := by
  rcases (mass_nonneg Γ p).eq_or_lt with hzero | hp
  · rw [← hzero, mul_zero]
    exact energy_nonneg p
  have hconst := mass_oneMode_pos hsub hp
  have hcross : massPair Γ oneMode p = 0 := by
    simpa only [massPair, eval_oneMode, one_mul] using hz
  let u : Fin (1 + 1) → TrigPoly := fun i => if i = 0 then oneMode else p
  have hoff (B : TrigPoly → TrigPoly → ℝ) (hs : ∀ a b, B a b = B b a)
      (hc : B oneMode p = 0) : ∀ i j, i ≠ j → B (u i) (u j) = 0 := by
    intro i j hij
    by_cases hi : i = 0
    · have hj : j ≠ 0 := fun h => hij (hi.trans h.symm)
      simpa only [u, if_pos hi, if_neg hj] using hc
    · have hj : j = 0 := by omega
      simpa only [u, if_neg hi, if_pos hj] using (hs p oneMode).trans hc
  apply (le_div_iff₀ hp).mp
  apply steklovEig_upper_of_trials
  intro ε hε
  have trial : OrthogonalTrial Γ u (dirichletEnergy p / bdryL2 Γ p + ε) := by
    refine ⟨hoff _ (massPair_comm Γ) hcross, hoff _ energyPair_comm (energyPair_oneMode p),
      ?_, ?_⟩
    · intro i
      by_cases hi : i = 0
      · simpa only [u, if_pos hi] using hconst
      · simpa only [u, if_neg hi] using hp
    · intro i
      by_cases hi : i = 0
      · simp only [u, if_pos hi, energy_oneMode]
        exact mul_nonneg (add_nonneg (div_nonneg (energy_nonneg p) hp.le) hε.le) hconst.le
      · simp only [u, if_neg hi]
        exact (div_le_iff₀ hp).mp (le_add_of_nonneg_right hε.le)
  exact ⟨u, trial.toTrial hsub hm⟩

/-- Realize a shifted half-period cosine sum in the full disk trial space.
The constant affects the trace and has zero Dirichlet cost. -/
theorem exists_half_trial (v : ℕ → ℝ) (N : ℕ) (d : ℝ) :
    ∃ p : TrigPoly, (∀ x, trigEval p x = halfSeries v N x - d) ∧
      dirichletEnergy p = 2 * halfCost v N := by
  refine ⟨seriesPoly v N (-d), ?_, seriesPoly_energy v N (-d)⟩
  intro x
  rw [seriesPoly_eval, add_comm, sub_eq_add_neg]

end SteklovOdd
