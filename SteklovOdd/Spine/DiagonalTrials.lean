import Spine.EnergyPair
import Spine.MassPair

/-! Pairwise orthogonality turns finitely many basis estimates into a
uniform upper bound on the entire real coefficient sphere. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

variable {k : ℕ} {Γ : Set ℝ} {L : ℝ}

/-- The diagonal expansion only uses symmetry and linearity in one slot. -/
theorem pair_diagonal (B : TrigPoly → TrigPoly → ℝ)
    (u : Fin (k + 1) → TrigPoly) (c : Fin (k + 1) → ℝ)
    (hs : ∀ p v, B p v = B v p)
    (hl : ∀ v, B (∑ j, c j • u j) v = ∑ j, c j * B (u j) v)
    (ho : ∀ i j, i ≠ j → B (u i) (u j) = 0) :
    B (∑ j, c j • u j) (∑ j, c j • u j) = ∑ i, c i ^ 2 * B (u i) (u i) := by
  rw [hl]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [hs (u i), hl, Finset.sum_eq_single i, pow_two, mul_assoc]
  · intro j _ hji
    rw [ho j i hji, mul_zero]
  · exact fun hi => (hi (Finset.mem_univ _)).elim

/-- Sufficient finite data for one upper trial. -/
def OrthogonalTrial (Γ : Set ℝ) (u : Fin (k + 1) → TrigPoly) (L : ℝ) : Prop :=
  (∀ i j, i ≠ j → massPair Γ (u i) (u j) = 0) ∧
  (∀ i j, i ≠ j → energyPair (u i) (u j) = 0) ∧
  (∀ i, 0 < bdryL2 Γ (u i)) ∧
  ∀ i, dirichletEnergy (u i) ≤ L * bdryL2 Γ (u i)

/-- The off-diagonal entries vanish for both forms. A positive mass on each
basis element gives injectivity without a separate independence argument. -/
theorem OrthogonalTrial.toTrial {u : Fin (k + 1) → TrigPoly}
    (h : OrthogonalTrial Γ u L) (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hm : MeasurableSet Γ) :
    TrialInjective Γ u ∧ ∀ c : Fin (k + 1) → ℝ, c ≠ 0 → trialQuot Γ u c ≤ L := by
  obtain ⟨hb, he, hp, hl⟩ := h
  have hmass (c : Fin (k + 1) → ℝ) :
      bdryL2 Γ (∑ j, c j • u j) = ∑ i, c i ^ 2 * bdryL2 Γ (u i) := by
    simpa only [massPair_self] using
      pair_diagonal (massPair Γ) u c (massPair_comm Γ) (massPair_sum hΓ hm u c) hb
  have henergy (c : Fin (k + 1) → ℝ) :
      dirichletEnergy (∑ j, c j • u j) = ∑ i, c i ^ 2 * dirichletEnergy (u i) := by
    simpa only [energyPair_self] using
      pair_diagonal energyPair u c energyPair_comm (energyPair_sum u c) he
  have hinj : TrialInjective Γ u := by
    intro c hc
    rw [hmass]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
    exact Finset.sum_pos' (fun j _ => mul_nonneg (sq_nonneg _) (hp j).le)
      ⟨i, Finset.mem_univ _, mul_pos (sq_pos_of_ne_zero hi) (hp i)⟩
  refine ⟨hinj, ?_⟩
  intro c hc
  apply (div_le_iff₀ (hinj c hc)).mpr
  rw [henergy, hmass, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i _
  rw [mul_left_comm L]
  exact mul_le_mul_of_nonneg_left (hl i) (sq_nonneg _)

theorem measurableSet_symArcs (α : ℝ) (m : ℕ) : MeasurableSet (symArcs α m) := by
  have he : symArcs α m = Set.Ico (0 : ℝ) (2 * Real.pi) ∩
      ⋃ j : ℤ, {θ : ℝ | |θ - 2 * Real.pi * (j : ℝ) / (m : ℝ)| ≤ Real.pi * α / (m : ℝ)} := by
    ext x
    simp only [symArcs, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion]
  rw [he]
  refine measurableSet_Ico.inter (MeasurableSet.iUnion fun j => ?_)
  exact (isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const).measurableSet

/-- This package of pairwise tests suffices for the symmetric competitor,
including trigonometric truncations that only approach the limiting bound. -/
theorem symmetric_upper_trials {α : ℝ}
    (ho : ∀ ε : ℝ, 0 < ε → ∃ u : Fin (k + 1) → TrigPoly,
      OrthogonalTrial (symArcs α (k + 1)) u (L + ε)) :
    ∀ ε : ℝ, 0 < ε → ∃ u : Fin (k + 1) → TrigPoly,
      TrialInjective (symArcs α (k + 1)) u ∧
        ∀ c : Fin (k + 1) → ℝ, c ≠ 0 → trialQuot (symArcs α (k + 1)) u c ≤ L + ε := by
  intro ε hε
  obtain ⟨u, hu⟩ := ho ε hε
  exact ⟨u, hu.toTrial (fun _ hx => hx.1) (measurableSet_symArcs _ _)⟩

end SteklovOdd
