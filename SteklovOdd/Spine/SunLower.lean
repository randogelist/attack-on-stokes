import Spine.ModeTrial
import Spine.ProfileBounds
import Spine.IntervalWeights
import Mathlib.Algebra.BigOperators.Fin

/-! A single scalar constraint suffices on every two-dimensional trial. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

private theorem cancel_two_moments (m : Fin 2 → ℝ) :
    ∃ c : Fin 2 → ℝ, c ≠ 0 ∧ ∑ j, m j * c j = 0 := by
  by_cases hm : m 0 = 0
  · let c : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    refine ⟨c, ?_, ?_⟩
    · intro he
      exact (one_ne_zero : (1 : ℝ) ≠ 0) (congrFun he 0)
    · simp [Fin.sum_univ_two, c, hm]
  · let c : Fin 2 → ℝ := fun i => if i = 0 then m 1 else -m 0
    refine ⟨c, ?_, ?_⟩
    · intro he
      apply hm
      simpa [c] using congrFun he 1
    · rw [Fin.sum_univ_two]
      change m 0 * m 1 + m 1 * (-m 0) = 0
      ring

private theorem tail_integrable_all (α a b : ℝ) :
    IntervalIntegrable (tailWeight α) volume a b := by
  have hle (l r : ℝ) {x y : ℝ} (hxy : x ≤ y) :
      IntervalIntegrable (intervalWeight l r) volume x y := by
    have h : IntervalIntegrable (fun _ => (1 : ℝ)) volume x y :=
      intervalIntegrable_const
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le hxy] at h ⊢
    exact h.indicator measurableSet_Ioc
  rcases le_total a b with h | h
  · exact (hle 0 (Real.pi * α / 2) h).add (hle (Real.pi - Real.pi * α / 2) Real.pi h)
  · exact ((hle 0 (Real.pi * α / 2) h).add
      (hle (Real.pi - Real.pi * α / 2) Real.pi h)).symm

/-- Select a trial with centered cosine part by canceling one moment row.
The admissible upper trials also witness nonemptiness of the min-max family. -/
theorem symmetric_first_eq_of_tails {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    (h : ∀ p : TrigPoly,
      (∫ x in (0 : ℝ)..Real.pi, tailWeight α x * trigEval (p.1, 0) x) = 0 →
      bdryL2 (symArcs α 2) p ≤ oddCosRecip α * dirichletEnergy p) :
    steklovEig 1 (symArcs α 2) = oddCosInf α := by
  refine le_antisymm ?_ ?_
  · simpa only [Nat.cast_one, one_mul] using
      steklovEig_upper_oddCosInf (k := 1) (r := 1) ha one_pos rfl
  obtain ⟨v, hvi, _⟩ := symmetric_upper_trials
    (orthogonalTrials_of_oddCosInf (k := 1) (r := 1) ha one_pos rfl le_rfl) 1 one_pos
  have hsub : symArcs α 2 ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) := fun _ hx => hx.1
  refine steklovEig_lower ⟨v, hvi⟩ (trialValues_bdd hsub) ?_
  intro u hu
  let P : TrigPoly →ₗ[ℝ] TrigPoly :=
    (LinearMap.fst ℝ (ℕ →₀ ℝ) (ℕ →₀ ℝ)).prod 0
  let m (j : Fin 2) := ∫ x in (0 : ℝ)..Real.pi, tailWeight α x * trigEval (P (u j)) x
  obtain ⟨c, hc, hz⟩ := cancel_two_moments m
  refine ⟨c, hc, ?_⟩
  have hzero : (∫ x in (0 : ℝ)..Real.pi,
      tailWeight α x * trigEval (P (∑ j, c j • u j)) x) = 0 := by
    simp only [map_sum, map_smul]
    rw [trialMoment_sum (k := 1) (tail_integrable_all α) (fun j => P (u j)) c]
    exact hz
  have hmass := h (∑ j, c j • u j) hzero
  rw [oddCosRecip_interior ha, le_inv_mul_iff₀ (zero_lt_one.trans_le (one_le_oddCosInf ha))]
    at hmass
  exact (le_div_iff₀ (hu c hc)).mpr hmass

end SteklovOdd
