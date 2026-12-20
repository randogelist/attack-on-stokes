import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.Model

/-!
# First finite Gram value and the penalty lower bound

At size one the interval of integration has length zero. This determines
the whole matrix and its minimum without a realization of the Hardy rows.
-/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge

theorem lag_one_zero : lag 1 0 = 1 := by
  simp [lag]

theorem finiteGramX_one (i j : Fin 1) : finiteGramX 1 i j = 1 := by
  change lag 1 ((i.val - j.val) + (j.val - i.val)) = 1
  rw [Subsingleton.elim i j, Nat.sub_self, Nat.zero_add, lag_one_zero]

private theorem sum_fin_one (f : Fin 1 → ℝ) : (∑ i, f i) = f 0 := by
  have hs : (Finset.univ : Finset (Fin 1)) = {0} := by
    apply Finset.ext
    intro i
    rw [Finset.mem_singleton]
    exact iff_of_true (Finset.mem_univ i) (Subsingleton.elim i 0)
  rw [hs, Finset.sum_singleton]

theorem gramForm_one (q : Fin 1 → ℝ) :
    gramForm (finiteGramX 1) q q = (q 0)^2 := by
  rw [gramForm, sum_fin_one, sum_fin_one, finiteGramX_one, one_mul, pow_two]

theorem trialValue_one (q : Fin 1 → ℝ) :
    trialValue Nat.one_pos q = 3 / 4 + 4 * (q 0 - 1 / 4)^2 := by
  change 1 - 2 * q 0 + gramForm (finiteGramX 1) q q +
    3 / ((1 : ℕ) : ℝ) * (∑ i, (q i)^2) = _
  rw [gramForm_one, sum_fin_one, Nat.cast_one, div_one]
  ring

theorem trialValue_one_quarter :
    trialValue Nat.one_pos (fun _ => 1 / 4) = 3 / 4 := by
  rw [trialValue_one]
  norm_num

theorem defect_one : defect 1 = 3 / 4 := by
  have hg (q : Fin 1 → ℝ) : (q 0)^2 ≤ gramForm (finiteGramX 1) q q :=
    (gramForm_one q).ge
  have hr : 0 < 3 / ((1 : ℕ) : ℝ) := by norm_num
  have hm := gram_optimizer (finiteGramX_symm 1) hg hr
  rw [defect, dif_pos Nat.one_pos]
  apply le_antisymm
  · exact (hm.2.1 (fun _ => 1 / 4)).trans_eq trialValue_one_quarter
  · have he : (3 : ℝ) / 4 = (3 / ((1 : ℕ) : ℝ)) / (1 + 3 / ((1 : ℕ) : ℝ)) := by
      norm_num
    exact he.trans_le hm.2.2.2.1

theorem gramOptimizer_one :
    gramOptimizer (finiteGramX 1) (3 / ((1 : ℕ) : ℝ)) 0 = (fun _ => 1 / 4) := by
  have hg (q : Fin 1 → ℝ) : (q 0)^2 ≤ gramForm (finiteGramX 1) q q :=
    (gramForm_one q).ge
  have hr : 0 < 3 / ((1 : ℕ) : ℝ) := by norm_num
  have hm := gram_optimizer (finiteGramX_symm 1) hg hr
  have hd := defect_one
  rw [defect, dif_pos Nat.one_pos] at hd
  exact (hm.2.2.1 (fun _ => 1 / 4) (trialValue_one_quarter.trans hd.symm)).symm

variable {N : ℕ} {hn : 0 < N} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {U V : Fin N → H}

/-- Only the rows at the size under consideration enter this estimate. -/
theorem Rows.defect_floor (h : Rows hn U V) :
    3 / ((N : ℝ) + 3) ≤ defect N := by
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hd := add_pos hn' h3
  have hr := add_pos zero_lt_one (div_pos h3 hn')
  calc
    3 / ((N : ℝ) + 3) = (3 / (N : ℝ)) / (1 + 3 / (N : ℝ)) := by
      apply (div_eq_div_iff hd.ne' hr.ne').mpr
      rw [mul_add (3 / (N : ℝ)) (N : ℝ) 3, div_mul_cancel₀ _ hn'.ne']
      ring
    _ ≤ defect N := h.interval.1

theorem Rows.defect_pos (h : Rows hn U V) : 0 < defect N := by
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  have h3 : (0 : ℝ) < 3 := by norm_num
  exact (div_pos h3 (add_pos hn' h3)).trans_le h.defect_floor

theorem Rows.trial_floor (h : Rows hn U V) (q : Fin N → ℝ) :
    3 / ((N : ℝ) + 3) ≤ trialValue hn q :=
  h.defect_floor.trans (h.defect_le_trial q)

end PrimeRadialHeatIsometry.PrincipalBridge

end
