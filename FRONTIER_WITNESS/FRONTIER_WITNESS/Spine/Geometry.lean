import FRONTIER_WITNESS.Spine.Grid
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Ordered logarithmic cells give distinct dyadic nodes and an explicit
separation bound for the centered jet matrix. -/

noncomputable section
namespace FrontierWitness

private theorem cell_order {d : ℕ} [NeZero d] {ε : ℝ} {t : Fin d → ℝ}
    (hc : InCells ε t) (hε : ε ≤ 1 / (d : ℝ)) :
    StrictMono t ∧ ∀ j, 0 < t j ∧ t j ≤ 1 := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hright (j : Fin d) : t j ≤ ((j.val : ℝ) + 1) / d := by
    rw [add_div]
    exact (hc j).2.trans (add_le_add le_rfl hε)
  constructor
  · intro i j hij
    have hstep : (i.val : ℝ) + 1 ≤ j.val := by
      exact_mod_cast Nat.succ_le_of_lt (show i.val < j.val from hij)
    exact lt_of_le_of_lt ((hright i).trans (div_le_div_of_nonneg_right hstep hd.le)) (hc j).1
  · intro j
    have hlast : (j.val : ℝ) + 1 ≤ d := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    have hn : 0 ≤ (j.val : ℝ) / d := by positivity
    refine ⟨lt_of_le_of_lt hn (hc j).1, (hright j).trans ?_⟩
    rw [div_le_iff₀ hd, one_mul]
    exact hlast

/-- All placements in disjoint cells lie in the same dyadic interval. -/
theorem frame_locations {X ε : ℝ} {d : ℕ} [NeZero d] {r : Fin d → ℕ}
    (hX : 0 < X) (hr : ∀ i, 0 < r i)
    (hcell : InCells ε (fun j => coord X (r j))) (hε : ε ≤ 1 / (d : ℝ)) :
    StrictMono r ∧ ∀ j, X < (r j : ℝ) ∧ (r j : ℝ) ≤ 2 * X := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos (j : Fin d) : 0 < (r j : ℝ) / X :=
    div_pos (by exact_mod_cast hr j) hX
  obtain ⟨hm, hu⟩ := cell_order (t := fun j => coord X (r j)) hcell hε
  constructor
  · intro i j hij
    by_contra hn
    have hle : (r j : ℝ) ≤ r i := by exact_mod_cast (not_lt.mp hn)
    have hlog := Real.log_le_log (hpos j) (div_le_div_of_nonneg_right hle hX.le)
    exact (not_le_of_gt (hm hij)) (div_le_div_of_nonneg_right hlog htwo.le)
  · intro j
    have hz : 0 < coord X (r j) := (hu j).1
    have ho : coord X (r j) ≤ 1 := (hu j).2
    unfold coord at hz ho
    rw [lt_div_iff₀ htwo, zero_mul, Real.log_pos_iff (hpos j).le,
      lt_div_iff₀ hX, one_mul] at hz
    rw [div_le_iff₀ htwo, one_mul, Real.log_le_log_iff (hpos j) (by norm_num : (0 : ℝ) < 2),
      div_le_iff₀ hX] at ho
    exact ⟨hz, ho⟩

def offsets {d : ℕ} (X : ℝ) (r : Fin d → ℕ) (j : Fin d) : ℝ :=
  Real.log ((r j : ℝ) / X)

/-- At dimension 16, an error of one part in 16384 still guarantees
a natural-log gap of at least 1/24 for every index increment. -/
theorem jet_spacing {X : ℝ} {r : Fin 16 → ℕ}
    (hc : InCells (1/16384) (fun j => coord X (r j))) :
    (∀ j, 0 ≤ offsets X r j) ∧ (∀ j, offsets X r j ≤ Real.log 2) ∧
    (∀ i j : Fin 16, i < j → ((j.val : ℝ) - i.val)/24 ≤ offsets X r j - offsets X r i) := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlow : (69 : ℝ)/100 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hoff (j : Fin 16) : coord X (r j) * Real.log 2 = offsets X r j :=
    div_mul_cancel₀ _ htwo.ne'
  obtain ⟨hm, hu⟩ := cell_order (d := 16) (t := fun j => coord X (r j)) hc (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro j
    rw [← hoff j]
    exact mul_nonneg (hu j).1.le htwo.le
  · intro j
    rw [← hoff j]
    exact mul_le_of_le_one_left htwo.le (hu j).2
  · intro i j hij
    have hi : coord X (r i) ≤ (i.val : ℝ) / 16 + 1/16384 := by
      simpa only [Nat.cast_ofNat] using (hc i).2
    have hj : (j.val : ℝ) / 16 < coord X (r j) := by
      simpa only [Nat.cast_ofNat] using (hc j).1
    have hstep : (i.val : ℝ) + 1 ≤ j.val := by
      exact_mod_cast Nat.succ_le_of_lt (show i.val < j.val from hij)
    calc
      _ ≤ (coord X (r j) - coord X (r i)) * (69/100) := by linarith only [hi, hj, hstep]
      _ ≤ (coord X (r j) - coord X (r i)) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr (hm hij).le)
      _ = _ := by rw [sub_mul, hoff j, hoff i]

end FrontierWitness
end
