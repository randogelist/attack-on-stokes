import RHRed.MeanPair
import New.Endgame.LongForms

/-!
The scalar estimates adapt New/Main.lean and New/Endgame/LongForms.lean
from the compact GRH proof by Levent Alpöge with Claude, copyright 2026
Anthropic, PBC. See the compact project's NOTICE and LICENSE (Apache 2.0).
-/

namespace RHRed.Twist

open Real Data Finset

variable {P : Parameters} (D : Data P)

noncomputable def width : ℝ := D.mainHeight - D.m * D.remainder + D.logB * D.budget
noncomputable def cost : ℝ := 5 * D.rowDim * log (1 + D.b ^ 2) * D.budget
noncomputable def cap (k : ℕ) : ℝ :=
  D.logB ^ k * D.budget - D.logB * D.budget - 4 * D.x ^ 99 -
    10 * log (1 + D.b ^ 2) * D.budget

/-- Only use the rank of one family supplied by the upper bound. -/
noncomputable def selected : ℕ := D.exists_family_covolumeSq_le.choose

def Required (k : ℕ) : Prop :=
  Paired D (selected D * width D + 2 * cost D + D.rowDim * D.b)
    (2 * D.rowDim * (cap D k - D.b - D.mainHeight))

def Supply (k : ℕ) : Prop := ∀ {P : Parameters} (D : Data P), Required D k

set_option maxHeartbeats 0 in
theorem star {k : ℕ} (H : Required D k) :
    D.m * D.remainder ≤ D.logB ^ k * D.budget := by
  obtain ⟨y, i, big, _, _⟩ := D.exists_family_covolumeSq_le.choose_spec
  unfold Required at H
  have formula := nonneg D H
  unfold selected width cost at formula
  have d0 : (0 : ℝ) < D.rowDim := mod_cast D.finrank_rows_ne_zero.pos
  set n := D.exists_family_covolumeSq_le.choose at *
  set d := (D.rowDim : ℝ)
  set L := D.logB * D.budget
  set h := D.mainHeight - D.m * D.remainder + L with def_h
  have crude : -h ≤ D.b ^ 2 * D.x ^ 99 := by
    grw [def_h, ← abs_mainHeight_add_remainder_le, ← neg_le_abs, ← le_abs_self,
      ← (HasLogBound.pos D : 0 < L)]
    simp
  have lower : d * (D.mainHeight - cap D k) ≤
      n * h + 2 * (5 * d * log (1 + D.b ^ 2) * D.budget) := by
    linarith only [formula]
  have both : d * (D.mainHeight - cap D k) ≤ d * (D.mainHeight - D.m * D.remainder + L + 4 *
    D.x ^ 99 + 10 * log (1 + D.b ^ 2) * D.budget) := calc
    _ ≤ d * h + (d - n) * -h + 2 * (5 * d * log (1 + D.b ^ 2) * D.budget) :=
      lower.trans_eq (by ring)
    _ ≤ d * h + 4 / D.b ^ 2 * d * (D.b ^ 2 * D.x ^ 99) + 2 *
      (5 * d * log (1 + D.b ^ 2) * D.budget) := by
      grw [crude, show d - n ≤ 4 / D.b ^ 2 * d by linarith]
      exact sub_nonneg.2 (mod_cast Fintype.card_fin n ▸ i.fintype_card_le_finrank : (n : ℝ) ≤
        D.rowDim)
    _ = _ := by rw [def_h]; field [exp_ne_zero]
  unfold cap at both
  linarith only [le_of_mul_le_mul_left both d0]

set_option maxHeartbeats 0 in
/-- A control experiment with the original simultaneous family. -/
theorem singletonSupply : Supply 2 := by
  intro P D
  obtain ⟨y, i, big, ⟨δ, index, I⟩, short⟩ := D.exists_family_covolumeSq_le.choose_spec
  obtain ⟨θ, o⟩ := exists_isFitFamily D
  obtain ⟨_, _, Z⟩ := D.volume_iota_eq_prod_liftVolume
  have A := Data.heightLe_volume_rows i big I short o
  have B : HeightLe (2 * D.rowDim * (2 * (D.logB * D.budget) - D.mainHeight))
      (fun ι => (ratio D (θ ι) ^ 2)⁻¹) := by
    simpa only [ratio, div_pow, inv_div] using Data.heightLe_volume_ratio_sq o
  refine singleton D θ (fun _ => div_ne_zero (Z _).1 (Z _).1) A B ?_ ?_
  · unfold selected width cost
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left index (by norm_num))) le_rfl
  · have hb : D.b ≤ D.logB * D.budget := D.le_of_hasLogBound
    have hc : 4 * (D.logB * D.budget) + 4 * D.x ^ 99 +
        10 * log (1 + D.b ^ 2) * D.budget ≤ D.logB ^ 2 * D.budget := D.le_of_hasLogBound
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold cap
    linarith only [hb, hc]

end RHRed.Twist
