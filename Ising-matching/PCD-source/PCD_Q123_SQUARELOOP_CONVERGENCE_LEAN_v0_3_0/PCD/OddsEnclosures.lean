import PCD.Prelude

namespace PCD.Convergence

noncomputable section

open Filter
open scoped Topology

/-- Convert a nonnegative bond odds value into its probability coordinate. -/
def oddsMap (x : ℝ) : ℝ := x / (1 + x)

theorem oddsMap_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ oddsMap x := by
  exact div_nonneg hx (by linarith)

theorem oddsMap_le_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    oddsMap x ≤ oddsMap y := by
  have hy : 0 ≤ y := hx.trans hxy
  unfold oddsMap
  apply (div_le_div_iff₀ (by linarith : 0 < 1 + x)
    (by linarith : 0 < 1 + y)).2
  nlinarith

theorem oddsMap_interval {a x b : ℝ} (ha : 0 ≤ a)
    (hax : a ≤ x) (hxb : x ≤ b) :
    oddsMap a ≤ oddsMap x ∧ oddsMap x ≤ oddsMap b := by
  exact ⟨oddsMap_le_of_le ha hax, oddsMap_le_of_le (ha.trans hax) hxb⟩

theorem continuousAt_oddsMap {x : ℝ} (hx : 0 ≤ x) :
    ContinuousAt oddsMap x := by
  unfold oddsMap
  exact continuousAt_id.div (continuousAt_const.add continuousAt_id)
    (by linarith : (1 : ℝ) + x ≠ 0)

theorem tendsto_oddsMap {a : ℕ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (ha : Tendsto a atTop (𝓝 x)) :
    Tendsto (fun n => oddsMap (a n)) atTop (𝓝 (oddsMap x)) := by
  exact (continuousAt_oddsMap hx).tendsto.comp ha

/-- A quantitative width identity, before numerical rounding. -/
theorem oddsMap_width {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    oddsMap b - oddsMap a = (b - a) / ((1 + a) * (1 + b)) := by
  have hb : 0 ≤ b := ha.trans hab
  have ha0 : (1 : ℝ) + a ≠ 0 := by linarith
  have hb0 : (1 : ℝ) + b ≠ 0 := by linarith
  unfold oddsMap
  field_simp [ha0, hb0]
  ring

theorem oddsMap_width_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    oddsMap b - oddsMap a ≤ b - a := by
  have hb : 0 ≤ b := ha.trans hab
  rw [oddsMap_width ha hab]
  have hden : 0 < (1 + a) * (1 + b) := mul_pos (by linarith) (by linarith)
  apply (div_le_iff₀ hden).2
  have hprod : 0 ≤ a * b := mul_nonneg ha hb
  have hden1 : 1 ≤ (1 + a) * (1 + b) := by nlinarith
  have := mul_le_mul_of_nonneg_left hden1 (sub_nonneg.mpr hab)
  simpa using this

end
end PCD.Convergence
