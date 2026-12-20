import FRONTIER_WITNESS.Spine.SupplyCover

/-! Move the physical prime counts into the logarithmic cells. -/

noncomputable section
open Filter

namespace FrontierWitness
namespace Cell

def base (X t : ℝ) : ℝ := X * Real.exp (t * Real.log 2)

theorem base_lower {X t : ℝ} (hx : 0 < X) (ht : 0 ≤ t) : X ≤ base X t := by
  have ht' : 0 ≤ t * Real.log 2 :=
    mul_nonneg ht (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  exact le_mul_of_one_le_right hx.le (Real.one_le_exp_iff.mpr ht')

theorem base_upper {X t : ℝ} (hx : 0 < X) (ht : t ≤ 1) : base X t ≤ 2 * X := by
  have h2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have he : Real.exp (t * Real.log 2) ≤ 2 := by
    calc
      _ ≤ Real.exp (Real.log 2) :=
        Real.exp_le_exp.mpr (mul_le_of_le_one_left h2.le ht)
      _ = _ := Real.exp_log (by norm_num)
  exact (mul_le_mul_of_nonneg_left he hx.le).trans_eq (mul_comm _ _)

theorem base_width {X t : ℝ} (hx : 1 < X) (ht : 0 ≤ t) (B : ℝ) :
    base X t + width X B ≤ base X (t + 1 / (Real.log X)^B) := by
  have hx0 : 0 < X := by linarith
  have hbase := base_lower hx0 ht
  have hbase0 := hx0.trans_le hbase
  let u := 1 / (Real.log X)^B * Real.log 2
  have hu : 0 ≤ u := by
    have hl := Real.log_pos hx
    have h2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    unfold u
    positivity
  calc
    _ ≤ base X t + base X t * u :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hbase hu)
    _ = base X t * (u + 1) := by ring
    _ ≤ base X t * Real.exp u :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp u) hbase0.le
    _ = base X (t + 1 / (Real.log X)^B) := by
      unfold base u
      rw [add_mul, Real.exp_add, mul_assoc]

theorem coord_of_band {X t B : ℝ} {r : ℕ} (hx : 1 < X) (ht : 0 ≤ t)
    (hl : base X t < (r : ℝ)) (hu : (r : ℝ) ≤ base X t + width X B) :
    t < coord X r ∧ coord X r ≤ t + 1 / (Real.log X)^B := by
  have hx0 : 0 < X := by linarith
  have hr0 := (hx0.trans_le (base_lower hx0 ht)).trans hl
  have h2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hdiv := div_pos hr0 hx0
  unfold coord
  constructor
  · rw [lt_div_iff₀ h2, Real.lt_log_iff_exp_lt hdiv, lt_div_iff₀ hx0, mul_comm _ X]
    exact hl
  · rw [div_le_iff₀ h2, Real.log_le_iff_le_exp hdiv, div_le_iff₀ hx0, mul_comm _ X]
    exact hu.trans (base_width hx ht B)

end Cell

open Cell in
/-- Uniform in the cell origin t and the level k. Analytic hypotheses
are explicit and independent of the selected successor function. -/
theorem cellSupply_of_sieve (sw : CellSiegelWalfisz) (pairs : CellPairSieve) :
    CellSupply := by
  intro M hm h4 A B ha hb
  filter_upwards [sw M hm h4 A B ha hb, pairs M hm h4 A B ha hb,
    eventually_gt_atTop (1 : ℝ), eventually_ge_atTop (oldBound M)] with X hs hp hx ho
  intro k hk hkA t ht ht'
  have hx0 : 0 < X := by linarith
  have hy := base_lower hx0 ht
  have hz := (base_width hx ht B).trans (base_upper hx0 ht')
  have hq : 0 < M^k := pow_pos hm k
  have hn := budget_pos hx hq B
  have hc := band_lower hx hq hy hz (hs k hk hkA)
  have hyz : base X t ≤ base X t + width X B :=
    le_add_of_nonneg_right (width_pos hx B).le
  obtain ⟨r, hg, hl, hu⟩ :=
    exists_good hm ho hn (hx0.le.trans hy) hy hyz hz hc (hp k hk hkA _ hy hz)
  exact ⟨r, hg, coord_of_band hx ht hl hu⟩

end FrontierWitness
end
