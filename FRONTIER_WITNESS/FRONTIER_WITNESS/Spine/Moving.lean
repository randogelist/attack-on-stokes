import FRONTIER_WITNESS.Spine.Supply
import FRONTIER_WITNESS.Spine.Perturbation
import FRONTIER_WITNESS.Spine.Geometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Selection and quantitative Gram estimate. The eventual threshold is
chosen before k, d and the cell index. No zero law appears in this file. -/
noncomputable section
namespace FrontierWitness
open Filter
open scoped Matrix Matrix.Norms.L2Operator

/-- The factor 16 is explicit. All dimension and modulus bounds are simultaneous. -/
def MovingFrame : Prop :=
  ∀ M : ℕ, 0 < M → 4 ∣ M → ∀ A C D : ℝ, 0 ≤ A → 0 < C → 0 < D →
    ∀ᶠ X : ℝ in atTop, ∀ k d : ℕ, 2 ≤ k → 1 ≤ d →
      ((M^k : ℕ) : ℝ) ≤ (Real.log X)^A → (d : ℝ) ≤ (Real.log X)^C →
      ∃ r : Fin d → ℕ, StrictMono r ∧
        (∀ j, X < (r j : ℝ) ∧ (r j : ℝ) ≤ 2 * X) ∧
        (∀ j, good (M^k) (r j)) ∧
        InCells (1 / (Real.log X)^(C+D)) (fun j => coord X (r j)) ∧
        ‖(frame X r)ᴴ * frame X r - 1‖ ≤ 16 / (Real.log X)^D

private theorem scale_control {d : ℕ} [NeZero d] {L C D : ℝ}
    (hL : 0 < L) (hlarge : 4 ≤ L^D) (hd : (d : ℝ) ≤ L^C) :
    1 / L^(C+D) ≤ 1 / (d : ℝ) ∧
    drift d (1 / L^(C+D)) ≤ 2 / L^D := by
  have hc : 0 < L ^ C := Real.rpow_pos_of_pos hL _
  have hx : 0 < L ^ D := Real.rpow_pos_of_pos hL _
  have hh : 1 ≤ L^D := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  rw [Real.rpow_add hL C D]
  constructor
  · exact one_div_le_one_div_of_le hd0
      (hd.trans (le_mul_of_one_le_right hc.le hh))
  · have hpi : Real.pi * ((d : ℝ) - 1) ≤ 4 * L^C :=
      (mul_le_mul_of_nonneg_left (show (d : ℝ) - 1 ≤ L^C by linarith) Real.pi_pos.le).trans
        (mul_le_mul_of_nonneg_right Real.pi_lt_four.le hc.le)
    unfold drift
    refine (mul_le_mul_of_nonneg_left hpi
      (show 0 ≤ (1 : ℝ) / (L^C * L^D) / 2 by positivity)).trans_eq ?_
    field_simp [hc.ne', hx.ne'] <;> ring

theorem moving_of_cells (h : CellSupply) : MovingFrame := by
  intro M hm h4 A C D ha hc hd
  have hg : Tendsto (fun X : ℝ => (Real.log X)^D) atTop atTop :=
    (tendsto_rpow_atTop hd).comp Real.tendsto_log_atTop
  filter_upwards [h M hm h4 A (C+D) ha (add_pos hc hd), eventually_gt_atTop (1 : ℝ),
    hg.eventually (eventually_ge_atTop (4:ℝ))] with X hs hx hxD
  intro k d hk hd1 hq hdC
  letI : NeZero d := ⟨by omega⟩
  have hx0 : 0 < X := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d from hd1)
  have hl := Real.log_pos hx
  let ε := 1 / (Real.log X)^(C+D)
  have he : 0 < ε := one_div_pos.mpr (Real.rpow_pos_of_pos hl _)
  have hor : 4 ≤ (Real.log X)^D := hxD
  obtain ⟨hw, hb⟩ := scale_control hl hor hdC
  have he' : ε ≤ 1 / (d : ℝ) := hw
  have hcell (j : Fin d) : ∃ r : ℕ, good (M^k) r ∧
      (j.val : ℝ) / d < coord X r ∧ coord X r ≤ (j.val : ℝ) / d + ε := by
    refine hs k hk hq ((j.val : ℝ) / d) (div_nonneg (Nat.cast_nonneg _) hd0.le) ?_
    refine (add_le_add le_rfl he').trans ?_
    rw [← add_div, div_le_iff₀ hd0, one_mul]
    exact_mod_cast Nat.succ_le_of_lt j.isLt
  let r : Fin d → ℕ := fun j => Classical.choose (hcell j)
  have hrAll (j : Fin d) : good (M^k) (r j) ∧
      (j.val : ℝ) / d < coord X (r j) ∧ coord X (r j) ≤ (j.val : ℝ) / d + ε :=
    Classical.choose_spec (hcell j)
  have hr (j : Fin d) : good (M^k) (r j) := (hrAll j).1
  have hr0 (j : Fin d) : 0 < r j := (hr j).1.1.pos
  have ht' : InCells ε (fun j => coord X (r j)) := fun j => (hrAll j).2
  obtain ⟨hmr, hxr⟩ := frame_locations (r := r) (ε := ε) hx0 hr0 ht' he'
  refine ⟨r, hmr, hxr, hr, ht', ?_⟩
  have hsmall : 2 / (Real.log X)^D ≤ 1/2 := by
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hl D)]
    linarith
  calc
    _ ≤ 8 * drift d ε := gram_error_linear (t := fun j => coord X (r j))
      ht' he.le (hb.trans hsmall)
    _ ≤ 8 * (2 / (Real.log X)^D) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring

end FrontierWitness
end
