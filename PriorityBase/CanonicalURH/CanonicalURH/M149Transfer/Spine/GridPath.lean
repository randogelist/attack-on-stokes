import CanonicalURH.M149Transfer.Spine.Grid

/-! The moving grid in BX81. Each coordinate uses the floor on its own level. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace UniversalRHTransfer
open Filter

private def mesh176 (j : ℕ) : ℝ := 4 * ((j + 1 : ℕ) : ℝ)

private theorem mesh176_pos (j : ℕ) : 0 < mesh176 j := by
  unfold mesh176
  positivity

private def snap176 (x : ℝ) (j : ℕ) : ℝ :=
  (⌊x * mesh176 j⌋ : ℝ) / mesh176 j

private theorem snap176_grid (x : ℝ) (j : ℕ) :
    snap176 x j * mesh176 j = (⌊x * mesh176 j⌋ : ℝ) :=
  div_mul_cancel₀ _ (mesh176_pos j).ne'

private theorem snap176_abs {x r : ℝ} (j : ℕ) (k : ℤ)
    (hx : |x| ≤ r) (hk : r * mesh176 j = (k : ℝ)) :
    |snap176 x j| ≤ r := by
  have hp := mesh176_pos j
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have hf : -k ≤ ⌊x * mesh176 j⌋ := by
    apply Int.le_floor.mpr
    rw [Int.cast_neg, ← hk, ← neg_mul]
    exact mul_le_mul_of_nonneg_right hl hp.le
  unfold snap176
  refine abs_le.mpr ⟨(le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr ?_⟩
  · rw [neg_mul, hk, ← Int.cast_neg]
    exact Int.cast_le.mpr hf
  · exact (Int.floor_le _).trans (mul_le_mul_of_nonneg_right hu hp.le)

private theorem snap176_tendsto (x : ℝ) :
    Tendsto (snap176 x) atTop (nhds x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / ε)
  filter_upwards [eventually_ge_atTop N] with j hj
  have hj' : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hm : 1 / ε < mesh176 j := by
    unfold mesh176
    push_cast
    linarith [show 0 ≤ (j : ℝ) by positivity]
  have h1 : 1 < mesh176 j * ε := (div_lt_iff₀ hε).mp hm
  have hp := mesh176_pos j
  have hu : snap176 x j ≤ x := (div_le_iff₀ hp).mpr (Int.floor_le _)
  have hl : x - ε < snap176 x j := by
    apply (lt_div_iff₀ hp).mpr
    linarith [Int.lt_floor_add_one (x * mesh176 j)]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem grid_path176 {z : ℂ} (hx : |z.re| ≤ 1/2) (hy : |z.im| ≤ 3/4)
    (hm : 0 < margin z) :
    ∃ w : ℕ → ℂ, (∀ j, Grid (j+1) (w j)) ∧
      (∀ᶠ j in atTop, margin z / 2 ≤ margin (w j)) ∧
      Tendsto w atTop (nhds z) := by
  let w : ℕ → ℂ := fun j =>
    (snap176 z.re j : ℂ) + (snap176 z.im j : ℂ) * Complex.I
  have hw : Tendsto w atTop (nhds z) := by
    have hr : Tendsto (fun j => (snap176 z.re j : ℂ)) atTop (nhds (z.re : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp (snap176_tendsto _)
    have hi : Tendsto (fun j => (snap176 z.im j : ℂ)) atTop (nhds (z.im : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp (snap176_tendsto _)
    simpa only [w, Complex.re_add_im] using hr.add (hi.mul_const Complex.I)
  refine ⟨w, ?_, ?_, hw⟩
  · intro j
    have hr : (w j).re = snap176 z.re j := by simp [w, Complex.mul_re]
    have hi : (w j).im = snap176 z.im j := by simp [w, Complex.mul_im]
    unfold Grid
    rw [hr, hi]
    refine ⟨snap176_abs j (2 * ((j+1 : ℕ) : ℤ)) hx ?_,
      snap176_abs j (3 * ((j+1 : ℕ) : ℤ)) hy ?_,
      ⌊z.re * mesh176 j⌋, ⌊z.im * mesh176 j⌋, snap176_grid _ _, snap176_grid _ _⟩
    all_goals unfold mesh176; push_cast; ring
  · have hc : Continuous margin := by
      unfold margin
      exact Complex.continuous_re.abs.min (continuous_const.sub Complex.continuous_re.abs)
    have ht : Tendsto (fun j => margin (w j)) atTop (nhds (margin z)) :=
      (hc.tendsto z).comp hw
    have hlt : ∀ᶠ j in atTop, margin z / 2 < margin (w j) :=
      ht.eventually (eventually_gt_nhds (half_lt_self hm))
    exact hlt.mono (fun _ h => h.le)

theorem grid_weight176 {z : ℂ} {w : ℕ → ℂ} (L : ℕ) (hm : 0 < margin z)
    (hw : ∀ᶠ j in atTop, margin z / 2 ≤ margin (w j)) :
    0 < (margin z / 2) ^ (2*L) ∧
      ∀ᶠ j in atTop, (margin z / 2) ^ (2*L) ≤ margin (w j) ^ (2*L) := by
  have hp := half_pos hm
  exact ⟨pow_pos hp _, hw.mono (fun _ h => pow_le_pow_left₀ hp.le h _)⟩

end UniversalRHTransfer
end
