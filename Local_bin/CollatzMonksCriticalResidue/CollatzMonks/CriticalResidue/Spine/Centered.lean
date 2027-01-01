import CollatzMonks.CriticalResidue.Spine.Minimum

namespace CollatzMonks.CriticalResidue
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000

/-! The two centered prefix limits are explicit hypotheses of this companion.
They are absent from the numerical and ordinary-product arguments. -/

theorem deadline_pos : ∀ᶠ n : ℕ in atTop, 1 ≤ deadline n := by
  let c : ℝ := 3 / Real.log (4/3)
  have hc : 0 < c := div_pos (by norm_num) (Real.log_pos (by norm_num))
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_ge_atTop (1/c))] with n hn
  change 1 / c ≤ Real.log (n : ℝ) at hn
  unfold deadline
  apply Nat.le_floor
  rw [Nat.cast_one]
  exact ((div_le_iff₀ hc).mp hn).trans_eq (mul_comm _ _)

theorem centered_hits {δ : ℝ} (hc : CenteredPrefix δ) :
    Tendsto (fun n : ℕ => (apHits (deadline n) n : ℝ) / n) atTop (𝓝 (δ/2)) := by
  have h := hc.1.sub hc.2
  rw [show δ - δ/2 = δ/2 by ring] at h
  refine h.congr' ?_
  filter_upwards [deadline_pos] with n hn
  change (timedCount (deadline n + 2) (2*n) : ℝ) / n -
    (timedCount (deadline n + 1) n : ℝ) / n = (apHits (deadline n) n : ℝ) / n
  rw [timed_split (deadline n) n hn, Nat.cast_add, add_div, add_sub_cancel_left]

private theorem posPart_div (x n : ℝ) (hn : 0 < n) :
    max (x/n) 0 = max x 0 / n := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_left (div_nonneg hx hn.le)]
  · rw [max_eq_right hx, max_eq_right (div_nonpos_of_nonpos_of_nonneg hx hn.le), zero_div]

private theorem normalize_deadline_product (x n : ℝ) (hn : 0 < n) :
    4 * (x/n)^2 * max (1 - 2*(x/n)) 0 =
      4 * x^2 * max (2*(n-x)-n) 0 / n^3 := by
  have e : 1 - 2*(x/n) = (2*(n-x)-n)/n := by
    field_simp [hn.ne'] <;> ring
  rw [e, posPart_div _ _ hn]
  field_simp [hn.ne'] <;> ring

theorem centered_limit {δ : ℝ} (hu : δ ≤ 1) (hc : CenteredPrefix δ) :
    Tendsto centeredProduct atTop (𝓝 (product δ)) := by
  let g : ℝ → ℝ := fun x => 4 * x^2 * max (1 - 2*x) 0
  have hg : Continuous g := by
    unfold g
    fun_prop
  have he : g (δ/2) = product δ := by
    unfold g product
    rw [show 2 * (δ/2) = δ by ring, max_eq_left (sub_nonneg.mpr hu)]
    ring
  have ht := (hg.tendsto (δ/2)).comp (centered_hits hc)
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hl := (hits_le n (deadline n)).trans (ap_le n)
  change g ((apHits (deadline n) n : ℝ) / n) = centeredProduct n
  unfold centeredProduct J
  rw [Nat.cast_sub hl]
  exact normalize_deadline_product _ _ hp

end
end CollatzMonks.CriticalResidue
