import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Removing prime powers and higher residue degrees

The discarded terms here are indicators. Their weights are controlled by
the sum of reciprocals of the norms, independently of any Satake bounds.
-/

set_option autoImplicit false
noncomputable section

namespace GL2Mismatch

open Filter Topology

variable {ι : Type*} (N r : ι → ℕ)

/-- Weight on the moving norm window (X, X²]. -/
def win (X : ℝ) (i : ι) : ℝ :=
  if X < (N i : ℝ) ∧ (N i : ℝ) ≤ X ^ 2 then
    1 / ((r i : ℝ) * (N i : ℝ) * Real.log 2)
  else 0

/-- Weight in the logarithmic Dirichlet series, with s approaching 1 from above. -/
def abel (s : ℝ) (i : ι) : ℝ :=
  1 / ((r i : ℝ) * (N i : ℝ) ^ s * Real.log (1 / (s - 1)))

theorem win_nonneg (X : ℝ) (i : ι) : 0 ≤ win N r X i := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold win
  split
  · exact div_nonneg zero_le_one
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hl.le)
  · exact le_rfl

theorem win_bound (hN : ∀ i, 1 ≤ N i) (hr : ∀ i, 1 ≤ r i)
    (X : ℝ) (i : ι) : win N r X i ≤ (1 / (N i : ℝ)) / Real.log 2 := by
  have hn : (1 : ℝ) ≤ N i := by exact_mod_cast hN i
  have hp : (1 : ℝ) ≤ r i := by exact_mod_cast hr i
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn' := zero_lt_one.trans_le hn
  rw [div_div]
  unfold win
  split
  · exact one_div_le_one_div_of_le (mul_pos hn' hl)
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hn'.le hp) hl.le)
  · exact div_nonneg zero_le_one (mul_pos hn' hl).le

private theorem eventually_gt_one : ∀ᶠ s in 𝓝[>] (1 : ℝ), 1 < s :=
  self_mem_nhdsWithin

private theorem log_scale_atTop :
    Tendsto (fun s : ℝ => Real.log (1 / (s - 1))) (𝓝[>] (1 : ℝ)) atTop := by
  have h₁ : Tendsto (fun s : ℝ => s) (𝓝[>] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto (fun s : ℝ => s - 1) (𝓝[>] (1 : ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [sub_self] using (h₁.sub (tendsto_const_nhds (x := (1 : ℝ))))
    · filter_upwards [eventually_gt_one] with s hs
      exact sub_pos.mpr hs
  simpa only [Function.comp_def, one_div] using
    Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h₂)

theorem abel_nonneg :
    ∀ᶠ s in 𝓝[>] (1 : ℝ), ∀ i, 0 ≤ abel N r s i := by
  filter_upwards [log_scale_atTop.eventually_ge_atTop 0] with s hs i
  exact div_nonneg zero_le_one (mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hs)

private theorem abel_base_le (hN : ∀ i, 1 ≤ N i) (hr : ∀ i, 1 ≤ r i)
    {s : ℝ} (hs : 1 < s) (i : ι) :
    (N i : ℝ) ≤ (r i : ℝ) * (N i : ℝ) ^ s := by
  have hn : (1 : ℝ) ≤ N i := by exact_mod_cast hN i
  have hp : (1 : ℝ) ≤ r i := by exact_mod_cast hr i
  exact (Real.self_le_rpow_of_one_le hn hs.le).trans
    (le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) hp)

theorem abel_bound (hN : ∀ i, 1 ≤ N i) (hr : ∀ i, 1 ≤ r i) :
    ∀ᶠ s in 𝓝[>] (1 : ℝ), ∀ i, abel N r s i ≤ 1 / (N i : ℝ) := by
  filter_upwards [eventually_gt_one, log_scale_atTop.eventually_ge_atTop 1] with s hs hl i
  have hn : (1 : ℝ) ≤ N i := by exact_mod_cast hN i
  have hb := abel_base_le N r hN hr hs i
  exact one_div_le_one_div_of_le (zero_lt_one.trans_le hn)
    (hb.trans (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans hb) hl))

theorem win_tail (B : ι → Prop) [DecidablePred B]
    (hN : ∀ i, 1 ≤ N i) (hr : ∀ i, 1 ≤ r i)
    (h : Summable (fun i => if B i then 1 / (N i : ℝ) else 0)) :
    Tendsto (fun X => ∑' i, if B i then win N r X i else 0) atTop (𝓝 0) := by
  have hsum := tendsto_tsum_of_dominated_convergence
    (f := fun X i => if B i then win N r X i else 0) (g := fun _ => 0)
    (𝓕 := atTop) (h.div_const (Real.log 2))
    (by
      intro i
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (N i : ℝ)] with X hX
      simp [win, not_lt.mpr hX])
    (by
      refine Eventually.of_forall fun X i => ?_
      by_cases hi : B i
      · simpa only [if_pos hi, Real.norm_of_nonneg (win_nonneg N r X i)] using
          win_bound N r hN hr X i
      · simp [hi])
  simpa only [tsum_zero] using hsum

theorem abel_tail (B : ι → Prop) [DecidablePred B]
    (hN : ∀ i, 1 ≤ N i) (hr : ∀ i, 1 ≤ r i)
    (h : Summable (fun i => if B i then 1 / (N i : ℝ) else 0)) :
    Tendsto (fun s => ∑' i, if B i then abel N r s i else 0) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  have hlim (i : ι) : Tendsto (fun s => abel N r s i) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    unfold abel
    refine tendsto_const_nhds.div_atTop ?_
    refine tendsto_atTop_mono' _ ?_ log_scale_atTop
    filter_upwards [eventually_gt_one, log_scale_atTop.eventually_ge_atTop 0] with s hs hl
    have hn : (1 : ℝ) ≤ N i := by exact_mod_cast hN i
    exact le_mul_of_one_le_left hl (hn.trans (abel_base_le N r hN hr hs i))
  have hsum := tendsto_tsum_of_dominated_convergence
    (f := fun s i => if B i then abel N r s i else 0) (g := fun _ => 0)
    (𝓕 := 𝓝[>] (1 : ℝ)) h
    (by
      intro i
      by_cases hi : B i
      · simpa only [if_pos hi] using hlim i
      · simp only [if_neg hi]
        exact tendsto_const_nhds)
    (by
      filter_upwards [abel_nonneg N r, abel_bound N r hN hr] with s hs hb i
      by_cases hi : B i
      · simpa only [if_pos hi, Real.norm_of_nonneg (hs i)] using hb i
      · simp [hi])
  simpa only [tsum_zero] using hsum

end GL2Mismatch
end
