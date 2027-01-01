/- Adapted from Level.Descent.Density.Powers by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Choice
public import FrozenDescent.Density.Fixed
public import FrozenDescent.Density.Trim

/-! Identifying the limiting proportion along the geometric sequence. -/

@[expose] public section
namespace CollatzLocal.Descent
open Finset Filter Topology
variable {F : ℕ → Prop} {m : ℕ} {L : ℝ}

theorem growing_precision (hf : Stable F) (hi : m ≤ 116999) :
    Tendsto (fun t => net F (stretch t) (m + t) - kappa * average F (stretch t))
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have h0 : Tendsto (fun i : ℕ => 376000 / (i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hp := h0.eventually (gt_mem_nhds (half_pos he))
  obtain ⟨q,hq,hu⟩ := ((eventually_ge_atTop 92000).and hp).exists
  have ht := (fixed_precision hf q).comp stretch_top
  filter_upwards [Metric.tendsto_nhds.1 ht (ε/2) (by positivity),
    eventually_ge_atTop q] with t hh hq'
  have h := trim_net F (stretch_pos t) hq (by omega : q ≤ m+t) (stretch_dvd hi t)
  simp only [Real.dist_eq, sub_zero,Function.comp_apply] at hh ⊢
  refine lt_of_le_of_lt (abs_sub_le _ (net F (stretch t) q) _) ?_
  change 376000 / (q:ℝ) < ε/2 at hu
  linarith only [h,hu,hh]

theorem ledger_approx (hf : Stable F) (hi : m ≤ 112000) :
    Tendsto (fun t => ledger F m t - 5000 * kappa * average F (stretch t)) atTop (𝓝 0) := by
  let f := fun i t => net F (stretch t) (m + t + i) - kappa * average F (stretch t)
  have h : Tendsto (fun t => ∑ i ∈ range 5000, f i t) atTop
      (𝓝 (∑ _i ∈ range 5000, (0:ℝ))) := by
    apply tendsto_finsetSum (f := f) (a := fun _ => (0:ℝ))
    intro i hi'
    have := mem_range.mp hi'
    have ht := growing_precision hf (by omega : m+i ≤ 116999)
    simpa only [f, Nat.add_right_comm m i] using ht
  simp only [sum_const_zero] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  simp only [f, sum_sub_distrib, sum_const, nsmul_eq_mul, card_range, ledger, slab]
  push_cast
  ring

theorem along_powers (hf : Stable F) (hi : m ≤ 112000)
    (ht : Tendsto (ledger F m) atTop (𝓝 L)) :
    Tendsto (fun t => average F (stretch t)) atTop (𝓝 (L / (5000*kappa))) := by
  have h := (ht.sub (ledger_approx hf hi)).div_const (5000*kappa)
  rw [sub_zero] at h
  have hp : 0 < kappa := lt_trans (by norm_num) kappa_lower
  refine h.congr' (Eventually.of_forall fun t => ?_)
  simp only [sub_sub_cancel]
  field_simp

end CollatzLocal.Descent
end
