/- Adapted from Level.Descent.Density.Projection by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Period
public import Level.Five.CompareLoss
public import Level.FixedTime.Count
public import CollatzPosDens.Mixing.MxOscForm

/-! Projection of the reference density versus a long finite stream. -/

@[expose] public section
namespace CollatzLocal.Descent
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime CollatzLocal.Five

variable {D m n : ℕ} {V : Finset BWord}

theorem ref_proj (h : n ≤ D) (y : ResidueGroup D) :
    proj n (refDensity D) y = refDensity n (residueReduction h y) := by
  have he : (3 : ℝ) ^ n = 3 ^ D * (3 : ℝ) ^ ((n : ℤ) - D) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num), add_sub_cancel]
  unfold refDensity
  rw [proj_const_mul]
  simp only [proj_eq_fiberAvg h, fiberAvg_refLaw, he, mul_assoc]

theorem dist_proj (h : m ≤ n) (hD : n ≤ D) :
    dist h = avgDist (proj n (refDensity D)) (proj m (refDensity D)) := by
  unfold dist avgDist
  rw [← residueAvg_comp_residueReduction hD]
  apply congrArg (residueAvg D)
  funext y
  rw [Function.comp_apply, ref_proj hD, ref_proj (h.trans hD), residueReduction_residueReduction]

noncomputable def filled (D : ℕ) (V : Finset BWord) (y : ResidueGroup D) : ℝ :=
  ∑ w ∈ V, bT D (D - ones w) w (refDensity (D - ones w)) y

theorem same_low (hV : V ⊆ allWords D) (hs : ∀ w ∈ V, n ≤ ones w) :
    proj n (filled D V) = proj n (groupMass D V) := by
  ext y
  rw [proj_groupMass_apply]
  unfold filled
  rw [proj_sum n V (fun w => bT D (D - ones w) w (refDensity (D - ones w)))]
  refine sum_congr rfl fun w hw => ?_
  have hh := fixed_words_counts hV le_rfl w hw
  rw [proj_bT_low (hs w hw) (by omega), proj_bT_low (hs w hw) (by omega),
    residueAvg_const, residueAvg_refDensity]

theorem missing_low (hV : V ⊆ allWords D) (hs : ∀ w ∈ V, n ≤ ones w) :
    avgDist (proj n (refDensity D)) (proj n (bits D D)) ≤ 2 * (1 - bmass V) := by
  have ha := fixed_words_counts hV le_rfl
  have hp := bPrefixFree_of_length (fun _ hw => mem_allWords.mp (hV hw))
  have he : avgDist (refDensity D) (filled D V) = 1 - bmass V := by
    have hf : ∀ y, filled D V y ≤ refDensity D y := sum_bT_refDensity_le hp ha
    unfold avgDist
    simp only [abs_of_nonneg (sub_nonneg.mpr (hf _))]
    rw [residueAvg_sub, residueAvg_refDensity]
    exact congrArg (1 - ·) (residueAvg_sum_bT_refDensity V ha)
  refine (avgDist_tri _ (proj n (filled D V)) _).trans ?_
  rw [two_mul]
  refine add_le_add ((avgDist_proj ..).trans_eq he) ?_
  rw [same_low hV hs, avgDist_flip]
  exact (avgDist_proj ..).trans_eq (groupMass_lost hV le_rfl)

private theorem decay (n : ℕ) (hn : 0 < n) :
    2 * (2 * Real.exp (-2 * (n : ℝ) ^ 2 / (4 * n))) ≤ 64 / (n : ℝ) ^ 2 := by
  have hp : (0 : ℝ) < n := by positivity
  have he : (n : ℝ) / 4 ≤ Real.exp (n / 4) := by
    linarith only [Real.add_one_le_exp ((n : ℝ) / 4)]
  have hs := pow_le_pow_left₀ (by positivity) he 2
  rw [sq (Real.exp _), ← Real.exp_add] at hs
  rw [show -2 * (n : ℝ) ^ 2 / (4 * n) = -(n / 4 + n / 4 : ℝ) by field_simp; ring,
    Real.exp_neg]
  rw [← div_eq_mul_inv, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hs]

theorem stop_loss (hm : m ≤ n) (hn : 0 < n) :
    avgDist (proj m (refDensity (4 * n))) (proj m (bits (4 * n) (4 * n))) ≤
      64 / (n : ℝ) ^ 2 := by
  have h := one_sub_bmass_window_le (B := 4 * n) (r := n) (by omega) (by omega)
  push_cast at h
  refine le_trans ?_ (decay n hn)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))
  refine missing_low (filter_subset _ _) ?_
  intro w hw
  have := (mem_filter.mp hw).2.1
  omega

theorem dist_triangle (hm : m ≤ n) (hn : 0 < n) :
    dist hm ≤ 128 / (n : ℝ) ^ 2 + residueAvg (4 * n)
      (fun y => |detail m n (bits (4 * n) (4 * n)) y|) := by
  rw [dist_proj hm (by omega : n ≤ 4 * n)]
  let f := refDensity (4 * n)
  let g := bits (4 * n) (4 * n)
  have hi := avgDist_tri (proj n f) (proj n g) (proj m f)
  have hj := avgDist_tri (proj n g) (proj m g) (proj m f)
  rw [avgDist_flip (proj m g) (proj m f)] at hj
  change avgDist (proj n f) (proj m f) ≤ 128 / (n : ℝ) ^ 2 + avgDist (proj n g) (proj m g)
  have h1 : avgDist (proj n f) (proj n g) ≤ _ := stop_loss le_rfl hn
  have h2 : avgDist (proj m f) (proj m g) ≤ _ := stop_loss hm hn
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith only [hi,hj,h1,h2]

end CollatzLocal.Descent
end
