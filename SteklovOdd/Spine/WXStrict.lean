import Spine.InteriorEndpoint

/-! A comparison of weighted secants survives the finite profile limit.
It rules out two contacts with a supporting line of positive slope and intercept. -/

namespace SteklovOdd

open Set Filter

private theorem wx_contact_secants {k F : ℝ → ℝ} {a b c B : ℝ}
    (hc : ConcaveOn ℝ (Ioo 0 B) F) (hB : B ≤ 1) (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hcB : c < B) (U : FoldContact k F b) :
    (F c - F b) / (c - b) ≤ U.rate ∧ U.rate ≤ (F b - F a) / (b - a) := by
  obtain ⟨f, hd, he, hf⟩ := U.lower
  obtain ⟨hdL, hdR⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hd
  constructor
  · apply ge_of_tendsto hdL
    filter_upwards [Ioo_mem_nhdsLT hab] with x hx
    rw [slope_comm, slope_def_field, he]
    have hxB := hx.2.trans (hbc.trans hcB)
    have hx₀ := ha.trans hx.1
    refine (hc.slope_anti_adjacent ⟨hx₀, hxB⟩
      ⟨(ha.trans hab).trans hbc, hcB⟩ hx.2 hbc).trans ?_
    exact div_le_div_of_nonneg_right
      (sub_le_sub_left (hf x ⟨hx₀, hxB.trans_le hB⟩) _) (sub_pos.mpr hx.2).le
  · apply le_of_tendsto hdR
    filter_upwards [Ioo_mem_nhdsGT hbc] with x hx
    rw [slope_def_field, he]
    have hxB := hx.2.trans hcB
    have hx₀ := (ha.trans hab).trans hx.1
    refine le_trans ?_ (hc.slope_anti_adjacent
      ⟨ha, hab.trans (hbc.trans hcB)⟩ ⟨hx₀, hxB⟩ hab hx.1)
    exact div_le_div_of_nonneg_right
      (sub_le_sub (hf x ⟨hx₀, hxB.trans_le hB⟩) (le_refl _)) (sub_pos.mpr hx.1).le

private theorem wx_contact_weight {k l F : ℝ → ℝ} {b c : ℝ}
    (hb : 0 < b) (hc : 0 < c) (U : FoldContact k F b) (V : FoldContact l F c)
    (he : V.u 1 ≤ U.u 1) :
    V.rate * (F b * c) ≤ U.rate * (F c * b) := by
  rw [U.value, V.value]
  unfold FoldEigen.rate
  have hh := pow_le_pow_left₀ V.hu1.le he 2
  linarith only [mul_le_mul_of_nonneg_left hh
    (mul_nonneg (mul_nonneg hb.le hc.le) (mul_nonneg U.hp.le V.hp.le))]

theorem oddCosRecip_weighted_secants {a b c e : ℝ} (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hce : c < e) (he : e < 1) :
    (oddCosRecip e - oddCosRecip c) / (e - c) * (oddCosRecip b * c) ≤
      (oddCosRecip b - oddCosRecip a) / (b - a) * (oddCosRecip c * b) := by
  obtain ⟨B, heB, hB⟩ := exists_between he
  have hb₀ := ha.trans hab
  have hc₀ := hb₀.trans hbc
  have he₀ := hc₀.trans hce
  have hB' : B ∈ Ioo (0 : ℝ) 1 := ⟨he₀.trans heB, hB⟩
  have hb : b ∈ Ioo (0 : ℝ) 1 := ⟨hb₀, hbc.trans (hce.trans he)⟩
  have hc : c ∈ Ioo (0 : ℝ) 1 := ⟨hc₀, hce.trans he⟩
  have ta := tendsto_scaleProfile (t := a) ⟨ha, hab.trans hb.2⟩
  have tb := tendsto_scaleProfile hb
  have tc := tendsto_scaleProfile hc
  have te := tendsto_scaleProfile (t := e) ⟨he₀, he⟩
  apply le_of_tendsto_of_tendsto (((te.sub tc).div_const (e - c)).mul (tb.mul_const c))
    (((tb.sub ta).div_const (b - a)).mul (tc.mul_const b))
  filter_upwards [eventually_gt_atTop 0, eventually_scaleFold_gap hB',
    eventually_concaveOn_scaleProfile hB'] with N hN hgap hconc
  have M := scaleFeature_model hN
  obtain ⟨U⟩ := M.contact b hb
  obtain ⟨V⟩ := M.contact c hc
  have hcB := hce.trans heB
  have hU := (wx_contact_secants hconc hB.le ha hab hbc hcB U).2
  have hV := (wx_contact_secants hconc hB.le hb₀ hbc hce heB V).1
  have hep := U.endpoint V.toFoldEigen (M.good b hb) (M.good c hc)
    (fun _ hz => scaleFold_le N hb hc hbc.le hz)
    (hgap b ⟨hb₀, hbc.trans hcB⟩ c ⟨hc₀, hcB⟩ hbc.le)
  exact (mul_le_mul_of_nonneg_right hV (mul_pos (scaleProfile_pos hN hb) hc₀).le).trans
    ((wx_contact_weight hb₀ hc₀ U V hep).trans
      (mul_le_mul_of_nonneg_right hU (mul_pos (scaleProfile_pos hN hc) hb₀).le))

private theorem wx_no_affine_contact_pair {x y d s : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hmajor : ∀ t ∈ Icc (0 : ℝ) 1, oddCosRecip t ≤ d + s * t)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hex : oddCosRecip x = d + s * x) (hey : oddCosRecip y = d + s * y) (hxy : x < y) :
    False := by
  have heq (t : ℝ) (hxt : x < t) (hty : t < y) : oddCosRecip t = d + s * t := by
    refine le_antisymm (hmajor t ⟨hx.1.trans hxt.le, hty.le.trans hy.2⟩) ?_
    have h := oddCosRecip_concave_closed.slope_anti_adjacent hx hy hxt hty
    rw [hex, hey] at h
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hxy)
    linarith only [(div_le_div_iff₀ (sub_pos.mpr hty) (sub_pos.mpr hxt)).mp h]
  obtain ⟨a, hxa, hay⟩ := exists_between hxy
  obtain ⟨b, hab, hby⟩ := exists_between hay
  obtain ⟨c, hbc, hcy⟩ := exists_between hby
  obtain ⟨e, hce, hey'⟩ := exists_between hcy
  have h := oddCosRecip_weighted_secants (hx.1.trans_lt hxa) hab hbc hce (hey'.trans_le hy.2)
  have hxb := hxa.trans hab
  have hxc := hxb.trans hbc
  have slope (v w : ℝ) (hvw : v < w) : (d + s * w - (d + s * v)) / (w - v) = s := by
    rw [div_eq_iff (sub_pos.mpr hvw).ne']
    ring
  rw [heq a hxa hay, heq b hxb hby, heq c hxc hcy, heq e (hxc.trans hce) hey',
    slope c e hce, slope a b hab] at h
  linarith only [h, mul_pos (mul_pos hs hd) (sub_pos.mpr hbc)]

theorem oddCosRecip_contact_unique {x y d s : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hmajor : ∀ t ∈ Icc (0 : ℝ) 1, oddCosRecip t ≤ d + s * t)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hex : oddCosRecip x = d + s * x) (hey : oddCosRecip y = d + s * y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · exact (wx_no_affine_contact_pair hd hs hmajor hx hy hex hey h).elim
  · exact h
  · exact (wx_no_affine_contact_pair hd hs hmajor hy hx hey hex h).elim

end SteklovOdd
