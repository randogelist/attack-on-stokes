import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHMovingAnchor

/-!
# Moving anchors with finite arithmetic cutoffs

The cutoff tends to infinity at each fixed anchor. At threshold one
there is no need for a rate uniform in the anchor. An arbitrary additive
error may be requested after fixing the anchor. If the error is chosen
first, scaling it by the reciprocal anchor detects even a single atom.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter MeasureTheory
open scoped Topology

variable {Z : ℂ → Prop} {B full arithmetic : ℕ → ℝ}

private theorem cutoff_bound (T : ℕ → ℕ → ℝ)
    (hlim : ∀ j, Tendsto (T j) atTop (𝓝 (arithmetic j))) (j : ℕ) {c : ℝ}
    (h : ∃ᶠ N in atTop, B j * (full j - T j N) ≤ c) :
    B j * (full j - arithmetic j) ≤ c := by
  have ht : Tendsto (fun N => B j * (full j - T j N)) atTop
      (𝓝 (B j * (full j - arithmetic j))) :=
    (tendsto_const_nhds.sub (hlim j)).const_mul (B j)
  by_contra! hlt
  have he : ∀ᶠ N in atTop, c < B j * (full j - T j N) :=
    ht.eventually (Ioi_mem_nhds hlt)
  obtain ⟨N, hN, hN'⟩ := (h.and_eventually he).exists
  exact hN'.not_ge hN

theorem AxisReadout.of_cutoffs (W : AxisReadout Z B full arithmetic) (T : ℕ → ℕ → ℝ)
    (hlim : ∀ j, Tendsto (T j) atTop (𝓝 (arithmetic j)))
    (h : ∃ᶠ j in atTop, ∃ᶠ N in atTop, B j * (full j - T j N) ≤ 1) :
    ∀ s, Z s → s.re = (1 : ℝ)/2 := by
  apply W.iff_sparse.mpr
  exact h.mono fun j hj => cutoff_bound (B := B) (full := full) T hlim j hj

theorem AxisReadout.iff_cutoffs (W : AxisReadout Z B full arithmetic) (T : ℕ → ℕ → ℝ)
    (hlim : ∀ j, Tendsto (T j) atTop (𝓝 (arithmetic j))) :
    (∀ s, Z s → s.re = (1 : ℝ)/2) ↔
      ∃ᶠ j in atTop, ∃ᶠ N in atTop, B j * (full j - T j N) ≤ 1 := by
  refine ⟨?_, W.of_cutoffs T hlim⟩
  intro h
  refine (Eventually.of_forall ?_).frequently
  intro j
  have hz : axisKernel (B j) =ᵐ[W.divisor] (fun _ => 0) := by
    filter_upwards [W.support] with p hp
    obtain ⟨s, hs, he⟩ := hp
    simp [axisKernel, he, h s hs]
  have ht : Tendsto (fun N => B j * (full j - T j N)) atTop
      (𝓝 (B j * (full j - arithmetic j))) :=
    (tendsto_const_nhds.sub (hlim j)).const_mul (B j)
  rw [W.gap, integral_congr_ae hz, integral_zero, mul_zero] at ht
  have he : ∀ᶠ N in atTop, B j * (full j - T j N) < 1 :=
    ht.eventually (Iio_mem_nhds zero_lt_one)
  exact (he.mono fun _ hN => hN.le).frequently

/-- Every tolerance is tested at the same anchor, with cutoffs allowed to vary. -/
theorem AxisReadout.iff_cutoffs_error (W : AxisReadout Z B full arithmetic)
    (T : ℕ → ℕ → ℝ) (hlim : ∀ j, Tendsto (T j) atTop (𝓝 (arithmetic j))) :
    (∀ s, Z s → s.re = (1 : ℝ)/2) ↔
      ∃ᶠ j in atTop, ∀ ε : ℝ, 0 < ε →
        ∃ᶠ N in atTop, B j * (full j - T j N) ≤ 1 + ε := by
  constructor
  · intro h
    refine ((W.iff_cutoffs T hlim).mp h).mono ?_
    intro j hj ε hε
    exact hj.mono fun _ hN => hN.trans (le_add_of_nonneg_right hε.le)
  · intro h s hs
    by_contra hn
    obtain ⟨j, hj, hex⟩ := (h.and_eventually (W.eventual_excess hs hn)).exists
    have hp : 0 < (B j * (full j - arithmetic j) - 1) / 2 :=
      half_pos (sub_pos.mpr hex)
    have hle := cutoff_bound (B := B) (full := full) T hlim j (hj _ hp)
    linarith only [hex, hle]

private theorem kernel_scaled_excess {x y b : ℝ} (hx : 0 < x)
    (hb : 2 * (x + y^2 / x) < b) :
    1 + (x / 2) / b < b * axisKernel b (x, y) := by
  have hy : 0 ≤ y^2 / x := by positivity
  have hb₀ : 0 < b := by linarith
  have hbx : x < b := by linarith
  have hd : 0 < (b - x)^2 + y^2 := by
    have : 0 < b - x := sub_pos.mpr hbx
    positivity
  have hkey : y^2 < (b / 2 - x) * x := (div_lt_iff₀ hx).mp (by linarith)
  have hsmall : (b - x)^2 + y^2 ≤ b^2 := by
    nlinarith only [hkey, mul_pos hb₀ hx]
  have herror : (x / 2) / b * ((b - x)^2 + y^2) ≤ b * x / 2 := by
    refine (mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ (x / 2) / b)).trans_eq ?_
    rw [sq, ← mul_assoc, div_mul_cancel₀ _ hb₀.ne']
    ring
  rw [axisKernel, if_pos (show x ≠ 0 ∧ x < b from ⟨hx.ne', hbx⟩)]
  change 1 + (x / 2) / b < b * ((b - x) / ((b - x)^2 + y^2))
  rw [← mul_div_assoc, lt_div_iff₀ hd, add_mul, one_mul]
  nlinarith only [hkey, herror]

/-- A fixed off-axis atom forces a positive excess on the reciprocal-anchor scale. -/
theorem AxisReadout.eventual_scaled_excess (W : AxisReadout Z B full arithmetic)
    {s : ℂ} (hs : Z s) (hne : s.re ≠ 1/2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j in atTop, 1 + ε / B j < B j * (full j - arithmetic j) := by
  let x := |s.re - 1/2|
  have hx : 0 < x := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨y, hm⟩ := W.atom s hs hne
  refine ⟨x / 2, half_pos hx, ?_⟩
  filter_upwards [W.grows.eventually (eventually_gt_atTop (2 * (x + y^2 / x)))] with j hj
  have hB : 0 < B j := lt_trans (by positivity) hj
  have hl := setIntegral_le_integral (s := {(x, y)}) (W.integrable j)
    (ae_of_all _ (axisKernel_nonneg (B j)))
  rw [integral_singleton, smul_eq_mul] at hl
  have hk : axisKernel (B j) (x, y) ≤ ∫ p, axisKernel (B j) p ∂W.divisor :=
    (le_mul_of_one_le_left (axisKernel_nonneg _ _) hm).trans hl
  rw [W.gap]
  exact (kernel_scaled_excess hx hj).trans_le (mul_le_mul_of_nonneg_left hk hB.le)

/-- Here the tolerance is chosen before the unbounded set of anchors. -/
theorem AxisReadout.iff_cutoffs_scaled (W : AxisReadout Z B full arithmetic)
    (T : ℕ → ℕ → ℝ) (hlim : ∀ j, Tendsto (T j) atTop (𝓝 (arithmetic j))) :
    (∀ s, Z s → s.re = (1 : ℝ)/2) ↔
      ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop,
        ∃ᶠ N in atTop, B j * (full j - T j N) ≤ 1 + ε / B j := by
  constructor
  · intro h ε hε
    have hf := (W.iff_cutoffs T hlim).mp h
    refine (hf.and_eventually (W.grows.eventually (eventually_gt_atTop 0))).mono ?_
    intro j hj
    exact hj.1.mono fun _ hN => hN.trans
      (le_add_of_nonneg_right (div_nonneg hε.le hj.2.le))
  · intro h s hs
    by_contra hn
    obtain ⟨ε, hε, hex⟩ := W.eventual_scaled_excess hs hn
    obtain ⟨j, hj, hgt⟩ := ((h ε hε).and_eventually hex).exists
    exact hgt.not_ge (cutoff_bound (B := B) (full := full) T hlim j hj)

#print axioms AxisReadout.of_cutoffs
#print axioms AxisReadout.iff_cutoffs
#print axioms AxisReadout.iff_cutoffs_error
#print axioms AxisReadout.eventual_scaled_excess
#print axioms AxisReadout.iff_cutoffs_scaled

end Secondgen.Admission.OddURH

end
