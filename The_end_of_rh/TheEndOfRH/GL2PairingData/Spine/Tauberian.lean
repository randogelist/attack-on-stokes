import TheEndOfRH.GL2AdjointMismatchImprovement.Native

/-!
BX04. The input is a smoothed boundary theorem. It contains no limit
of unsmoothed partial sums. The same positive coefficient sequence is
tested with probability kernels on multiplicative displacements.
-/
set_option autoImplicit false
noncomputable section
namespace GL2PairingData
open GL2Improvement GL2Improvement.Boundary Filter MeasureTheory
open scoped Topology

namespace Tauberian

def average (c : ℕ → ℝ) (μ : Measure ℝ) (X : ℝ) : ℝ :=
  ∫ u, partialMean c (X * u) ∂μ

/-- In logarithmic coordinates these are pushforwards by exp of
unit-mass positive Fourier test kernels. The measure is fixed as X grows. -/
structure Kernel (c : ℕ → ℝ) (m a b ε : ℝ) where
  μ : Measure ℝ
  prob : IsProbabilityMeasure μ
  near : 1 - ε ≤ μ.real (Set.Icc a b)
  far : μ.real ((Set.Icc a b)ᶜ) ≤ ε
  integrable : ∀ X : ℝ, 0 < X → Integrable (fun u => partialMean c (X * u)) μ
  smooth : Tendsto (average c μ) atTop (𝓝 m)

def Smoothing (c : ℕ → ℝ) (m : ℝ) : Prop :=
  ∀ a b ε : ℝ, 0 < a → a < b → 0 < ε → Nonempty (Kernel c m a b ε)

private def total (c : ℕ → ℝ) (X : ℝ) : ℝ := ∑ n ∈ Finset.range ⌊X⌋₊, c n

variable {c : ℕ → ℝ} {m b ε X u : ℝ}

private theorem total_nonneg (hc : ∀ n, 0 ≤ c n) (x : ℝ) : 0 ≤ total c x :=
  Finset.sum_nonneg fun n _ => hc n

private theorem total_mono (hc : ∀ n, 0 ≤ c n) : Monotone (total c) := by
  intro x y hxy
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.floor_mono hxy))
    (fun n _ _ => hc n)

private theorem below_one (c : ℕ → ℝ) (x : ℝ) (hx : x < 1) : partialMean c x = 0 := by
  simp [partialMean, Nat.floor_eq_zero.mpr hx]

private theorem mean_nonneg (hc : ∀ n, 0 ≤ c n) (x : ℝ) : 0 ≤ partialMean c x := by
  rcases lt_or_ge x 1 with hx | hx
  · exact (below_one c x hx).symm.le
  · exact div_nonneg (total_nonneg hc x) (zero_le_one.trans hx)

/-- The numerator is monotone, even though its normalization need not be. -/
private theorem right_window (hc : ∀ n, 0 ≤ c n) (hx : 0 < X)
    (hu : u ∈ Set.Icc (1 : ℝ) b) :
    partialMean c X / b ≤ partialMean c (X * u) := by
  have hu0 := zero_lt_one.trans_le hu.1
  change total c X / X / b ≤ total c (X * u) / (X * u)
  rw [div_div]
  exact (div_le_div_of_nonneg_left (total_nonneg hc X) (mul_pos hx hu0)
    (mul_le_mul_of_nonneg_left hu.2 hx.le)).trans
    (div_le_div_of_nonneg_right
      (total_mono hc (le_mul_of_one_le_right hx.le hu.1)) (mul_pos hx hu0).le)

private theorem left_window (hc : ∀ n, 0 ≤ c n) (hx : 0 < X) (hb : 0 < b)
    (hu : u ∈ Set.Icc b⁻¹ (1 : ℝ)) :
    partialMean c (X * u) ≤ b * partialMean c X := by
  have hu0 := (inv_pos.mpr hb).trans_le hu.1
  have hbu : 1 ≤ u * b :=
    (div_le_iff₀ hb).mp (by rw [one_div]; exact hu.1)
  change total c (X * u) / (X * u) ≤ b * (total c X / X)
  refine (div_le_div_of_nonneg_right
    (total_mono hc (mul_le_of_le_one_right hx.le hu.2)) (mul_pos hx hu0).le).trans ?_
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (mul_pos hx hu0) hx).mpr
  have ht := mul_le_mul_of_nonneg_left hbu (mul_nonneg (total_nonneg hc X) hx.le)
  linarith only [ht]

theorem forward (K : Kernel c m 1 b ε) (hc : ∀ n, 0 ≤ c n) (hx : 0 < X)
    (hb : 0 < b) :
    (1 - ε) * (partialMean c X / b) ≤ average c K.μ X := by
  letI : IsProbabilityMeasure K.μ := K.prob
  let p := partialMean c X / b
  have hs : MeasurableSet (Set.Icc (1 : ℝ) b) := measurableSet_Icc
  have h0 := div_nonneg (mean_nonneg hc X) hb.le
  refine (mul_le_mul_of_nonneg_right K.near h0).trans ?_
  change K.μ.real (Set.Icc 1 b) * p ≤ _
  rw [← smul_eq_mul, ← integral_indicator_const p hs]
  apply integral_mono ((integrable_const p).indicator hs) (K.integrable X hx)
  intro u
  by_cases hu : u ∈ Set.Icc (1 : ℝ) b
  · rw [Set.indicator_of_mem hu]
    exact right_window hc hx hu
  · rw [Set.indicator_of_notMem hu]
    exact mean_nonneg hc _

theorem backward (K : Kernel c m b⁻¹ 1 ε) (hc : ∀ n, 0 ≤ c n) (hx : 0 < X)
    (hb : 0 < b) {B : ℝ} (hB : 0 ≤ B) (bounded : ∀ x, partialMean c x ≤ B) :
    average c K.μ X ≤ b * partialMean c X + ε * B := by
  letI : IsProbabilityMeasure K.μ := K.prob
  let S := (Set.Icc b⁻¹ (1 : ℝ))ᶜ
  let p := b * partialMean c X
  have hs : MeasurableSet S := measurableSet_Icc.compl
  have hp : 0 ≤ p := mul_nonneg hb.le (mean_nonneg hc X)
  have hcst : Integrable (fun _ : ℝ => p) K.μ := integrable_const _
  have hind : Integrable (S.indicator (fun _ : ℝ => B)) K.μ :=
    (integrable_const B).indicator hs
  calc
    _ ≤ ∫ u, p + S.indicator (fun _ => B) u ∂K.μ := by
      apply integral_mono (K.integrable X hx) (hcst.add hind)
      intro u
      change partialMean c (X * u) ≤ p + S.indicator (fun _ => B) u
      by_cases hu : u ∈ Set.Icc b⁻¹ (1 : ℝ)
      · rw [Set.indicator_of_notMem (show u ∉ S from fun h => h hu), add_zero]
        exact left_window hc hx hb hu
      · rw [Set.indicator_of_mem (show u ∈ S from hu)]
        exact (bounded _).trans (le_add_of_nonneg_left hp)
    _ = p + K.μ.real S * B := by
      rw [integral_add hcst hind, integral_indicator_const B hs, integral_const,
        isProbabilityMeasure_iff_real.mp K.prob, one_smul, smul_eq_mul]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right K.far hB)

private theorem pick {f : ℝ → ℝ} (hf : Continuous f) (h : 0 < f 1) :
    ∃ b : ℝ, 1 < b ∧ b < 2 ∧ 0 < f b := by
  have ht : Tendsto f (𝓝[>] 1) (𝓝 (f 1)) :=
    (hf.tendsto 1).mono_left nhdsWithin_le_nhds
  have hi : Tendsto (fun b : ℝ => b) (𝓝[>] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hh : ∀ᶠ b : ℝ in 𝓝[>] 1, 1 < b ∧ b < 2 ∧ 0 < f b := by
    filter_upwards [self_mem_nhdsWithin, (tendsto_order.1 hi).2 2 (by norm_num),
      (tendsto_order.1 ht).1 0 h] with b hb hb' hfb
    exact ⟨hb,hb',hfb⟩
  exact hh.exists

theorem upper (hc : ∀ n, 0 ≤ c n) (S : Smoothing c m) (a : ℝ) (ha : m < a) :
    ∀ᶠ X in atTop, partialMean c X < a := by
  obtain ⟨b,hb,hb',hgap⟩ := pick (f := fun t => (1 - (t-1)) * a - m * t)
    (by fun_prop) (by linarith)
  have hb0 := zero_lt_one.trans hb
  obtain ⟨K⟩ := S 1 b (b-1) zero_lt_one hb (sub_pos.mpr hb)
  have hm : m < (1 - (b-1)) * (a / b) := by
    rw [← mul_div_assoc]
    exact (lt_div_iff₀ hb0).mpr (by linarith only [hgap])
  filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_order.1 K.smooth).2 _ hm]
    with X hx hX
  by_contra! h
  have he := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h hb0.le)
    (show 0 ≤ 1 - (b-1) by linarith only [hb'])
  exact (not_lt_of_ge (he.trans (forward K hc hx hb0))) hX

theorem bounded_mean (hc : ∀ n, 0 ≤ c n) (S : Smoothing c m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, partialMean c x ≤ B := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (upper hc S (m+1) (by linarith))
  refine ⟨max (m+1) (total c N), (total_nonneg hc N).trans (le_max_right _ _), ?_⟩
  intro x
  rcases le_or_gt N x with hx | hx
  · exact (hN x hx).le.trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  rcases lt_or_ge x 1 with h | h
  · rw [below_one c x h]
    exact total_nonneg hc N
  · exact (div_le_self (total_nonneg hc x) h).trans (total_mono hc hx.le)

theorem squeeze (hc : ∀ n, 0 ≤ c n) (S : Smoothing c m) :
    Tendsto (partialMean c) atTop (𝓝 m) := by
  obtain ⟨B,hB,hbounded⟩ := bounded_mean hc S
  refine tendsto_order.2 ⟨?_,upper hc S⟩
  intro a ha
  obtain ⟨b,hb,_,hgap⟩ := pick (f := fun t => m - (t*a + (t-1)*B))
    (by fun_prop) (by linarith)
  have hb0 := zero_lt_one.trans hb
  obtain ⟨K⟩ := S b⁻¹ 1 (b-1) (inv_pos.mpr hb0)
    (inv_lt_one_of_one_lt₀ hb) (sub_pos.mpr hb)
  have hm : b*a + (b-1)*B < m := sub_pos.mp hgap
  filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_order.1 K.smooth).1 _ hm]
    with X hx hX
  by_contra! h
  have he := add_le_add (mul_le_mul_of_nonneg_left h hb0.le) (le_refl ((b-1)*B))
  exact (not_lt_of_ge ((backward K hc hx hb0 hB hbounded).trans he)) hX

end Tauberian

/-- Remaining Fourier input for BX04. For every interval of positive
multiplicative displacements, smoothed means tend to the residue under
a probability law concentrated arbitrarily strongly on that interval. -/
def SmoothingInput : Prop :=
  ∀ (c : ℕ → ℝ) (H : ℂ → ℂ) (m : ℝ),
    (∀ n, 0 ≤ c n) → Expansion c H → 0 < m →
    PoleAt H 0 m → (∀ t : ℝ, t ≠ 0 → PoleAt H t 0) →
    Tauberian.Smoothing c m

theorem BX04 (h : SmoothingInput) : WienerIkehara := by
  intro c H m hc hexp hm horigin hother
  exact Tauberian.squeeze hc (h c H m hc hexp hm horigin hother)

end GL2PairingData
end
