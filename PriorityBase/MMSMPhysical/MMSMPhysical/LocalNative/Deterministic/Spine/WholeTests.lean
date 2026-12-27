import MMSMPhysical.LocalNative.main
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
D05. Scalar tests determine a Lipschitz bound in the Hilbert space.
Once the force is continuous the same estimate, centered at its value at
the base point, identifies the strong derivative including the right trace.
-/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace MMSMPhysical.LocalNative.Deterministic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure WeakTrace (V F : ℝ → E) (H : ℝ) (T : Set E) : Prop where
  dense : Dense T
  bounded : ∀ R ∈ Ioo (0 : ℝ) H, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) R, ‖F t‖ ≤ C
  pair : ∀ z ∈ T, ContinuousOn (fun t => ⟪V t, z⟫_ℝ) (Ico 0 H)
  slope : ∀ z ∈ T, ∀ t ∈ Ioo (0 : ℝ) H,
    HasDerivAt (fun r => ⟪V r, z⟫_ℝ) ⟪F t, z⟫_ℝ t

namespace WeakTrace
variable {V F : ℝ → E} {H : ℝ} {T : Set E}

private theorem secant_pair (h : WeakTrace V F H T) {s t : ℝ}
    (hs : s ∈ Ico (0 : ℝ) H) (ht : t ∈ Ico (0 : ℝ) H)
    (hlt : s < t) (z : E) (hz : z ∈ T) :
    ∃ r ∈ Ioo s t, ⟪(t - s)⁻¹ • (V t - V s), z⟫_ℝ = ⟪F r, z⟫_ℝ := by
  obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope
    (fun x => ⟪V x, z⟫_ℝ) (fun x => ⟪F x, z⟫_ℝ) hlt
    ((h.pair z hz).mono (fun x hx => ⟨hs.1.trans hx.1, hx.2.trans_lt ht.2⟩))
    (fun x hx => h.slope z hz x ⟨hs.1.trans_lt hx.1, hx.2.trans ht.2⟩)
  refine ⟨r, hr, ?_⟩
  rw [real_inner_smul_left, inner_sub_left, he, div_eq_mul_inv, mul_comm]

/-- A distinct intermediate point is allowed for each scalar test. -/
theorem secant_bound (h : WeakTrace V F H T) {s t : ℝ}
    (hs : s ∈ Ico (0 : ℝ) H) (ht : t ∈ Ico (0 : ℝ) H) (hne : t ≠ s)
    (a : E) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ r ∈ Ioo (min s t) (max s t), ‖F r - a‖ ≤ C) :
    ‖(t - s)⁻¹ • (V t - V s) - a‖ ≤ C := by
  let w := (t - s)⁻¹ • (V t - V s) - a
  have htst : T ⊆ {z : E | |⟪w, z⟫_ℝ| ≤ C * ‖z‖} := by
    intro z hz
    have ex : ∃ r ∈ Ioo (min s t) (max s t), ⟪w, z⟫_ℝ = ⟪F r - a, z⟫_ℝ := by
      dsimp only [w]
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · obtain ⟨r, hr, he⟩ := h.secant_pair ht hs hlt z hz
        rw [min_eq_right hlt.le, max_eq_left hlt.le]
        refine ⟨r, hr, ?_⟩
        rw [← neg_sub s t, ← neg_sub (V s) (V t), inv_neg, neg_smul, smul_neg,
          neg_neg, inner_sub_left, he, inner_sub_left]
      · obtain ⟨r, hr, he⟩ := h.secant_pair hs ht hlt z hz
        rw [min_eq_left hlt.le, max_eq_right hlt.le]
        refine ⟨r, hr, ?_⟩
        rw [inner_sub_left, he, inner_sub_left]
    obtain ⟨r, hr, he⟩ := ex
    change |⟪w, z⟫_ℝ| ≤ C * ‖z‖
    rw [he]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hb r hr) (norm_nonneg _))
  have he : IsClosed {z : E | |⟪w, z⟫_ℝ| ≤ C * ‖z‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hw : |⟪w, w⟫_ℝ| ≤ C * ‖w‖ := closure_minimal htst he (h.dense w)
  rw [real_inner_self_eq_norm_mul_norm, abs_of_nonneg (by positivity)] at hw
  change ‖w‖ ≤ C
  rcases (norm_nonneg w).eq_or_lt with heq | hp
  · exact heq.symm.le.trans hc
  · exact le_of_mul_le_mul_right hw hp

theorem continuous (h : WeakTrace V F H T) : ContinuousOn V (Ico 0 H) := by
  intro s hs
  obtain ⟨R, hsR, hRH⟩ := exists_between hs.2
  obtain ⟨C, hC, hB⟩ := h.bounded R ⟨hs.1.trans_lt hsR, hRH⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨min (R - s) (ε / (C + 1)), lt_min (sub_pos.mpr hsR) (by positivity), ?_⟩
  intro t ht hd
  by_cases hne : t = s
  · simpa [hne] using hε
  rw [Real.dist_eq, lt_min_iff] at hd
  have htR : t < R := by linarith [le_abs_self (t - s), hd.1]
  have hb := h.secant_bound hs ht hne 0 hC (fun r hr => by
    rw [sub_zero]
    exact hB r ⟨(le_min hs.1 ht.1).trans hr.1.le, hr.2.le.trans (max_le hsR.le htR.le)⟩)
  rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_le_iff₀
    (abs_pos.mpr (sub_ne_zero.mpr hne))] at hb
  rw [dist_eq_norm]
  exact lt_of_le_of_lt hb ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (abs_nonneg _)).trans_lt ((lt_div_iff₀ (by positivity : 0 < C + 1)).mp hd.2))

theorem derivativeWithin (h : WeakTrace V F H T) (hc : ContinuousOn F (Ico 0 H))
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) H) : HasDerivWithinAt V (F s) (Ici 0) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hF⟩ := Metric.continuousWithinAt_iff.mp (hc s hs) (ε / 2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs.2),
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s hδ)] with t ht htH hts
  have ht' : t ∈ Ico (0 : ℝ) H := ⟨ht.1, htH⟩
  have hne : t ≠ s := ht.2
  rw [dist_eq_norm, slope_def_module]
  refine lt_of_le_of_lt (h.secant_bound hs ht' hne (F s) (half_pos hε).le ?_)
    (half_lt_self hε)
  intro r hr
  have hr' : r ∈ Ico (0 : ℝ) H :=
    ⟨(le_min hs.1 ht'.1).trans hr.1.le, hr.2.trans (max_lt hs.2 ht'.2)⟩
  have hd : dist t s < δ := hts
  have he : dist r s < δ := by
    rw [Real.dist_eq, abs_lt] at hd ⊢
    rcases le_total s t with hst | hst
    · rw [min_eq_left hst, max_eq_right hst] at hr
      constructor <;> linarith [hr.1, hr.2]
    · rw [min_eq_right hst, max_eq_left hst] at hr
      constructor <;> linarith [hr.1, hr.2]
  rw [← dist_eq_norm]
  exact (hF hr' he).le

end WeakTrace
end MMSMPhysical.LocalNative.Deterministic
end
