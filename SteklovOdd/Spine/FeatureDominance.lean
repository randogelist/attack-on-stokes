import Spine.FeatureMax
import Spine.FoldFacts

/-! A falling feature eigenfunction of a strictly positive folded kernel
attains the unrestricted quadratic maximum. -/

namespace SteklovOdd

open Set

private theorem falling_eigen_endpoint {A : C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ)}
    {k : ℝ → ℝ} (hk : GoodFold k) (ha : RepresentsFold A k)
    {g : C(ℝ, ℝ)} {p : ℝ} (hp : 0 < p) (hg : A g = p • g)
    (hu : Falling g) (hn : moment g g = p) : 0 < g 1 := by
  have hb : moment g g ≤ g 0 * ∫ x in (0 : ℝ)..1, g x := by
    rw [moment_apply, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((g.continuous.mul g.continuous).intervalIntegrable _ _)
      ((continuous_const.mul g.continuous).intervalIntegrable _ _) ?_
    intro x hx
    exact mul_le_mul_of_nonneg_right (hu.2 ⟨le_rfl, zero_le_one⟩ hx hx.1) (hu.1 x hx)
  rw [hn] at hb
  have hi := pos_of_mul_pos_right (hp.trans_le hb) (hu.1 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨ε, hε, hrow⟩ := hk.row ha
  have h := (mul_pos hε hi).trans_le (hrow g hu)
  rw [hg] at h
  change 0 < p * g 1 at h
  exact pos_of_mul_pos_right h hp.le

/-- At a positive maximum of h/g, order preservation gives the
eigenvalue comparison without assuming that h has constant sign. -/
private theorem fold_ratio_compare {A : C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ)}
    {k : ℝ → ℝ} (hk : GoodFold k) (ha : RepresentsFold A k)
    {g h : C(ℝ, ℝ)} {p q : ℝ} (hg : A g = p • g) (hh : A h = q • h)
    (hgpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < g t) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hpos : 0 < h x) : q ≤ p := by
  have hc : ContinuousOn (fun t => h t / g t) (Icc (0 : ℝ) 1) :=
    h.continuous.continuousOn.div g.continuous.continuousOn fun t ht => (hgpos t ht).ne'
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ hc
  have htpos : 0 < h t / g t := (div_pos hpos (hgpos x hx)).trans_le (hmax hx)
  have ht' : 0 < h t := by
    simpa only [zero_mul] using (lt_div_iff₀ (hgpos t ht)).mp htpos
  obtain ⟨ε, hε, hlow⟩ := hk.lower
  have hcmp : A h t ≤ A ((h t / g t) • g) t := by
    rw [ha h t ht, ha _ t ht]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((foldIntegrand_continuous hk.cont h t).intervalIntegrable _ _)
      ((foldIntegrand_continuous hk.cont ((h t / g t) • g) t).intervalIntegrable _ _) ?_
    intro y hy
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hgpos y hy)).mp (hmax hy))
      (hε.le.trans (hlow t ht y hy))
  rw [hh, map_smul, hg] at hcmp
  change q * h t ≤ h t / g t * (p * g t) at hcmp
  rw [mul_left_comm, div_mul_cancel₀ _ (hgpos t ht).ne'] at hcmp
  exact le_of_mul_le_mul_right hcmp ht'

private theorem nonzero_of_moment_pos {h : C(ℝ, ℝ)} (hp : 0 < moment h h) :
    ∃ x ∈ Icc (0 : ℝ) 1, h x ≠ 0 := by
  by_contra hzero
  have he : moment h h = 0 := by
    rw [moment_apply]
    calc
      _ = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le zero_le_one] at hx
        have hx₀ : h x = 0 := by
          by_contra hn
          exact hzero ⟨x, hx, hn⟩
        exact mul_eq_zero_of_left hx₀ _
      _ = 0 := by simp
  exact hp.ne' he

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem feature_profile_eigen (X : C(ℝ, E)) {c : E} {p : ℝ}
    (he : featureH X c = p • c) : featureA X (featureV X c) = p • featureV X c := by
  change featureV X (featureH X c) = _
  rw [he, map_smul]

theorem feature_dominance (X : C(ℝ, E)) {k : ℝ → ℝ}
    (hk : GoodFold k) (ha : RepresentsFold (featureA X) k) {c : E} {p : ℝ}
    (hp : 0 < p) (he : featureH X c = p • c) (hu : Falling (featureV X c))
    (hn : moment (featureV X c) (featureV X c) = p) :
    0 < featureV X c 1 ∧ ∀ d : E, inner ℝ d (featureH X d) ≤ p * ‖d‖ ^ 2 := by
  have hg := feature_profile_eigen X he
  have hg₁ := falling_eigen_endpoint hk ha hp hg hu hn
  have hgpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < featureV X c t :=
    hg₁.trans_le (hu.2 ht ⟨zero_le_one, le_rfl⟩ ht.2)
  have hc : 0 < inner ℝ c (featureH X c) := by rw [inner_featureH, hn]; exact hp
  obtain ⟨d, q, hd, hq, hed, hb⟩ := maximum_eigenpair (featureH X)
    (featureH_symm X) (featureH_psd X) ⟨c, hc⟩
  have hdpos : 0 < moment (featureV X d) (featureV X d) := by
    rw [← inner_featureH, hed, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hd, one_pow, mul_one]
    exact hq
  obtain ⟨x, hx, hne⟩ := nonzero_of_moment_pos hdpos
  have hh := feature_profile_eigen X hed
  have hqp : q ≤ p := by
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hneg' : featureA X (-featureV X d) = q • (-featureV X d) := by
        rw [map_neg, hh, smul_neg]
      exact fold_ratio_compare hk ha hg hneg' hgpos hx (neg_pos.mpr hneg)
    · exact fold_ratio_compare hk ha hg hh hgpos hx hpos
  exact ⟨hg₁, fun v => (hb v).trans (mul_le_mul_of_nonneg_right hqp (sq_nonneg _))⟩

end SteklovOdd
