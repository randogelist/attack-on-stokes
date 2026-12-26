import Spine.FeatureMap
import Spine.ConeMaximum

/-! A falling feature eigenfunction from positivity at the right endpoint. -/

namespace SteklovOdd

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem feature_positive_trial (X : C(ℝ, E))
    (hA : ∀ w, Falling w → Falling (featureA X w))
    (hpos : ∃ ε : ℝ, 0 < ε ∧ ∀ w, Falling w →
      ε * (∫ x in (0 : ℝ)..1, w x) ≤ featureA X w 1) :
    ∃ c, Falling (featureV X c) ∧ 0 < inner ℝ c (featureH X c) := by
  obtain ⟨ε, hε, hpos⟩ := hpos
  have h₁ : Falling (1 : C(ℝ, ℝ)) :=
    ⟨fun _ _ => zero_le_one, fun _ _ _ _ _ => le_rfl⟩
  let c := featureT X 1
  let v := featureV X c
  have hv : Falling v := hA 1 h₁
  have h₀ : ε ≤ v 1 := by
    have h := hpos 1 h₁
    change ε * (∫ _x in (0 : ℝ)..1, (1 : ℝ)) ≤ v 1 at h
    simpa using h
  refine ⟨c, hv, ?_⟩
  rw [inner_featureH, moment_apply]
  have hsq : (∫ _x in (0 : ℝ)..1, ε * ε) ≤ ∫ x in (0 : ℝ)..1, v x * v x := by
    refine intervalIntegral.integral_mono_on zero_le_one (continuous_const.intervalIntegrable _ _)
      ((v.continuous.mul v.continuous).intervalIntegrable _ _) ?_
    intro x hx
    have he := h₀.trans (hv.2 hx ⟨zero_le_one, le_rfl⟩ hx.2)
    exact mul_le_mul he he hε.le (hv.1 x hx)
  have hp : ε * ε ≤ ∫ x in (0 : ℝ)..1, v x * v x := by simpa using hsq
  exact (mul_pos hε hε).trans_le hp

theorem feature_maximum (X : C(ℝ, E))
    (hA : ∀ w, Falling w → Falling (featureA X w))
    (hpos : ∃ ε : ℝ, 0 < ε ∧ ∀ w, Falling w →
      ε * (∫ x in (0 : ℝ)..1, w x) ≤ featureA X w 1) :
    ∃ (c : E) (p : ℝ), ‖c‖ = 1 ∧ 0 < p ∧ featureH X c = p • c ∧
      Falling (featureV X c) ∧ moment (featureV X c) (featureV X c) = p := by
  have hsmul (r : ℝ) (hr : 0 < r) (c : E) (hc : Falling (featureV X c)) :
      Falling (featureV X (r • c)) := by
    rw [map_smul]
    constructor
    · intro x hx
      exact mul_nonneg hr.le (hc.1 x hx)
    · intro x hx y hy hxy
      exact mul_le_mul_of_nonneg_left (hc.2 hx hy hxy) hr.le
  have hmap (c : E) (hc : Falling (featureV X c)) :
      Falling (featureV X (featureH X c)) := hA _ hc
  obtain ⟨c, p, hc, hnorm, hp, he, _⟩ := cone_maximum_eigenpair (featureH X)
    (fun c => Falling (featureV X c)) hsmul (isClosed_falling_featureV X) hmap
    (featureH_symm X) (featureH_psd X) (feature_positive_trial X hA hpos)
  refine ⟨c, p, hnorm, hp, he, hc, ?_⟩
  rw [← inner_featureH, he, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hnorm, one_pow, mul_one]

end SteklovOdd
