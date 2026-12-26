import Spine.ConeDefs
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-! A quadratic maximum on an invariant cone gives an eigenvector.
The cone need only be closed and invariant under positive rescaling. -/

namespace SteklovOdd

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At a unit vector of positive Rayleigh quotient, it suffices to compare
the quotient with the value at its image under the operator. -/
private theorem eigen_of_image_bound (A : E →ₗ[ℝ] E)
    (hsymm : ∀ v w, inner ℝ (A v) w = inner ℝ v (A w))
    (hpsd : ∀ v, 0 ≤ inner ℝ v (A v))
    {u : E} {r : ℝ} (hu : ‖u‖ = 1) (hr : 0 < r)
    (he : inner ℝ u (A u) = r)
    (hbound : inner ℝ (A u) (A (A u)) ≤ r * ‖A u‖ ^ 2) :
    A u = r • u := by
  have hp := hpsd (A u - r • u)
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, ← hsymm u (A u), real_inner_self_eq_norm_sq, he] at hp
  have hn : ‖A u‖ ^ 2 ≤ r ^ 2 := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [hp, hbound]
  have hid : ‖A u - r • u‖ ^ 2 = ‖A u‖ ^ 2 - r ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm u (A u), he, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hu]
    ring
  have hz : ‖A u - r • u‖ ^ 2 = 0 :=
    le_antisymm (hid.trans_le (sub_nonpos.mpr hn)) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))

variable [FiniteDimensional ℝ E]

theorem cone_maximum_eigenpair (A : E →ₗ[ℝ] E) (P : E → Prop)
    (hsmul : ∀ (c : ℝ), 0 < c → ∀ v, P v → P (c • v))
    (hclosed : IsClosed {v | P v}) (hmap : ∀ v, P v → P (A v))
    (hsymm : ∀ v w, inner ℝ (A v) w = inner ℝ v (A w))
    (hpsd : ∀ v, 0 ≤ inner ℝ v (A v))
    (hpos : ∃ x, P x ∧ 0 < inner ℝ x (A x)) :
    ∃ (u : E) (r : ℝ), P u ∧ ‖u‖ = 1 ∧ 0 < r ∧ A u = r • u ∧
      ∀ v, P v → inner ℝ v (A v) ≤ r * ‖v‖ ^ 2 := by
  obtain ⟨x, hx, hp⟩ := hpos
  have hx₀ : x ≠ 0 := by
    intro he
    subst x
    simp at hp
  let S := Metric.sphere (0 : E) 1 ∩ {v | P v}
  have compact : IsCompact S := (isCompact_sphere (0 : E) 1).inter_right hclosed
  have unit (v : E) (hv : P v) (hv₀ : v ≠ 0) : ‖v‖⁻¹ • v ∈ S := by
    have hn := norm_pos_iff.mpr hv₀
    refine ⟨?_, hsmul _ (inv_pos.mpr hn) v hv⟩
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have hc : Continuous (fun v => inner ℝ v (A v)) :=
    continuous_id.inner A.continuous_of_finiteDimensional
  obtain ⟨u, huS, hmax⟩ := compact.exists_isMaxOn ⟨‖x‖⁻¹ • x, unit x hx hx₀⟩ hc.continuousOn
  have hu : ‖u‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_eq_norm, sub_zero] using huS.1
  have hub (v : E) (hv : P v) :
      inner ℝ v (A v) ≤ inner ℝ u (A u) * ‖v‖ ^ 2 := by
    by_cases hv₀ : v = 0
    · subst v
      simp
    have h := hmax (unit v hv hv₀)
    change inner ℝ (‖v‖⁻¹ • v) (A (‖v‖⁻¹ • v)) ≤ inner ℝ u (A u) at h
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
      inv_pow, mul_comm, ← div_eq_mul_inv] at h
    exact (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hv₀) 2)).mp h
  have hr : 0 < inner ℝ u (A u) :=
    pos_of_mul_pos_left (hp.trans_le (hub x hx)) (sq_nonneg _)
  exact ⟨u, inner ℝ u (A u), huS.2, hu, hr,
    eigen_of_image_bound A hsymm hpsd hu hr rfl (hub _ (hmap _ huS.2)), hub⟩

theorem maximum_eigenpair (A : E →ₗ[ℝ] E)
    (hsymm : ∀ v w, inner ℝ (A v) w = inner ℝ v (A w))
    (hpsd : ∀ v, 0 ≤ inner ℝ v (A v))
    (hpos : ∃ x, 0 < inner ℝ x (A x)) :
    ∃ (u : E) (r : ℝ), ‖u‖ = 1 ∧ 0 < r ∧ A u = r • u ∧
      ∀ v, inner ℝ v (A v) ≤ r * ‖v‖ ^ 2 := by
  obtain ⟨x, hx⟩ := hpos
  obtain ⟨u, r, _, hu, hr, he, hb⟩ := cone_maximum_eigenpair A (fun _ => True)
    (fun _ _ _ _ => trivial) isClosed_univ (fun _ _ => trivial)
    hsymm hpsd ⟨x, trivial, hx⟩
  exact ⟨u, r, hu, hr, he, fun v => hb v trivial⟩

end SteklovOdd
