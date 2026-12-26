import Spine.ConeDefs
import Spine.ConeIteration

/-! Compare normalized endpoint heights using the operator obtained
by subtracting its endpoint value and dividing by the eigenvalue. -/

namespace SteklovOdd

open Set

private noncomputable def centeredCone (A : C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ)) (p : ℝ) :
    C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ) where
  toFun w := p⁻¹ • (A w - A w 1 • (1 : C(ℝ, ℝ)))
  map_add' v w := by
    rw [map_add]
    apply ContinuousMap.ext
    intro x
    change p⁻¹ * (A v x + A w x - (A v 1 + A w 1) * 1) =
      p⁻¹ * (A v x - A v 1 * 1) + p⁻¹ * (A w x - A w 1 * 1)
    ring
  map_smul' c w := by
    rw [map_smul]
    apply ContinuousMap.ext
    intro x
    change p⁻¹ * (c * A w x - c * A w 1 * 1) = c * (p⁻¹ * (A w x - A w 1 * 1))
    ring

private theorem centeredCone_apply (A : C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ)) (p : ℝ)
    (w : C(ℝ, ℝ)) (x : ℝ) :
    centeredCone A p w x = p⁻¹ * (A w x - A w 1) := by
  change p⁻¹ * (A w x - A w 1 * 1) = _
  rw [mul_one]

private theorem centeredCone_falling {A : C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ)} {p : ℝ}
    (hp : 0 < p) (hA : ∀ w, Falling w → Falling (A w)) (w : C(ℝ, ℝ)) (hw : Falling w) :
    Falling (centeredCone A p w) := by
  have hm := (hA w hw).2
  constructor
  · intro x hx
    rw [centeredCone_apply]
    exact mul_nonneg (inv_pos.mpr hp).le (sub_nonneg.mpr (hm hx ⟨zero_le_one, le_rfl⟩ hx.2))
  · intro x hx y hy hxy
    rw [centeredCone_apply, centeredCone_apply]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (hm hx hy hxy) le_rfl) (inv_pos.mpr hp).le

private theorem cone_moment_upper {u w : C(ℝ, ℝ)} (hu : Falling u) (hw : Falling w) :
    moment u w ≤ u 0 * ∫ x in (0 : ℝ)..1, w x := by
  rw [moment_apply, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((u.continuous.mul w.continuous).intervalIntegrable _ _)
    ((continuous_const.mul w.continuous).intervalIntegrable _ _) ?_
  intro x hx
  exact mul_le_mul_of_nonneg_right (hu.2 ⟨le_rfl, zero_le_one⟩ hx hx.1) (hw.1 x hx)

private theorem cone_moment_nonneg {u : C(ℝ, ℝ)} (hu : Falling u)
    (w : C(ℝ, ℝ)) (hw : Falling w) : 0 ≤ moment u w := by
  rw [moment_apply]
  exact intervalIntegral.integral_nonneg zero_le_one fun x hx =>
    mul_nonneg (hu.1 x hx) (hw.1 x hx)

private theorem cone_moment_le_one {u v : C(ℝ, ℝ)}
    (hNu : moment u u = 1) (hNv : moment v v = 1) : moment u v ≤ 1 := by
  have h : 0 ≤ moment (u - v) (u - v) := by
    rw [moment_apply]
    exact intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => mul_self_nonneg _
  rw [map_sub, moment_comm (u - v) u, moment_comm (u - v) v, map_sub, map_sub,
    moment_comm v u, hNu, hNv] at h
  linarith only [h]

private theorem centeredCone_contracts {A : C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ)}
    {u : C(ℝ, ℝ)} {p : ℝ} (hp : 0 < p) (hu : Falling u) (hu1 : 0 < u 1)
    (hNu : moment u u = 1) (hA : ∀ w, Falling w → Falling (A w))
    (hSym : ∀ w, moment u (A w) = p * moment u w)
    (hpos : ∃ ε : ℝ, 0 < ε ∧ ∀ w, Falling w → ε * (∫ x in (0 : ℝ)..1, w x) ≤ A w 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ w, Falling w → moment u (centeredCone A p w) ≤ r * moment u w := by
  obtain ⟨ε, hε, hpos⟩ := hpos
  have hu0 := hu1.trans_le (hu.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one)
  have hδ := div_pos hε hu0
  have hμ : 0 < moment u (1 : C(ℝ, ℝ)) := by
    have h := cone_moment_upper hu hu
    rw [hNu] at h
    have hi := pos_of_mul_pos_right (zero_lt_one.trans_le h) hu0.le
    change 0 < ∫ x in (0 : ℝ)..1, u x * 1
    simpa only [mul_one] using hi
  let r := p⁻¹ * (p - ε / u 0 * moment u 1)
  have hr : r < 1 := by
    unfold r
    apply (inv_mul_lt_iff₀ hp).mpr
    rw [mul_one]
    exact sub_lt_self _ (mul_pos hδ hμ)
  have hdec (w : C(ℝ, ℝ)) (hw : Falling w) :
      moment u (centeredCone A p w) ≤ r * moment u w := by
    have h := mul_le_mul_of_nonneg_left (cone_moment_upper hu hw) hδ.le
    rw [← mul_assoc, div_mul_cancel₀ _ hu0.ne'] at h
    have hs := mul_le_mul_of_nonneg_right (h.trans (hpos w hw)) hμ.le
    change moment u (p⁻¹ • (A w - A w 1 • (1 : C(ℝ, ℝ)))) ≤ _
    rw [map_smul, smul_eq_mul, map_sub, map_smul, smul_eq_mul, hSym]
    unfold r
    rw [mul_assoc p⁻¹]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hp).le
    linarith only [hs]
  have h₀ := (cone_moment_nonneg hu _ (centeredCone_falling hp hA u hu)).trans (hdec u hu)
  rw [hNu, mul_one] at h₀
  exact ⟨r, h₀, hr, hdec⟩

private theorem centeredCone_residual {A : C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ)}
    {u v : C(ℝ, ℝ)} {p q : ℝ} (hp : 0 < p) (hqp : q ≤ p)
    (hv : Falling v) (hu1 : 0 < u 1) (hAu : A u = p • u)
    (hgap : MonotoneOn (fun x => A v x - q * v x) (Icc (0 : ℝ) 1)) :
    Falling ((v - (v 1 / u 1) • u) - centeredCone A p (v - (v 1 / u 1) • u)) := by
  let c := v 1 / u 1
  let f := v - c • u
  have he (x : ℝ) : p * (f - centeredCone A p f) x =
      (p - q) * v x - (A v x - q * v x) + A f 1 := by
    have hfx : A f x = A v x - c * (p * u x) := by
      unfold f
      rw [map_sub, map_smul, hAu] <;> rfl
    change p * (f x - centeredCone A p f x) = _
    rw [centeredCone_apply, mul_sub, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul, hfx]
    change p * (v x - c * u x) - _ = _
    ring
  have ha : AntitoneOn (f - centeredCone A p f) (Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    apply le_of_mul_le_mul_left _ hp
    rw [he y, he x]
    exact add_le_add (sub_le_sub (mul_le_mul_of_nonneg_left (hv.2 hx hy hxy)
      (sub_nonneg.mpr hqp)) (hgap hx hy hxy)) le_rfl
  have hz : (f - centeredCone A p f) 1 = 0 := by
    change v 1 - v 1 / u 1 * u 1 - centeredCone A p f 1 = 0
    simp only [centeredCone_apply, div_mul_cancel₀ _ hu1.ne', sub_self, mul_zero]
  exact ⟨fun x hx => hz.ge.trans (ha hx ⟨zero_le_one, le_rfl⟩ hx.2), ha⟩

theorem cone_endpoint_le {A : C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ)} {u v : C(ℝ, ℝ)} {p q : ℝ}
    (hp : 0 < p) (hqp : q ≤ p) (hu : Falling u) (hv : Falling v) (hu1 : 0 < u 1)
    (hNu : moment u u = 1) (hNv : moment v v = 1) (hAu : A u = p • u)
    (hA : ∀ w, Falling w → Falling (A w)) (hSym : ∀ w, moment u (A w) = p * moment u w)
    (hpos : ∃ ε : ℝ, 0 < ε ∧ ∀ w, Falling w → ε * (∫ x in (0 : ℝ)..1, w x) ≤ A w 1)
    (hgap : MonotoneOn (fun x => A v x - q * v x) (Icc (0 : ℝ) 1)) : v 1 ≤ u 1 := by
  obtain ⟨r, hr₀, hr₁, hdec⟩ := centeredCone_contracts hp hu hu1 hNu hA hSym hpos
  have hc := div_nonneg (hv.1 1 ⟨zero_le_one, le_rfl⟩) hu1.le
  exact (div_le_one hu1).mp (cone_iteration_le_one (centeredCone_falling hp hA)
    (cone_moment_nonneg hu) hr₀ hr₁ hdec hu hv hc
    (centeredCone_residual hp hqp hv hu1 hAu hgap) hNu (cone_moment_le_one hNu hNv))

end SteklovOdd
