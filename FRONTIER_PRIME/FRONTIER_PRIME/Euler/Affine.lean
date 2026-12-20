import FRONTIER_PRIME.Expanded
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Liouville

/-! A one-sided subquadratic bound along arbitrarily large disks forces
the logarithm of the zero-free quotient to be affine. -/
namespace FrontierPrime.Expanded
set_option autoImplicit false

def SubquadraticRealPart (g : ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ r : ℝ, 0 < r → ∃ R : ℝ, r ≤ R ∧
    ∀ z : ℂ, ‖z‖ < 4 * R → (g z - g 0).re ≤ ε * R^2

private theorem second_deriv_zero {f : ℂ → ℂ} (hd : Differentiable ℂ f)
    (h0 : f 0 = 0) (hg : SubquadraticRealPart f) (z : ℂ) :
    deriv (deriv f) z = 0 := by
  by_contra hn
  let ε := ‖deriv (deriv f) z‖ / 8
  have he : 0 < ε := div_pos (norm_pos_iff.mpr hn) (by norm_num)
  obtain ⟨R, hR, hbound⟩ := hg ε he (‖z‖ + 1) (by positivity)
  have hr : 0 < R := lt_of_lt_of_le (by positivity) hR
  let M := ε * R ^ 2
  have hm : 0 < M := by unfold M; positivity
  have hmap : Set.MapsTo f (Metric.ball 0 (4 * R)) {x : ℂ | x.re ≤ M} := by
    intro w hw
    have h := hbound w (by simpa only [Metric.mem_ball, dist_zero_right] using hw)
    rw [h0, sub_zero] at h
    exact h
  have hc : ∀ w ∈ Metric.sphere z R, ‖f w‖ ≤ 2 * M := by
    intro w hw
    have hwz : ‖w - z‖ = R := mem_sphere_iff_norm.mp hw
    have hle : ‖w‖ ≤ 2 * R := by linarith only [norm_le_norm_sub_add w z, hwz, hR]
    have hlt : ‖w‖ < 4 * R := by linarith only [hle, hr]
    refine (Complex.borelCaratheodory_zero hm hd.differentiableOn hmap
      (by positivity) (by simpa only [Metric.mem_ball, dist_zero_right] using hlt) h0).trans ?_
    apply (div_le_iff₀ (by linarith only [hlt] : 0 < 4 * R - ‖w‖)).mpr
    exact mul_le_mul_of_nonneg_left (by linarith only [hle]) (by positivity)
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    2 hr hd.diffContOnCl hc
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one] at h
  have hh : ‖deriv (deriv f) z‖ ≤ 4 * ε := by
    refine h.trans_eq ?_
    norm_num [M, Nat.factorial]
    field_simp <;> ring
  unfold ε at hh
  linarith only [hh, norm_pos_iff.mpr hn]

theorem affine_of_subquadratic {g : ℂ → ℂ} (hd : Differentiable ℂ g)
    (hg : SubquadraticRealPart g) : ∀ z : ℂ, g z = g 0 + z * deriv g 0 := by
  let f := fun z => g z - g 0
  have h0 : f 0 = 0 := sub_self _
  have hf : Differentiable ℂ f := hd.sub_const _
  have hb : SubquadraticRealPart f := by
    intro ε he r hr
    obtain ⟨R,hR,h⟩ := hg ε he r hr
    refine ⟨R,hR, fun z hz => ?_⟩
    rw [h0, sub_zero]
    exact h z hz
  have he : deriv f = deriv g := by
    funext z
    exact ((hd z).hasDerivAt.sub_const (g 0)).deriv
  have h2 := second_deriv_zero hf h0 hb
  rw [he] at h2
  have h1 := is_const_of_deriv_eq_zero hd.deriv h2
  let H := fun z => g z - z * deriv g 0
  have hh (z : ℂ) : HasDerivAt H 0 z := by
    have h := (hd z).hasDerivAt.sub (hasDerivAt_mul_const (deriv g 0) (x := z))
    rw [h1 z 0, sub_self] at h
    exact h
  intro z
  have h := is_const_of_deriv_eq_zero (f := H) (fun w => (hh w).differentiableAt)
    (fun w => (hh w).deriv) z 0
  unfold H at h
  rw [zero_mul, sub_zero] at h
  exact sub_eq_iff_eq_add.mp h

end FrontierPrime.Expanded
