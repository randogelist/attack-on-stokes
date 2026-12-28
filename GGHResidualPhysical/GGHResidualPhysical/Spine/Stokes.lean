import GGHResidualCH.main

/-!
# BX04–BX05. From the linear energy estimate to the local fixed point

Here E represents the continuous trace space and X the square-integrable
forcing space on a single segment. The last theorem takes a linear solution
operator and a bilinear convection operator with their norm estimates.
The operators themselves must come from the periodic construction.
-/
noncomputable section
namespace GGHResidualPhysical.Stokes
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

def coeff (ν : ℝ) : ℝ := Real.sqrt (2 / ν)
def radius (ν M F : ℝ) : ℝ := 2 * (1 + M + coeff ν * F)
def step (ν K M F : ℝ) : ℝ :=
  min 1 (((4 * coeff ν * K * radius ν M F)⁻¹)^2)

variable {ν K M F b : ℝ}

theorem coeff_pos (hν : 0 < ν) : 0 < coeff ν :=
  Real.sqrt_pos.mpr (div_pos two_pos hν)

theorem radius_pos (hM : 0 ≤ M) (hF : 0 ≤ F) (ν : ℝ) :
    0 < radius ν M F := by
  unfold radius coeff
  positivity

theorem step_pos (hν : 0 < ν) (hK : 0 < K) (hM : 0 ≤ M) (hF : 0 ≤ F) :
    0 < step ν K M F := by
  have hc := coeff_pos hν
  have hR := radius_pos hM hF ν
  unfold step
  exact lt_min zero_lt_one (by positivity)

/-- Young absorption at the s-level. Here d is the derivative of the
square of the H norm, w the W norm and g the Z norm of the force. -/
theorem bx04_absorb (hν : 0 < ν) {d w g : ℝ} (h : d + ν*w^2 ≤ 2*g*w) :
    d + ν/2*w^2 ≤ 2/ν*g^2 := by
  apply (mul_le_mul_iff_right₀ hν).mp
  rw [← mul_assoc ν (2/ν) _, mul_div_cancel₀ _ hν.ne']
  nlinarith only [mul_le_mul_of_nonneg_left h hν.le, sq_nonneg (ν*w - 2*g)]

/-- Equation (9), after integration of the previous inequality. -/
theorem bx04_trace (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) {u w : ℝ}
    (h : u^2 + ν/2*w^2 ≤ M^2 + (2/ν)*F^2) :
    u ≤ M + coeff ν * F := by
  have hc := coeff_pos hν
  have hs : coeff ν ^ 2 = 2/ν := Real.sq_sqrt (div_nonneg two_pos.le hν.le)
  have he : u^2 ≤ (M + coeff ν * F)^2 := by
    rw [add_sq, mul_pow, hs]
    linarith only [h, show 0 ≤ ν/2*w^2 by positivity,
      show 0 ≤ 2*M*(coeff ν*F) by positivity]
  have hu := Real.sqrt_le_sqrt he
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity : 0 ≤ M + coeff ν * F)] at hu
  exact (le_abs_self u).trans hu

theorem small_factor (hν : 0 < ν) (hK : 0 < K) (hM : 0 ≤ M) (hF : 0 ≤ F)
    (hb : b ≤ step ν K M F) :
    coeff ν * K * Real.sqrt b * radius ν M F ≤ 1/4 := by
  have hc := coeff_pos hν
  have hR := radius_pos hM hF ν
  have hd : 0 < 4 * coeff ν * K * radius ν M F := by positivity
  have hr : b ≤ ((4 * coeff ν * K * radius ν M F)⁻¹)^2 :=
    (le_min_iff.mp hb).2
  have hs := Real.sqrt_le_sqrt hr
  rw [Real.sqrt_sq (inv_pos.mpr hd).le] at hs
  have ht := mul_le_mul_of_nonneg_left hs hd.le
  rw [mul_inv_cancel₀ hd.ne'] at ht
  linear_combination ht / 4

variable {E : Type*} [NormedAddCommGroup E]

/-- The image has the spare factor 3/4. -/
theorem image_bound (hν : 0 < ν) (hK : 0 < K) (hM : 0 ≤ M) (hF : 0 ≤ F)
    (hb : b ≤ step ν K M F) {v : E} (hv : ‖v‖ ≤ radius ν M F) :
    M + coeff ν * (F + K * Real.sqrt b * ‖v‖^2) ≤ 3 * radius ν M F / 4 := by
  have hc := coeff_pos hν
  have hR := radius_pos hM hF ν
  have hu := mul_le_mul_of_nonneg_right (small_factor hν hK hM hF hb) hR.le
  have hs : ‖v‖^2 ≤ (radius ν M F)^2 := by
    rw [sq, sq]
    exact mul_self_le_mul_self (norm_nonneg _) hv
  have hv' := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ coeff ν * K * Real.sqrt b by positivity)
  calc
    _ = M + coeff ν * F + coeff ν * K * Real.sqrt b * ‖v‖^2 := by ring
    _ ≤ M + coeff ν * F + (1/4) * radius ν M F := by
      apply add_le_add le_rfl
      exact hv'.trans ((le_of_eq (by ring)).trans hu)
    _ ≤ _ := by unfold radius; linarith

theorem lipschitz_bound (hν : 0 < ν) (hK : 0 < K) (hM : 0 ≤ M) (hF : 0 ≤ F)
    (hb : b ≤ step ν K M F) {v w : E}
    (hv : ‖v‖ ≤ radius ν M F) (hw : ‖w‖ ≤ radius ν M F) :
    coeff ν * K * Real.sqrt b * (‖v‖ + ‖w‖) * ‖v - w‖ ≤ (1/2:ℝ) * ‖v - w‖ := by
  have hc := coeff_pos hν
  have hu := mul_le_mul_of_nonneg_left (add_le_add hv hw)
    (show 0 ≤ coeff ν * K * Real.sqrt b by positivity)
  rw [mul_add _ (radius ν M F)] at hu
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  linarith only [hu, small_factor hν hK hM hF hb]

/-- Banach's theorem on the actual closed ball. The conclusion includes
Picard convergence from zero and uniqueness inside the radius. -/
theorem bx05_fixed [CompleteSpace E] (Φ : E → E)
    (hν : 0 < ν) (hK : 0 < K) (hM : 0 ≤ M) (hF : 0 ≤ F)
    (_hb : 0 < b) (hstep : b ≤ step ν K M F)
    (hi : ∀ v, ‖Φ v‖ ≤ M + coeff ν * (F + K * Real.sqrt b * ‖v‖^2))
    (hl : ∀ v w, ‖Φ v - Φ w‖ ≤ coeff ν * K * Real.sqrt b * (‖v‖ + ‖w‖) * ‖v - w‖) :
    ∃ v, Φ v = v ∧ ‖v‖ ≤ 3 * radius ν M F / 4 ∧
      Tendsto (fun j : ℕ => Φ^[j] 0) atTop (𝓝 v) ∧
      ∀ w, ‖w‖ ≤ radius ν M F → Φ w = w → w = v := by
  let R := radius ν M F
  let D := Metric.closedBall (0 : E) R
  have hR : 0 < R := radius_pos hM hF ν
  have hd (x : E) : x ∈ D ↔ ‖x‖ ≤ R := by
    simp only [D, Metric.mem_closedBall, dist_zero_right]
  have him (x : E) (hx : x ∈ D) : ‖Φ x‖ ≤ 3 * R / 4 :=
    (hi x).trans (image_bound hν hK hM hF hstep ((hd x).mp hx))
  have hm : MapsTo Φ D D := by
    intro x hx
    exact (hd _).mpr ((him x hx).trans (by linarith only [hR]))
  have hdist (x y : E) (hx : x ∈ D) (hy : y ∈ D) :
      dist (Φ x) (Φ y) ≤ (1/2:ℝ) * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (hl x y).trans
      (lipschitz_bound hν hK hM hF hstep ((hd x).mp hx) ((hd y).mp hy))
  let q : ℝ≥0 := ⟨1/2, by norm_num⟩
  have hcontract : ContractingWith q (hm.restrict Φ D D) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
    · change (1/2:ℝ) < 1
      norm_num
    · intro x y
      exact hdist x.val y.val x.property y.property
  have hclosed : IsClosed D := Metric.isClosed_closedBall
  have h0 : (0:E) ∈ D := Metric.mem_closedBall_self hR.le
  obtain ⟨v, hv, hfix, hlim, _⟩ :=
    ContractingWith.exists_fixedPoint' hclosed.isComplete hm hcontract h0 (edist_ne_top _ _)
  refine ⟨v, hfix.eq, ?_, hlim, ?_⟩
  · have hh := him v hv
    rwa [hfix.eq] at hh
  · intro w hw he
    have hh := hdist w v ((hd w).mpr hw) hv
    rw [he, hfix.eq] at hh
    exact dist_eq_zero.mp (by linarith only [hh, dist_nonneg (x := w) (y := v)])

section Operators
variable {A X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℝ E]

/-- Difference estimate from bilinearity. The square root is the
time-interval factor in the forcing norm. -/
theorem bilinear_difference (B : E →ₗ[ℝ] E →ₗ[ℝ] X)
    (hB : ∀ v w, ‖B v w‖ ≤ K * Real.sqrt b * ‖v‖ * ‖w‖) (v w : E) :
    ‖B v v - B w w‖ ≤ K * Real.sqrt b * (‖v‖ + ‖w‖) * ‖v - w‖ := by
  have he : B v v - B w w = B v (v - w) + B (v - w) w := by
    rw [map_sub, map_sub, LinearMap.sub_apply]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (hB v (v-w)) (hB (v-w) w)).trans ?_)
  exact le_of_eq (by ring)

/-- BX05 with hypotheses on the two operators separately. The source A is
the initial trace space, X the force space, and E the continuous path space. -/
theorem bx05_stokes [CompleteSpace E] (L : (A × X) →ₗ[ℝ] E) (B : E →ₗ[ℝ] E →ₗ[ℝ] X)
    (a : A) (f : X) (hν : 0 < ν) (hK : 0 < K) (ha : ‖a‖ ≤ M) (hf : ‖f‖ ≤ F)
    (hb : 0 < b) (hstep : b ≤ step ν K M F)
    (hL : ∀ a g, ‖L (a, g)‖ ≤ ‖a‖ + coeff ν * ‖g‖)
    (hB : ∀ v w, ‖B v w‖ ≤ K * Real.sqrt b * ‖v‖ * ‖w‖) :
    ∃ v, L (a, f - B v v) = v ∧ ‖v‖ ≤ 3 * radius ν M F / 4 ∧
      Tendsto (fun j : ℕ => (fun w : E => L (a, f - B w w))^[j] 0) atTop (𝓝 v) ∧
      ∀ w, ‖w‖ ≤ radius ν M F → L (a, f - B w w) = w → w = v := by
  have hc := (coeff_pos hν).le
  have hM := (norm_nonneg _).trans ha
  have hF := (norm_nonneg _).trans hf
  refine bx05_fixed (fun v => L (a, f - B v v)) hν hK hM hF hb hstep ?_ ?_
  · intro v
    refine (hL _ _).trans (add_le_add ha (mul_le_mul_of_nonneg_left ?_ hc))
    refine (norm_sub_le _ _).trans (add_le_add hf ?_)
    exact (hB v v).trans (le_of_eq (by ring))
  · intro v w
    have he : (a, f - B v v) - (a, f - B w w) = ((0:A), B w w - B v v) := by
      change (a - a, (f - B v v) - (f - B w w)) = _
      rw [sub_self]
      exact congrArg (fun x : X => ((0:A), x)) (by abel)
    rw [← map_sub, he]
    have hu := hL 0 (B w w - B v v)
    rw [norm_zero, zero_add, norm_sub_rev (B w w)] at hu
    exact hu.trans ((mul_le_mul_of_nonneg_left (bilinear_difference B hB v w) hc).trans
      (le_of_eq (by ring)))

end Operators
end GGHResidualPhysical.Stokes
end
