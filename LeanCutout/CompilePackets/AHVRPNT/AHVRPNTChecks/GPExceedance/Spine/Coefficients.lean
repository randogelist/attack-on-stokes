import AHVRPNTChecks.GPExceedance.Spine.Base

/-! Signed Taylor coefficients and an isolated pole of arbitrary residue. -/

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace AHVR.PrimeReconstruction.GPExceedance

/-- Coefficient of u^k in the germ f(c-u). -/
def coeff (f : ℂ → ℂ) (c : ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ)^k * iteratedDeriv k f c / (k.factorial : ℂ)

theorem coeff_sub {c : ℂ} {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f c) (hg : AnalyticAt ℂ g c) (k : ℕ) :
    coeff (fun s => f s - g s) c k = coeff f c k - coeff g c k := by
  unfold coeff
  rw [iteratedDeriv_fun_sub (n := k) hf.contDiffAt hg.contDiffAt, mul_sub, sub_div]

theorem coeff_congr {f g : ℂ → ℂ} {c : ℂ} (h : f =ᶠ[𝓝 c] g) (k : ℕ) :
    coeff f c k = coeff g c k := by
  rw [coeff, coeff, h.iteratedDeriv_eq k]

theorem analytic_fraction {s z : ℂ} (hs : s ≠ z) (m : ℂ) :
    AnalyticAt ℂ (fun u => m / (u-z)) s := by
  have ha : AnalyticAt ℂ (fun _ : ℂ => m) s := analyticAt_const
  have hi : AnalyticAt ℂ (fun u : ℂ => u) s := analyticAt_id
  exact ha.div (hi.sub analyticAt_const) (sub_ne_zero.mpr hs)

private theorem deriv_fraction (m z : ℂ) (k : ℕ) {c : ℂ} (hc : c ≠ z) :
    iteratedDeriv k (fun u => m / (u-z)) c =
      (-1 : ℂ)^k * (k.factorial : ℂ) * m / (c-z)^(k+1) := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    let b := (-1 : ℂ)^k * (k.factorial : ℂ) * m
    have hg : iteratedDeriv k (fun u => m / (u-z)) =ᶠ[𝓝 c]
        fun u => b / (u-z)^(k+1) := by
      filter_upwards [eventually_ne_nhds hc] with u hu
      exact ih hu
    have hd := (hasDerivAt_const c b).fun_div
      (((hasDerivAt_id' c).sub_const z).fun_pow (k+1))
      (pow_ne_zero (k+1) (sub_ne_zero.mpr hc))
    rw [iteratedDeriv_succ, hg.deriv_eq, hd.deriv, Nat.factorial_succ]
    have hn := sub_ne_zero.mpr hc
    simp only [Nat.add_sub_cancel, b, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
    <;> ring

theorem coeff_fraction (m z : ℂ) (k : ℕ) {c : ℂ} (hc : c ≠ z) :
    coeff (fun u => m / (u-z)) c k = m / (c-z)^(k+1) := by
  have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [coeff, deriv_fraction m z k hc, ← mul_div_assoc, ← mul_assoc, ← mul_assoc, ← mul_pow]
  rw [neg_mul_neg, one_mul, one_pow, one_mul]
  have hn := sub_ne_zero.mpr hc
  field_simp <;> ring

/-- Compactness gives a larger disk of analyticity. -/
private theorem larger_disk {c : ℂ} {r : ℝ} {S : Set ℂ}
    (ho : IsOpen S) (hs : Metric.closedBall c r ⊆ S) :
    ∃ R : ℝ, r < R ∧ Metric.ball c R ⊆ S := by
  let K := Metric.closedBall c (r+1) ∩ Sᶜ
  by_cases hn : K.Nonempty
  · have hk : IsCompact K := (isCompact_closedBall c (r+1)).inter_right ho.isClosed_compl
    obtain ⟨x, hx, hmin⟩ := hk.exists_isMinOn hn
      (show ContinuousOn (fun y : ℂ => dist y c) K by fun_prop)
    have hr : r < dist x c := by
      exact lt_of_not_ge fun h => hx.2 (hs (Metric.mem_closedBall.mpr h))
    refine ⟨dist x c, hr, ?_⟩
    intro y hy
    have hy' := Metric.mem_ball.mp hy
    by_contra he
    have hyK : y ∈ K := ⟨Metric.mem_closedBall.mpr
      (hy'.le.trans (Metric.mem_closedBall.mp hx.1)), he⟩
    exact hy'.not_ge (hmin hyK)
  · refine ⟨r+1, by linarith, ?_⟩
    intro y hy
    by_contra he
    exact hn ⟨y, Metric.ball_subset_closedBall hy, he⟩

/-- Convergence at the edge follows by first enlarging the analytic disk. -/
theorem coeff_decay {c u : ℂ} {f : ℂ → ℂ}
    (ha : ∀ s : ℂ, ‖c-s‖ ≤ ‖u‖ → AnalyticAt ℂ f s) :
    Tendsto (fun k : ℕ => u^(k+1) * coeff f c k) atTop (𝓝 0) := by
  have hs : Metric.closedBall c ‖u‖ ⊆ {s | AnalyticAt ℂ f s} := by
    intro s h
    exact ha s (by rw [← dist_eq_norm, dist_comm]; exact Metric.mem_closedBall.mp h)
  obtain ⟨R, hr, hR⟩ := larger_disk (isOpen_analyticAt ℂ f) hs
  have hd : DifferentiableOn ℂ f (Metric.ball c R) :=
    fun s h => (show AnalyticAt ℂ f s from hR h).differentiableAt.differentiableWithinAt
  have hu : c-u ∈ Metric.ball c R := by
    rw [mem_ball_iff_norm, sub_right_comm, sub_self, zero_sub, norm_neg]
    exact hr
  have h := (Complex.hasSum_taylorSeries_on_ball hd hu).summable.tendsto_atTop_zero
  have ht := h.const_mul u
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards with k
  rw [show c-u-c = -u by ring, show -u = (-1 : ℂ) * u by ring, mul_pow]
  simp only [smul_eq_mul, coeff, pow_succ, div_eq_mul_inv]
  ring

end AHVR.PrimeReconstruction.GPExceedance
