import AttackOnTPC.RHTPC.ReverseProof.Spine.MellinDisk
import AttackOnTPC.RHTPC.ReverseProof.Spine.MellinDifference
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.NumberTheory.LSeries.Deriv

/-!
# Taylor coefficients of the rank Dirichlet series

The Taylor expansion is taken at s+2, before translating back to s.
Mathlib's iterated derivative formula supplies the logarithmic moments
in the half-plane of absolute convergence. The signs cancel when the
argument is s-z. No interchange of conditionally convergent sums is used.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace AttackOnTPC.RHTPC

def rankM (s : ℂ) : ℂ := LSeries (fun n => (U n : ℂ)) (s+2)

theorem rankM_abscissa :
    LSeries.abscissaOfAbsConv (fun n => (U n : ℂ)) ≤ ((3 : ℝ) : EReal) := by
  apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
  intro y hy
  refine LSeriesSummable_of_le_const_mul_rpow (x := 3)
    (by rwa [Complex.ofReal_re]) ⟨mellinLinearConstant, ?_⟩
  intro n _
  rw [Complex.norm_real, Real.norm_eq_abs, show (3:ℝ) - 1 = 2 by norm_num,
    Real.rpow_ofNat]
  exact mellin_quadratic_bound n

theorem rankM_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (U n : ℂ)) (s+2) := by
  refine LSeriesSummable_of_abscissaOfAbsConv_lt_re
    (rankM_abscissa.trans_lt (EReal.coe_lt_coe_iff.mpr ?_))
  rw [Complex.add_re, show (2 : ℂ).re = 2 by norm_num]
  linarith only [hs]

private theorem rank_log_iterate (f : ℕ → ℂ) (m n : ℕ) :
    (LSeries.logMul^[m] f) n = Complex.log (n : ℂ) ^ m * f n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    change Complex.log (n : ℂ) * (LSeries.logMul^[m] f) n = _
    rw [ih, pow_succ]
    ring

private theorem packet_rescale_algebra {b : ℂ} (hb : b ≠ 0) (u d f g h : ℂ) (m : ℕ) :
    (1/b)^m * (u * ((b*d)^m / f / g) * h⁻¹) =
      f⁻¹ * ((d^m * u) / (g*h)) := by
  have hc : (1/b)^m * (b*d)^m = d^m := by
    rw [← mul_pow, ← mul_assoc, one_div, inv_mul_cancel₀ hb, one_mul]
  calc
    _ = f⁻¹ * (((1/b)^m * (b*d)^m * u) / (g*h)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by rw [hc]

private theorem rank_packet_term {b : ℝ} (hb : 0 < b) (τ : ℝ) (m n : ℕ) :
    (((1/b : ℝ) : ℂ)^m) * packetTerm b τ m n =
      (m.factorial : ℂ)⁻¹ * LSeries.term
        (LSeries.logMul^[m] (fun j => (U j : ℂ))) ((b:ℂ) + (τ:ℂ)*Complex.I) n := by
  by_cases hn : n = 0
  · subst n
    simp [packetTerm, U]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [LSeries.term_of_ne_zero hn, rank_log_iterate, packetTerm, logPacket]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_one, Complex.ofReal_natCast, Complex.natCast_log,
    Complex.ofReal_cpow (Nat.cast_nonneg n)]
  rw [Complex.cpow_add _ _ hn', neg_mul, Complex.cpow_neg]
  exact packet_rescale_algebra (Complex.ofReal_ne_zero.mpr hb.ne') _ _ _ _ _ m

theorem rankM_coefficient (t : ℕ) (τ : ℝ) (m : ℕ) :
    rescaledCoeff (1 / mellinScale t) (packetCoeff (mellinScale t) τ) m =
      (m.factorial : ℂ)⁻¹ * LSeries (LSeries.logMul^[m] (fun n => (U n : ℂ)))
        (verticalCenter t τ + 2) := by
  have hb : 0 < mellinScale t := by unfold mellinScale; positivity
  have he : verticalCenter t τ + 2 = (mellinScale t : ℂ) + (τ:ℂ)*Complex.I := by
    unfold verticalCenter poleCenter mellinScale
    push_cast
    ring
  rw [rescaledCoeff, packetCoeff, he, LSeries, ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun n => rank_packet_term hb τ m n

theorem rankM_expansion (t : ℕ) (ht : 0 < t) (τ : ℝ) :
    ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n : ℕ =>
      z^n * rescaledCoeff (1 / mellinScale t) (packetCoeff (mellinScale t) τ) n)
      (rankM (verticalCenter t τ - z)) := by
  let c := verticalCenter t τ + 2
  let f : ℕ → ℂ := fun n => (U n : ℂ)
  have htr : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hc : 3 < c.re := by
    have hre : (verticalCenter t τ).re = poleCenter t := by simp [verticalCenter]
    unfold c
    rw [Complex.add_re, hre, show (2:ℂ).re = 2 by norm_num]
    unfold poleCenter
    nlinarith [htr]
  have ha : LSeries.abscissaOfAbsConv f < (c.re : EReal) :=
    rankM_abscissa.trans_lt (EReal.coe_lt_coe_iff.mpr hc)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (Complex.isOpen_re_gt_EReal (LSeries.abscissaOfAbsConv f)) c ha
  have hd := (LSeries_differentiableOn f).mono hball
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr] with z hz
  have hmem : c-z ∈ Metric.ball c r := by
    rw [Metric.mem_ball, dist_eq_norm, show c-z-c = -z by ring, norm_neg]
    simpa only [Metric.mem_ball, dist_zero_right] using hz
  rw [rankM, show verticalCenter t τ - z + 2 = c-z by unfold c; ring]
  refine (Complex.hasSum_taylorSeries_on_ball hd hmem).congr_fun ?_
  intro n
  rw [smul_eq_mul, smul_eq_mul, LSeries_iteratedDeriv n ha,
    show c-z-c = -z by ring, rankM_coefficient]
  have hsign : (-z)^n * (-1:ℂ)^n = z^n := by
    rw [← mul_pow, neg_mul_neg, mul_one]
  rw [← mul_assoc ((-z)^n) ((-1:ℂ)^n), hsign]
  simp only [f, c]
  ring

end AttackOnTPC.RHTPC
