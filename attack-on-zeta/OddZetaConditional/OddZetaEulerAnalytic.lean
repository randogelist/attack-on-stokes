import OddZetaConditional.OddZetaEulerStructure
import OddZetaConditional.Zeta7EulerMomentConstruction

/-!
# Actual positive Euler moments for every odd zeta value

PREPARED_SOURCE: proof bodies prepared by static inspection. No local Lean
execution or certification is claimed. The concrete seventh-zeta source
interfaces were read at attack-on-stokes commit
af63fd95bc25f2a60e8d3f94f9624e389ea974f0, and the Gamma interfaces at the
locked mathlib revision db584cd6d46c92f209a44c0f1c829460d327499d.

The normalized Gamma integral identifies inverse powers of every odd
weight. An absolutely integrable difference of two positive-rate series
identifies the eta kernel with the actual Riemann zeta value. The finite
binomial identity and geometric remainder then identify the literal
canonical rational Euler error with the positive moment integral.

No analytic provider or research axiom is assumed. The frozen arithmetic
conjecture is neither used nor changed in this module.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace AttackOnZeta.OddZetaEulerAnalytic

open OddZetaEulerStructure

abbrev positiveMeasure : Measure ℝ := Zeta7EulerEnclosure.positiveMeasure
abbrev decay : ℝ → ℝ := Zeta7EulerEnclosure.decay
abbrev attenuation : ℝ → ℝ := Zeta7EulerHankel.attenuation

def moment (k : ℕ) (c t : ℝ) : ℝ :=
  t ^ (2 * k) * Real.exp (-(c * t)) / (Nat.factorial (2 * k) : ℝ)

def weight (k : ℕ) (t : ℝ) : ℝ := moment k 1 t

def reciprocal (k n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1) ^ (2 * k + 1)

def etaFactor (k : ℕ) : ℝ := 1 - 1 / (2 : ℝ) ^ (2 * k)

def etaKernel (k : ℕ) (t : ℝ) : ℝ := weight k t / (1 + decay t)

/-- The same factor order as the existing seventh-zeta integrand. -/
def momentIntegrand (k J : ℕ) (t : ℝ) : ℝ :=
  (OddZetaEulerHankel.normalization k : ℝ) * etaKernel k t * attenuation t ^ J

theorem normalization_cast (k : ℕ) :
    (OddZetaEulerHankel.normalization k : ℝ) =
      (2 : ℝ) ^ (2 * k) / ((2 : ℝ) ^ (2 * k) - 1) := by
  simp [OddZetaEulerHankel.normalization]

private theorem two_pow_gt_one (k : ℕ) (hk : 1 ≤ k) :
    (1 : ℝ) < 2 ^ (2 * k) :=
  one_lt_pow₀ (by norm_num) (by omega)

theorem normalization_pos (k : ℕ) (hk : 1 ≤ k) :
    0 < (OddZetaEulerHankel.normalization k : ℝ) := by
  rw [normalization_cast]
  exact div_pos (by positivity) (sub_pos.mpr (two_pow_gt_one k hk))

theorem normalization_mul_etaFactor (k : ℕ) (hk : 1 ≤ k) :
    (OddZetaEulerHankel.normalization k : ℝ) * etaFactor k = 1 := by
  have hp : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
  have hd : (2 : ℝ) ^ (2 * k) - 1 ≠ 0 :=
    (sub_pos.mpr (two_pow_gt_one k hk)).ne'
  rw [normalization_cast]
  unfold etaFactor
  field_simp [hp, hd] <;> ring

private theorem rate_ge_one (n : ℕ) : 1 ≤ (n : ℝ) + 1 := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

private theorem factorial_pos_real (k : ℕ) :
    (0 : ℝ) < (Nat.factorial (2 * k) : ℝ) := by
  exact_mod_cast Nat.factorial_pos (2 * k)

private theorem evenPower_nonneg (k : ℕ) (t : ℝ) : 0 ≤ t ^ (2 * k) := by
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg t) k

private theorem gammaPower (k : ℕ) (t : ℝ) :
    t ^ (((2 * k + 1 : ℕ) : ℝ) - 1) = t ^ (2 * k) := by
  rw [show ((2 * k + 1 : ℕ) : ℝ) - 1 = ((2 * k : ℕ) : ℝ) by
    push_cast
    ring]
  exact Real.rpow_natCast t (2 * k)

theorem moment_integral (k : ℕ) (c : ℝ) (hc : 0 < c) :
    (∫ t, moment k c t ∂positiveMeasure) = 1 / c ^ (2 * k + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := ((2 * k + 1 : ℕ) : ℝ)) (r := c) (by positivity) hc
  have hG : Real.Gamma ((2 * k + 1 : ℕ) : ℝ) =
      (Nat.factorial (2 * k) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      Real.Gamma_nat_eq_factorial (2 * k)
  have h' : (∫ t, t ^ (2 * k) * Real.exp (-(c * t)) ∂positiveMeasure) =
      (1 / c) ^ (2 * k + 1) * (Nat.factorial (2 * k) : ℝ) := by
    simpa only [positiveMeasure, gammaPower, hG, Real.rpow_natCast] using h
  have hf : (Nat.factorial (2 * k) : ℝ) ≠ 0 := (factorial_pos_real k).ne'
  unfold moment
  rw [integral_div, h', div_pow, one_pow]
  field_simp [hf, hc.ne']

theorem weight_integral (k : ℕ) :
    (∫ t, weight k t ∂positiveMeasure) = 1 := by
  simpa [weight] using moment_integral k 1 (by norm_num)

private theorem moment_nonneg (k : ℕ) (c t : ℝ) : 0 ≤ moment k c t := by
  unfold moment
  exact div_nonneg
    (mul_nonneg (evenPower_nonneg k t) (Real.exp_pos _).le)
    (factorial_pos_real k).le

private theorem moment_continuous (k : ℕ) (c : ℝ) :
    Continuous (moment k c) := by
  unfold moment
  fun_prop

theorem weight_integrable (k : ℕ) : Integrable (weight k) positiveMeasure := by
  have h := Real.GammaIntegral_convergent
    (s := ((2 * k + 1 : ℕ) : ℝ)) (by positivity)
  have h' : Integrable (fun t : ℝ => Real.exp (-t) * t ^ (2 * k))
      positiveMeasure := by
    simpa only [IntegrableOn, positiveMeasure, gammaPower] using h
  change Integrable
    (fun t : ℝ => t ^ (2 * k) * Real.exp (-(1 * t)) /
      (Nat.factorial (2 * k) : ℝ)) positiveMeasure
  simpa only [one_mul, mul_one, mul_comm] using
    h'.div_const (Nat.factorial (2 * k) : ℝ)

theorem moment_integrable (k : ℕ) (c : ℝ) (hc : 1 ≤ c) :
    Integrable (moment k c) positiveMeasure := by
  apply (weight_integrable k).mono' (moment_continuous k c).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  rw [Real.norm_eq_abs, abs_of_nonneg (moment_nonneg k c t)]
  unfold weight moment
  simp only [one_mul]
  have hExp : Real.exp (-(c * t)) ≤ Real.exp (-t) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hc) ht'.le])
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hExp (evenPower_nonneg k t))
    (factorial_pos_real k).le

private theorem decay_pos (t : ℝ) : 0 < decay t := Real.exp_pos _

private theorem decay_lt_one (t : ℝ) (ht : 0 < t) : decay t < 1 := by
  change Real.exp (-t) < 1
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (by linarith)

theorem moment_rate (k : ℕ) (c t : ℝ) (n : ℕ) :
    moment k (c * ((n : ℝ) + 1)) t =
      moment k c t * (Real.exp (-(c * t))) ^ n := by
  unfold moment
  rw [show -(c * ((n : ℝ) + 1) * t) =
    -(c * t) + (n : ℝ) * (-(c * t)) by ring,
    Real.exp_add, Real.exp_nat_mul]
  ring

theorem reciprocal_summable (k : ℕ) (hk : 1 ≤ k) :
    Summable (reciprocal k) := by
  unfold reciprocal
  have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (2 * k + 1)) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  have hinj : Function.Injective (fun n : ℕ => n + 1) := by
    intro a b hab
    change a + 1 = b + 1 at hab
    omega
  have hs := h.comp_injective (i := fun n : ℕ => n + 1) hinj
  change Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ (2 * k + 1)) at hs
  simpa only [Nat.cast_add, Nat.cast_one] using hs

theorem oddZeta_real_tsum (k : ℕ) (hk : 1 ≤ k) :
    oddZeta k = ∑' n : ℕ, reciprocal k n := by
  have hs : (1 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 < 2 * k + 1 by omega)
  have hC : riemannZeta ((2 * k + 1 : ℕ) : ℂ) =
      ∑' n : ℕ, 1 / (n + 1 : ℂ) ^ ((2 * k + 1 : ℕ) : ℂ) :=
    zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs)
  have h : riemannZeta ((2 * k + 1 : ℕ) : ℂ) =
      ∑' n : ℕ, 1 / (n + 1 : ℂ) ^ (2 * k + 1) := by
    simpa only [Complex.cpow_natCast] using hC
  have hc : (∑' n : ℕ, 1 / (n + 1 : ℂ) ^ (2 * k + 1)) =
      Complex.ofReal (∑' n : ℕ, reciprocal k n) := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    simp [reciprocal]
  change (riemannZeta ((2 * k + 1 : ℕ) : ℂ)).re = _
  rw [h, hc, Complex.ofReal_re]

/-- An absolutely summable integral family for the eta normalization. -/
def etaTerm (k n : ℕ) (t : ℝ) : ℝ :=
  moment k ((n : ℝ) + 1) t - 2 * moment k (2 * ((n : ℝ) + 1)) t

private theorem etaTerm_integrable (k n : ℕ) :
    Integrable (etaTerm k n) positiveMeasure := by
  have h1 := rate_ge_one n
  have h2 : 1 ≤ 2 * ((n : ℝ) + 1) := by linarith
  exact (moment_integrable k _ h1).sub ((moment_integrable k _ h2).const_mul 2)

private theorem twice_rate_integral (k n : ℕ) :
    (∫ t, moment k (2 * ((n : ℝ) + 1)) t ∂positiveMeasure) =
      (1 / (2 : ℝ) ^ (2 * k + 1)) * reciprocal k n := by
  rw [moment_integral k _ (by positivity)]
  unfold reciprocal
  rw [mul_pow, one_div_mul_one_div]

theorem etaTerm_integral (k n : ℕ) :
    (∫ t, etaTerm k n t ∂positiveMeasure) = etaFactor k * reciprocal k n := by
  have h1 := rate_ge_one n
  have h2 : 1 ≤ 2 * ((n : ℝ) + 1) := by linarith
  unfold etaTerm
  rw [integral_sub (moment_integrable k _ h1)
    ((moment_integrable k _ h2).const_mul 2), integral_const_mul,
    moment_integral k _ (by positivity), twice_rate_integral]
  unfold etaFactor reciprocal
  have hp : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [pow_succ]
  field_simp [hp, hn] <;> ring

private theorem etaTerm_norm_integral_le (k n : ℕ) :
    (∫ t, ‖etaTerm k n t‖ ∂positiveMeasure) ≤ 3 * reciprocal k n := by
  have h1 := rate_ge_one n
  have h2 : 1 ≤ 2 * ((n : ℝ) + 1) := by linarith
  have hI1 := moment_integrable k _ h1
  have hI2 := (moment_integrable k _ h2).const_mul (2 : ℝ)
  have hcomp : (∫ t, moment k (2 * ((n : ℝ) + 1)) t ∂positiveMeasure) ≤
      reciprocal k n := by
    change (∫ t, moment k (2 * ((n : ℝ) + 1)) t ∂positiveMeasure) ≤
      1 / ((n : ℝ) + 1) ^ (2 * k + 1)
    rw [← moment_integral k ((n : ℝ) + 1) (by positivity)]
    apply integral_mono_ae (moment_integrable k _ h2) hI1
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    unfold moment
    apply div_le_div_of_nonneg_right _ (factorial_pos_real k).le
    apply mul_le_mul_of_nonneg_left _ (evenPower_nonneg k t)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity) ht'.le]
  calc
    _ ≤ ∫ t, (moment k ((n : ℝ) + 1) t +
        2 * moment k (2 * ((n : ℝ) + 1)) t) ∂positiveMeasure := by
      apply integral_mono_ae (etaTerm_integrable k n).norm (hI1.add hI2)
      exact Filter.Eventually.of_forall (fun t => by
        unfold etaTerm
        calc
          _ ≤ ‖moment k ((n : ℝ) + 1) t‖ +
              ‖2 * moment k (2 * ((n : ℝ) + 1)) t‖ := norm_sub_le _ _
          _ = _ := by
            rw [Real.norm_eq_abs, abs_of_nonneg (moment_nonneg k _ _),
              Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num)
                (moment_nonneg k _ _))]
            simp only [Pi.add_apply])
    _ = reciprocal k n +
        2 * (∫ t, moment k (2 * ((n : ℝ) + 1)) t ∂positiveMeasure) := by
      rw [integral_add hI1 hI2, integral_const_mul,
        moment_integral k _ (by positivity)]
      rfl
    _ ≤ 3 * reciprocal k n := by linarith

private theorem etaTerm_norm_summable (k : ℕ) (hk : 1 ≤ k) :
    Summable (fun n : ℕ => ∫ t, ‖etaTerm k n t‖ ∂positiveMeasure) := by
  apply ((reciprocal_summable k hk).mul_left (3 : ℝ)).of_norm_bounded
  intro n
  have h0 : 0 ≤ ∫ t, ‖etaTerm k n t‖ ∂positiveMeasure :=
    integral_nonneg (fun _ => norm_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact etaTerm_norm_integral_le k n

private theorem moment_geometric (k : ℕ) (c t : ℝ) (hc : 0 < c) (ht : 0 < t) :
    HasSum (fun n : ℕ => moment k (c * ((n : ℝ) + 1)) t)
      (moment k c t / (1 - Real.exp (-(c * t)))) := by
  have hlt : Real.exp (-(c * t)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (mul_pos hc ht))
  have habs : |Real.exp (-(c * t))| < 1 := by
    simpa only [abs_of_pos (Real.exp_pos _)] using hlt
  have h := (hasSum_geometric_of_abs_lt_one habs).mul_left (moment k c t)
  simpa only [← moment_rate, div_eq_mul_inv] using h

private theorem etaTerm_hasSum (k : ℕ) (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => etaTerm k n t) (etaKernel k t) := by
  have h1 := moment_geometric k 1 t (by norm_num) ht
  have h2 := (moment_geometric k 2 t (by norm_num) ht).mul_left (2 : ℝ)
  have h := h1.sub h2
  have hx : Real.exp (-(2 * t)) = decay t ^ 2 := by
    change Real.exp (-(2 * t)) = Real.exp (-t) ^ 2
    rw [show -(2 * t) = -t + -t by ring, Real.exp_add, pow_two]
  have hm : moment k 2 t = weight k t * decay t := by
    unfold weight moment
    rw [hx]
    simp only [one_mul, decay, Zeta7EulerEnclosure.decay]
    ring
  have hx0 := decay_pos t
  have hx1 := decay_lt_one t ht
  have hxm : 1 - decay t ≠ 0 := by linarith
  have hxp : 1 + decay t ≠ 0 := by linarith
  have hxs : 1 - decay t ^ 2 ≠ 0 := by
    rw [show 1 - decay t ^ 2 = (1 - decay t) * (1 + decay t) by ring]
    exact mul_ne_zero hxm hxp
  have hval : moment k 1 t / (1 - Real.exp (-(1 * t))) -
      2 * (moment k 2 t / (1 - Real.exp (-(2 * t)))) = etaKernel k t := by
    have hdecay : Real.exp (-t) = decay t := rfl
    have hweight : moment k 1 t = weight k t := rfl
    simp only [one_mul, hdecay, hx, hm, hweight, etaKernel]
    field_simp [hxm, hxp, hxs] <;> ring
  rw [← hval]
  simpa only [etaTerm, one_mul] using h

theorem etaKernel_integral (k : ℕ) (hk : 1 ≤ k) :
    (∫ t, etaKernel k t ∂positiveMeasure) = etaFactor k * oddZeta k := by
  have h := integral_tsum_of_summable_integral_norm
    (etaTerm_integrable k) (etaTerm_norm_summable k hk)
  have hAE : (fun t => ∑' n : ℕ, etaTerm k n t) =ᵐ[positiveMeasure] etaKernel k := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact (etaTerm_hasSum k t ht).tsum_eq
  rw [integral_congr_ae hAE] at h
  rw [← h]
  simp only [etaTerm_integral]
  rw [tsum_mul_left, ← oddZeta_real_tsum k hk]

theorem etaKernel_continuous (k : ℕ) : Continuous (etaKernel k) := by
  unfold etaKernel
  exact (moment_continuous k 1).div
    (by change Continuous (fun t : ℝ => 1 + Real.exp (-t)); fun_prop)
    (fun t => ne_of_gt (by have := decay_pos t; positivity))

theorem etaKernel_nonneg (k : ℕ) (t : ℝ) : 0 ≤ etaKernel k t := by
  exact div_nonneg (moment_nonneg k 1 t) (by have := decay_pos t; positivity)

theorem etaKernel_pos (k : ℕ) (t : ℝ) (ht : 0 < t) : 0 < etaKernel k t := by
  have hx := decay_pos t
  have hf := factorial_pos_real k
  unfold etaKernel weight moment
  positivity

theorem etaKernel_le_weight (k : ℕ) (t : ℝ) : etaKernel k t ≤ weight k t := by
  have hw : 0 ≤ weight k t := moment_nonneg k 1 t
  have hx := decay_pos t
  unfold etaKernel
  apply (div_le_iff₀ (by positivity : 0 < 1 + decay t)).2
  nlinarith [mul_nonneg hw hx.le]

theorem etaKernel_integrable (k : ℕ) : Integrable (etaKernel k) positiveMeasure := by
  apply (weight_integrable k).mono' (etaKernel_continuous k).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (etaKernel_nonneg k t)]
    exact etaKernel_le_weight k t)

/-- Finite binomial differences for the same literal rational Euler sum. -/
def diff (k j : ℕ) : ℝ :=
  (Finset.range (j + 1)).sum (fun r =>
    (-1 : ℝ) ^ r * (Nat.choose j r : ℝ) * reciprocal k r)

def diffKernel (k j : ℕ) (t : ℝ) : ℝ := weight k t * (1 - decay t) ^ j

private theorem diffKernel_expansion (k j : ℕ) (t : ℝ) :
    diffKernel k j t =
      (Finset.range (j + 1)).sum (fun r =>
        ((-1 : ℝ) ^ r * (Nat.choose j r : ℝ)) * moment k ((r : ℝ) + 1) t) := by
  unfold diffKernel
  rw [show 1 - decay t = -decay t + 1 by ring, add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have hm : moment k ((r : ℝ) + 1) t = weight k t * decay t ^ r := by
    simpa only [one_mul, weight, decay, Zeta7EulerEnclosure.decay] using
      moment_rate k 1 t r
  rw [hm, neg_pow, one_pow, mul_one]
  ring

private theorem diffKernel_integrable (k j : ℕ) :
    Integrable (diffKernel k j) positiveMeasure := by
  have he : diffKernel k j = fun t =>
      (Finset.range (j + 1)).sum (fun r =>
        ((-1 : ℝ) ^ r * (Nat.choose j r : ℝ)) * moment k ((r : ℝ) + 1) t) :=
    funext (diffKernel_expansion k j)
  rw [he]
  apply integrable_finsetSum
  intro r _
  exact (moment_integrable k _ (rate_ge_one r)).const_mul _

theorem diffKernel_integral (k j : ℕ) :
    (∫ t, diffKernel k j t ∂positiveMeasure) = diff k j := by
  unfold diff
  simp_rw [diffKernel_expansion]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro r _
    rw [integral_const_mul, moment_integral k _ (by positivity)]
    rfl
  · intro r _
    exact (moment_integrable k _ (rate_ge_one r)).const_mul _

def eulerPartial (k J : ℕ) : ℝ :=
  (Finset.range J).sum (fun j => diff k j / (2 : ℝ) ^ (j + 1))

def partialKernel (k J : ℕ) (t : ℝ) : ℝ :=
  (Finset.range J).sum (fun j => diffKernel k j t / (2 : ℝ) ^ (j + 1))

theorem partialKernel_integrable (k J : ℕ) :
    Integrable (partialKernel k J) positiveMeasure := by
  unfold partialKernel
  apply integrable_finsetSum
  intro j _
  exact (diffKernel_integrable k j).div_const _

theorem partialKernel_integral (k J : ℕ) :
    (∫ t, partialKernel k J t ∂positiveMeasure) = eulerPartial k J := by
  unfold partialKernel eulerPartial
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_div, diffKernel_integral]
  · intro j _
    exact (diffKernel_integrable k j).div_const _

theorem partialKernel_remainder (k J : ℕ) (t : ℝ) (ht : 0 < t) :
    etaKernel k t - partialKernel k J t =
      etaKernel k t * attenuation t ^ J := by
  let y : ℝ := (1 - decay t) / 2
  have hx0 := decay_pos t
  have hx1 := decay_lt_one t ht
  have hy : 1 - y ≠ 0 := by dsimp [y]; linarith
  have hx : 1 + decay t ≠ 0 := by linarith
  have hgeom : (Finset.range J).sum (fun j => y ^ j) =
      (1 - y ^ J) / (1 - y) :=
    (eq_div_iff hy).mpr (geom_sum_mul_neg y J)
  have hpart : partialKernel k J t =
      weight k t / 2 * (Finset.range J).sum (fun j => y ^ j) := by
    unfold partialKernel
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold diffKernel
    dsimp [y]
    rw [div_pow, pow_succ]
    field_simp <;> ring
  rw [hpart, hgeom]
  change weight k t / (1 + decay t) -
    weight k t / 2 * ((1 - y ^ J) / (1 - y)) =
    weight k t / (1 + decay t) * y ^ J
  have hrel : 1 - y = (1 + decay t) / 2 := by dsimp [y]; ring
  rw [hrel]
  field_simp [hx] <;> ring

theorem inverseDifference_cast (k j : ℕ) :
    (Zeta7PositiveEuler.inverseDifference (2 * k + 1) j : ℝ) = diff k j := by
  unfold Zeta7PositiveEuler.inverseDifference diff
  push_cast
  apply Finset.sum_congr rfl
  intro r _
  simp only [reciprocal, div_eq_mul_inv, one_mul, mul_one]

theorem diff_eq_harmonic (k j : ℕ) :
    diff k j = ((Zeta7PositiveEuler.harmonic (2 * k) (j + 1) /
      ((j + 1 : ℕ) : ℚ) : ℚ) : ℝ) := by
  rw [← inverseDifference_cast, Zeta7PositiveEuler.inverseDifference_eq_harmonic_div]

theorem positiveEulerPartial_readout (k J : ℕ) :
    (OddZetaEulerHankel.positiveEulerPartial k J : ℝ) = eulerPartial k J := by
  unfold OddZetaEulerHankel.positiveEulerPartial eulerPartial
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  rw [diff_eq_harmonic]
  push_cast
  rw [div_div]

theorem eulerLower_cast (k J : ℕ) :
    (OddZetaEulerHankel.eulerLower k J : ℝ) =
      (OddZetaEulerHankel.normalization k : ℝ) * eulerPartial k J := by
  rw [OddZetaEulerHankel.eulerLower, Rat.cast_mul, positiveEulerPartial_readout]

theorem bareMoment_integrable (k J : ℕ) :
    Integrable (fun t => etaKernel k t * attenuation t ^ J) positiveMeasure := by
  have hc : Continuous (fun t => etaKernel k t * attenuation t ^ J) :=
    (etaKernel_continuous k).mul (Zeta7EulerMomentConstruction.attenuation_continuous.pow J)
  apply (weight_integrable k).mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have hy := Zeta7EulerMomentConstruction.attenuation_bounds t ht
  have hp : attenuation t ^ J ≤ 1 := by
    simpa only [one_pow] using
      pow_le_pow_left₀ hy.1.le (show attenuation t ≤ 1 by linarith [hy.2]) J
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (etaKernel_nonneg k t) (pow_nonneg hy.1.le J))]
  calc
    _ ≤ etaKernel k t * 1 := mul_le_mul_of_nonneg_left hp (etaKernel_nonneg k t)
    _ = etaKernel k t := mul_one _
    _ ≤ weight k t := etaKernel_le_weight k t

theorem momentIntegrand_continuous (k J : ℕ) :
    Continuous (momentIntegrand k J) := by
  unfold momentIntegrand
  exact (continuous_const.mul (etaKernel_continuous k)).mul
    (Zeta7EulerMomentConstruction.attenuation_continuous.pow J)

theorem momentIntegrand_pos (k : ℕ) (hk : 1 ≤ k) (J : ℕ)
    (t : ℝ) (ht : 0 < t) : 0 < momentIntegrand k J t := by
  have hN := normalization_pos k hk
  have hK := etaKernel_pos k t ht
  have hy := (Zeta7EulerMomentConstruction.attenuation_bounds t ht).1
  unfold momentIntegrand
  positivity

theorem momentIntegrand_integrable (k J : ℕ) :
    Integrable (momentIntegrand k J) positiveMeasure := by
  change Integrable (fun t =>
    (OddZetaEulerHankel.normalization k : ℝ) * etaKernel k t * attenuation t ^ J)
    positiveMeasure
  simpa only [mul_assoc] using
    (bareMoment_integrable k J).const_mul (OddZetaEulerHankel.normalization k : ℝ)

theorem bareMoment_integral (k : ℕ) (hk : 1 ≤ k) (J : ℕ) :
    (∫ t, etaKernel k t * attenuation t ^ J ∂positiveMeasure) =
      etaFactor k * oddZeta k - eulerPartial k J := by
  calc
    _ = ∫ t, etaKernel k t - partialKernel k J t ∂positiveMeasure := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      exact (partialKernel_remainder k J t ht).symm
    _ = _ := by
      rw [integral_sub (etaKernel_integrable k) (partialKernel_integrable k J),
        etaKernel_integral k hk, partialKernel_integral]

/-- The actual canonical Euler error is the positive odd-weight moment. -/
theorem eulerError_moment_readout (k : ℕ) (hk : 1 ≤ k) (J : ℕ) :
    eulerError k J = ∫ t, momentIntegrand k J t ∂positiveMeasure := by
  have hI : (∫ t, momentIntegrand k J t ∂positiveMeasure) =
      (OddZetaEulerHankel.normalization k : ℝ) *
        (etaFactor k * oddZeta k - eulerPartial k J) := by
    simp only [momentIntegrand, mul_assoc]
    rw [integral_const_mul, bareMoment_integral k hk J]
  rw [hI]
  unfold OddZetaEulerStructure.eulerError
  rw [eulerLower_cast, mul_sub, ← mul_assoc, normalization_mul_etaFactor k hk, one_mul]

end AttackOnZeta.OddZetaEulerAnalytic
