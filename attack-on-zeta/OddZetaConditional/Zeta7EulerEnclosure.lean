import OddZetaConditional.Zeta7EulerCertificate
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Sum

/-!
# Classical Euler enclosure for the actual zeta(7)

This candidate supplies EulerEnclosure by the ordinary Gamma moment
formula, absolutely integrable geometric series, finite binomial
expansion, and exact factorial-denominator clearing. The definitions
and checker of Zeta7EulerCertificate are unchanged.

No new custom axiom, sorry, determinant, or phase provider. The
prepared proof has not yet been natively elaborated. Cofinal success
of the integer checker remains the substantive open theorem input.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace AttackOnZeta.Zeta7EulerEnclosure

open Zeta7EulerCertificate

abbrev positiveMeasure : Measure ℝ := volume.restrict (Ioi (0 : ℝ))

def moment (c t : ℝ) : ℝ :=
  t ^ (6 : ℕ) * Real.exp (-(c * t)) / 720

def weight (t : ℝ) : ℝ := moment 1 t

def decay (t : ℝ) : ℝ := Real.exp (-t)

def reciprocal (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ (7 : ℕ)

private theorem rate_ge_one (n : ℕ) : 1 ≤ (n : ℝ) + 1 := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

private theorem gammaPower (t : ℝ) :
    t ^ ((7 : ℝ) - 1) = t ^ (6 : ℕ) := by
  rw [show (7 : ℝ) - 1 = ((6 : ℕ) : ℝ) by norm_num]
  exact Real.rpow_natCast t 6

theorem moment_integral (c : ℝ) (hc : 0 < c) :
    (∫ t, moment c t ∂positiveMeasure) = 1 / c ^ (7 : ℕ) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (7 : ℝ)) (r := c) (by norm_num) hc
  have hG : Real.Gamma (7 : ℝ) = 720 := by
    norm_num [Nat.factorial]
  have h' : (∫ t, t ^ (6 : ℕ) * Real.exp (-(c * t)) ∂positiveMeasure) =
      (1 / c) ^ (7 : ℕ) * 720 := by
    simpa only [positiveMeasure, gammaPower, hG, Real.rpow_ofNat] using h
  unfold moment
  rw [integral_div, h', div_pow]
  ring

theorem weight_integral : (∫ t, weight t ∂positiveMeasure) = 1 := by
  simpa [weight] using moment_integral 1 (by norm_num)

private theorem moment_nonneg (c t : ℝ) : 0 ≤ moment c t := by
  unfold moment
  positivity

private theorem moment_continuous (c : ℝ) : Continuous (moment c) := by
  unfold moment
  fun_prop

theorem weight_integrable : Integrable weight positiveMeasure := by
  have h := Real.GammaIntegral_convergent (s := (7 : ℝ)) (by norm_num)
  have h' : Integrable (fun t : ℝ => Real.exp (-t) * t ^ (6 : ℕ))
      positiveMeasure := by
    simpa only [IntegrableOn, positiveMeasure, gammaPower] using h
  change Integrable
    (fun t : ℝ => t ^ (6 : ℕ) * Real.exp (-(1 * t)) / 720)
    positiveMeasure
  simpa only [one_mul, mul_one, mul_comm] using h'.div_const (720 : ℝ)

theorem moment_integrable (c : ℝ) (hc : 1 ≤ c) :
    Integrable (moment c) positiveMeasure := by
  apply weight_integrable.mono' (moment_continuous c).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  rw [Real.norm_eq_abs, abs_of_nonneg (moment_nonneg c t)]
  unfold weight moment
  simp only [one_mul]
  have hExp : Real.exp (-(c * t)) ≤ Real.exp (-t) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hc) ht'.le])
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hExp (by positivity)) (by norm_num)

private theorem decay_pos (t : ℝ) : 0 < decay t := Real.exp_pos _

private theorem decay_lt_one (t : ℝ) (ht : 0 < t) : decay t < 1 := by
  unfold decay
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (by linarith)

theorem moment_rate (c t : ℝ) (n : ℕ) :
    moment (c * ((n : ℝ) + 1)) t =
      moment c t * (Real.exp (-(c * t))) ^ n := by
  unfold moment
  rw [show -(c * ((n : ℝ) + 1) * t) =
    -(c * t) + (n : ℝ) * (-(c * t)) by ring,
    Real.exp_add, Real.exp_nat_mul]
  ring

theorem reciprocal_summable : Summable reciprocal := by
  unfold reciprocal
  have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (7 : ℕ)) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have hinj : Function.Injective (fun n : ℕ => n + 1) := by
    intro a b hab
    change a + 1 = b + 1 at hab
    omega
  have hs := h.comp_injective (i := fun n : ℕ => n + 1) hinj
  change Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ (7 : ℕ)) at hs
  simpa only [Nat.cast_add, Nat.cast_one] using hs

theorem zeta7_real_tsum : oddZeta 3 = ∑' n : ℕ, reciprocal n := by
  have hC : riemannZeta (7 : ℂ) =
      ∑' n : ℕ, 1 / (n + 1 : ℂ) ^ (7 : ℂ) :=
    zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num)
  have h : riemannZeta (7 : ℂ) =
      ∑' n : ℕ, 1 / (n + 1 : ℂ) ^ (7 : ℕ) := by
    simpa only [Complex.cpow_ofNat] using hC
  have hc : (∑' n : ℕ, 1 / (n + 1 : ℂ) ^ (7 : ℕ)) =
      Complex.ofReal (∑' n : ℕ, reciprocal n) := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    simp [reciprocal]
  have ho : oddZeta 3 = (riemannZeta (7 : ℂ)).re := by
    norm_num [oddZeta]
  rw [ho, h, hc, Complex.ofReal_re]

/-- Difference of two positive-rate moment families, rather than a
conditionally convergent manipulation at the boundary. -/
def etaTerm (n : ℕ) (t : ℝ) : ℝ :=
  moment ((n : ℝ) + 1) t - 2 * moment (2 * ((n : ℝ) + 1)) t

def etaKernel (t : ℝ) : ℝ := weight t / (1 + decay t)

private theorem etaTerm_integrable (n : ℕ) :
    Integrable (etaTerm n) positiveMeasure := by
  have h1 := rate_ge_one n
  have h2 : 1 ≤ 2 * ((n : ℝ) + 1) := by linarith
  exact (moment_integrable _ h1).sub ((moment_integrable _ h2).const_mul 2)

private theorem twice_rate_integral (n : ℕ) :
    (∫ t, moment (2 * ((n : ℝ) + 1)) t ∂positiveMeasure) =
      (1 / 128 : ℝ) * reciprocal n := by
  rw [moment_integral _ (by positivity)]
  unfold reciprocal
  rw [mul_pow]
  norm_num
  ring

theorem etaTerm_integral (n : ℕ) :
    (∫ t, etaTerm n t ∂positiveMeasure) =
      (63 / 64 : ℝ) * reciprocal n := by
  have h1 := rate_ge_one n
  have h2 : 1 ≤ 2 * ((n : ℝ) + 1) := by linarith
  unfold etaTerm
  rw [integral_sub (moment_integrable _ h1)
    ((moment_integrable _ h2).const_mul 2), integral_const_mul,
    moment_integral _ (by positivity), twice_rate_integral]
  unfold reciprocal
  ring

private theorem etaTerm_norm_integral_le (n : ℕ) :
    (∫ t, ‖etaTerm n t‖ ∂positiveMeasure) ≤ 3 * reciprocal n := by
  have h1 := rate_ge_one n
  have h2 : 1 ≤ 2 * ((n : ℝ) + 1) := by linarith
  have hI1 := moment_integrable _ h1
  have hI2 := (moment_integrable _ h2).const_mul (2 : ℝ)
  calc
    _ ≤ ∫ t, (moment ((n : ℝ) + 1) t +
        2 * moment (2 * ((n : ℝ) + 1)) t) ∂positiveMeasure := by
      apply integral_mono_ae (etaTerm_integrable n).norm (hI1.add hI2)
      exact Filter.Eventually.of_forall (fun t => by
        unfold etaTerm
        calc
          _ ≤ ‖moment ((n : ℝ) + 1) t‖ +
              ‖2 * moment (2 * ((n : ℝ) + 1)) t‖ := norm_sub_le _ _
          _ = _ := by
            rw [Real.norm_eq_abs, abs_of_nonneg (moment_nonneg _ _),
              Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num)
                (moment_nonneg _ _))]
            simp only [Pi.add_apply])
    _ = (65 / 64 : ℝ) * reciprocal n := by
      rw [integral_add hI1 hI2, integral_const_mul,
        moment_integral _ (by positivity), twice_rate_integral]
      unfold reciprocal
      ring
    _ ≤ 3 * reciprocal n := by
      have hrec : 0 ≤ reciprocal n := by unfold reciprocal; positivity
      nlinarith

private theorem etaTerm_norm_summable :
    Summable (fun n : ℕ => ∫ t, ‖etaTerm n t‖ ∂positiveMeasure) := by
  apply (reciprocal_summable.mul_left (3 : ℝ)).of_norm_bounded
  intro n
  have h0 : 0 ≤ ∫ t, ‖etaTerm n t‖ ∂positiveMeasure :=
    integral_nonneg (fun _ => norm_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact etaTerm_norm_integral_le n

private theorem moment_geometric (c t : ℝ) (hc : 0 < c) (ht : 0 < t) :
    HasSum (fun n : ℕ => moment (c * ((n : ℝ) + 1)) t)
      (moment c t / (1 - Real.exp (-(c * t)))) := by
  have hlt : Real.exp (-(c * t)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (mul_pos hc ht))
  have habs : |Real.exp (-(c * t))| < 1 := by
    simpa only [abs_of_pos (Real.exp_pos _)] using hlt
  have h := (hasSum_geometric_of_abs_lt_one habs).mul_left (moment c t)
  simpa only [← moment_rate, div_eq_mul_inv] using h

private theorem etaTerm_hasSum (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => etaTerm n t) (etaKernel t) := by
  have h1 := moment_geometric 1 t (by norm_num) ht
  have h2 := (moment_geometric 2 t (by norm_num) ht).mul_left (2 : ℝ)
  have h := h1.sub h2
  have hx : Real.exp (-(2 * t)) = decay t ^ 2 := by
    unfold decay
    rw [show -(2 * t) = -t + -t by ring, Real.exp_add, pow_two]
  have hm : moment 2 t = weight t * decay t := by
    unfold weight moment
    rw [hx]
    simp only [one_mul, decay]
    ring
  have hx0 := decay_pos t
  have hx1 := decay_lt_one t ht
  have hxm : 1 - decay t ≠ 0 := by linarith
  have hxp : 1 + decay t ≠ 0 := by linarith
  have hxs : 1 - decay t ^ 2 ≠ 0 := by
    rw [show 1 - decay t ^ 2 = (1 - decay t) * (1 + decay t) by ring]
    exact mul_ne_zero hxm hxp
  have hval : moment 1 t / (1 - Real.exp (-(1 * t))) -
      2 * (moment 2 t / (1 - Real.exp (-(2 * t)))) = etaKernel t := by
    have hdecay : Real.exp (-t) = decay t := rfl
    have hweight : moment 1 t = weight t := rfl
    simp only [one_mul, hdecay, hx, hm, hweight, etaKernel]
    field_simp [hxm, hxp, hxs] <;> ring
  rw [← hval]
  simpa only [etaTerm, one_mul] using h

theorem etaKernel_integral :
    (∫ t, etaKernel t ∂positiveMeasure) = (63 / 64 : ℝ) * oddZeta 3 := by
  have h := integral_tsum_of_summable_integral_norm
    etaTerm_integrable etaTerm_norm_summable
  have hAE : (fun t => ∑' n : ℕ, etaTerm n t) =ᵐ[positiveMeasure] etaKernel := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact (etaTerm_hasSum t ht).tsum_eq
  rw [integral_congr_ae hAE] at h
  rw [← h]
  simp only [etaTerm_integral]
  rw [tsum_mul_left, ← zeta7_real_tsum]

private theorem etaKernel_integrable : Integrable etaKernel positiveMeasure := by
  have hcont : Continuous etaKernel := by
    unfold etaKernel
    exact (moment_continuous 1).div (by unfold decay; fun_prop)
      (fun t => ne_of_gt (by have := decay_pos t; positivity))
  apply weight_integrable.mono' hcont.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun t => by
    have hw : 0 ≤ weight t := moment_nonneg _ _
    have hx := decay_pos t
    unfold etaKernel
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hw (by positivity))]
    exact (div_le_iff₀ (by positivity : 0 < 1 + decay t)).2
      (by nlinarith [mul_nonneg hw hx.le]))

/-- Binomial differences and their literal gamma integrands. -/
def diff (j : ℕ) : ℝ :=
  (Finset.range (j + 1)).sum (fun r =>
    (-1 : ℝ) ^ r * (Nat.choose j r : ℝ) * reciprocal r)

def diffKernel (j : ℕ) (t : ℝ) : ℝ := weight t * (1 - decay t) ^ j

private theorem diffKernel_expansion (j : ℕ) (t : ℝ) :
    diffKernel j t =
      (Finset.range (j + 1)).sum (fun r =>
        ((-1 : ℝ) ^ r * (Nat.choose j r : ℝ)) * moment ((r : ℝ) + 1) t) := by
  unfold diffKernel
  rw [show 1 - decay t = -decay t + 1 by ring, add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have hm : moment ((r : ℝ) + 1) t = weight t * decay t ^ r := by
    simpa only [one_mul, weight, decay] using moment_rate 1 t r
  rw [hm, neg_pow, one_pow, mul_one]
  ring

private theorem diffKernel_integrable (j : ℕ) :
    Integrable (diffKernel j) positiveMeasure := by
  have he : diffKernel j = fun t =>
      (Finset.range (j + 1)).sum (fun r =>
        ((-1 : ℝ) ^ r * (Nat.choose j r : ℝ)) * moment ((r : ℝ) + 1) t) :=
    funext (diffKernel_expansion j)
  rw [he]
  apply integrable_finsetSum
  intro r _
  exact (moment_integrable _ (rate_ge_one r)).const_mul _

theorem diffKernel_integral (j : ℕ) :
    (∫ t, diffKernel j t ∂positiveMeasure) = diff j := by
  unfold diff
  simp_rw [diffKernel_expansion]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro r _
    rw [integral_const_mul, moment_integral _ (by positivity)]
    rfl
  · intro r _
    exact (moment_integrable _ (rate_ge_one r)).const_mul _

def eulerPartial (J : ℕ) : ℝ :=
  (Finset.range J).sum (fun j => diff j / (2 : ℝ) ^ (j + 1))

def partialKernel (J : ℕ) (t : ℝ) : ℝ :=
  (Finset.range J).sum (fun j => diffKernel j t / (2 : ℝ) ^ (j + 1))

private theorem partialKernel_integrable (J : ℕ) :
    Integrable (partialKernel J) positiveMeasure := by
  unfold partialKernel
  apply integrable_finsetSum
  intro j _
  exact (diffKernel_integrable j).div_const _

theorem partialKernel_integral (J : ℕ) :
    (∫ t, partialKernel J t ∂positiveMeasure) = eulerPartial J := by
  unfold partialKernel eulerPartial
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_div, diffKernel_integral]
  · intro j _
    exact (diffKernel_integrable j).div_const _

/-- Exact geometric remainder at each positive integration point. -/
theorem partialKernel_remainder (J : ℕ) (t : ℝ) (ht : 0 < t) :
    etaKernel t - partialKernel J t =
      etaKernel t * ((1 - decay t) / 2) ^ J := by
  let y : ℝ := (1 - decay t) / 2
  have hx0 := decay_pos t
  have hx1 := decay_lt_one t ht
  have hy : 1 - y ≠ 0 := by dsimp [y]; linarith
  have hx : 1 + decay t ≠ 0 := by linarith
  have hgeom : (Finset.range J).sum (fun j => y ^ j) =
      (1 - y ^ J) / (1 - y) :=
    (eq_div_iff hy).mpr (geom_sum_mul_neg y J)
  have hpart : partialKernel J t =
      weight t / 2 * (Finset.range J).sum (fun j => y ^ j) := by
    unfold partialKernel
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold diffKernel
    dsimp [y]
    rw [div_pow, pow_succ]
    field_simp <;> ring
  rw [hpart, hgeom]
  change weight t / (1 + decay t) -
    weight t / 2 * ((1 - y ^ J) / (1 - y)) =
    weight t / (1 + decay t) * y ^ J
  have hrel : 1 - y = (1 + decay t) / 2 := by dsimp [y]; ring
  rw [hrel]
  field_simp [hx] <;> ring

private theorem remainder_bounds (J : ℕ) (t : ℝ) (ht : 0 < t) :
    0 ≤ etaKernel t - partialKernel J t ∧
    etaKernel t - partialKernel J t ≤ weight t / (2 : ℝ) ^ J := by
  have hx0 := decay_pos t
  have hx1 := decay_lt_one t ht
  have hw : 0 ≤ weight t := moment_nonneg _ _
  have hy0 : 0 ≤ (1 - decay t) / 2 := by linarith
  have hy1 : (1 - decay t) / 2 ≤ (1 / 2 : ℝ) := by linarith
  have heta0 : 0 ≤ etaKernel t := by unfold etaKernel; positivity
  have hetaW : etaKernel t ≤ weight t := by
    unfold etaKernel
    apply (div_le_iff₀ (by positivity : 0 < 1 + decay t)).2
    nlinarith [mul_nonneg hw hx0.le]
  rw [partialKernel_remainder J t ht]
  constructor
  · positivity
  · calc
      _ ≤ weight t * (1 / 2 : ℝ) ^ J :=
        mul_le_mul hetaW (pow_le_pow_left₀ hy0 hy1 J) (pow_nonneg hy0 _) hw
      _ = _ := by rw [div_pow, one_pow, mul_one_div]

theorem partial_error_bounds (J : ℕ) :
    0 ≤ (63 / 64 : ℝ) * oddZeta 3 - eulerPartial J ∧
    (63 / 64 : ℝ) * oddZeta 3 - eulerPartial J ≤ 1 / (2 : ℝ) ^ J := by
  have hI := etaKernel_integrable.sub (partialKernel_integrable J)
  have hL : 0 ≤ ∫ t, etaKernel t - partialKernel J t ∂positiveMeasure := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact (remainder_bounds J t ht).1
  have hU : (∫ t, etaKernel t - partialKernel J t ∂positiveMeasure) ≤
      ∫ t, weight t / (2 : ℝ) ^ J ∂positiveMeasure := by
    apply integral_mono_ae hI (weight_integrable.div_const _)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact (remainder_bounds J t ht).2
  rw [integral_sub etaKernel_integrable (partialKernel_integrable J),
    etaKernel_integral, partialKernel_integral] at hL hU
  rw [integral_div, weight_integral] at hU
  exact ⟨hL, hU⟩

/-- Connect the exact integer numerators to the real finite differences. -/
theorem differenceNumerator_readout (J j : ℕ) (hj : j < J) :
    (differenceNumerator J j : ℝ) = (eulerQ J : ℝ) * diff j := by
  unfold differenceNumerator eulerQ diff
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast, Nat.cast_pow]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hrJ : r + 1 ≤ J := by
    have := Finset.mem_range.mp hr
    omega
  have hdvd : r + 1 ∣ J.factorial :=
    Nat.dvd_factorial (by omega) hrJ
  have hmulNat := Nat.div_mul_cancel hdvd
  have hmul : ((J.factorial / (r + 1) : ℕ) : ℝ) * ((r : ℝ) + 1) =
      (J.factorial : ℝ) := by exact_mod_cast hmulNat
  have hdiv : ((J.factorial / (r + 1) : ℕ) : ℝ) =
      (J.factorial : ℝ) / ((r : ℝ) + 1) :=
    (eq_div_iff (by positivity : (r : ℝ) + 1 ≠ 0)).2 hmul
  rw [hdiv, div_pow]
  unfold reciprocal
  ring

theorem eulerNum_readout (J : ℕ) :
    (eulerNum J : ℝ) = 64 * ((2 : ℝ) ^ J * (eulerQ J : ℝ) * eulerPartial J) := by
  unfold eulerNum eulerPartial
  push_cast
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [differenceNumerator_readout J j hj']
  have hp : (2 : ℝ) ^ J =
      (2 : ℝ) ^ (J - (j + 1)) * (2 : ℝ) ^ (j + 1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : j + 1 ≤ J)]
  rw [hp]
  field_simp <;> ring

theorem eulerLower_readout (J : ℕ) :
    (eulerNum J : ℝ) / (eulerDen J : ℝ) = (64 / 63 : ℝ) * eulerPartial J := by
  rw [eulerNum_readout]
  unfold eulerDen
  push_cast
  have hQ : (eulerQ J : ℝ) ≠ 0 := by unfold eulerQ; positivity
  field_simp [hQ] <;> ring

theorem eulerWidth_readout (J : ℕ) :
    (eulerWidth J : ℝ) / (eulerDen J : ℝ) = (64 / 63 : ℝ) / (2 : ℝ) ^ J := by
  unfold eulerWidth eulerDen
  push_cast
  have hQ : (eulerQ J : ℝ) ≠ 0 := by unfold eulerQ; positivity
  field_simp [hQ] <;> ring

/-- Classical enclosure, with no research hypothesis. -/
theorem ZETA7_EULER_ENCLOSURE : EulerEnclosure := by
  intro J
  obtain ⟨hL, hU⟩ := partial_error_bounds J
  rw [add_div, eulerLower_readout, eulerWidth_readout]
  simp only [div_eq_mul_inv] at hL hU ⊢
  constructor <;> linarith only [hL, hU]

/-- The only remaining argument is the actual cofinal arithmetic
certificate. No classical enclosure or soft phase assumption remains
as a theorem argument here. -/
theorem ZETA7_FROM_EULER_COFINALITY (G : CofinalEulerCertificate) :
    Irrational (oddZeta 3) :=
  ZETA7_IRRATIONAL_OF_COFINAL_EULER_CERTIFICATE ZETA7_EULER_ENCLOSURE G

end AttackOnZeta.Zeta7EulerEnclosure
