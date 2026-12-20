import FRONTIER_PRIME.Euler.IdealSieve
import FRONTIER_PRIME.Euler.PrimeFibres
import FRONTIER_PRIME.Expanded
import FRONTIER_PRIME.Euler.BoundaryFactor

namespace FrontierPrime.Expanded
open Filter NumberField TheEndOfRH
open scoped Topology
set_option autoImplicit false

variable (K : Type) [Field K] [NumberField K]

noncomputable def sieveProduct (S : Finset ℕ) (z : ℂ) : ℂ :=
  ∏ P ∈ EP.T K S, (1 - EP.weight K z P)

theorem sieve_limit (F : DedekindContinuation K) {z : ℂ} (hz : 1 < z.re) :
    Tendsto (fun S : Finset ℕ => sieveProduct K S z * F.value z) atTop (𝓝 1) := by
  rw [F.euler_agreement z hz]
  exact EP.tendsto_sieve K hz (EP.T K)
    (fun _ _ hp => EP.prime_of_mem_T K hp) (fun _ hp => EP.eventually_mem_T K hp)

theorem continuation_nonzero_right (F : DedekindContinuation K)
    {z : ℂ} (hz : 1 < z.re) : F.value z ≠ 0 := by
  intro h
  have ht := sieve_limit K F hz
  simp only [h, mul_zero] at ht
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds ht)

private theorem norm_gt_one {P : Ideal (𝓞 K)} (hp : Prime P) :
    1 < Ideal.absNorm P := by
  have hn : Ideal.absNorm P ≠ 0 := fun h => hp.ne_zero (Ideal.absNorm_eq_zero_iff.mp h)
  have hu : Ideal.absNorm P ≠ 1 := by
    intro h
    have he : P = 1 := (Ideal.absNorm_eq_one_iff.mp h).trans Ideal.one_eq_top.symm
    exact hp.not_dvd_one (dvd_of_eq he)
  omega

private theorem weight_exp {P : Ideal (𝓞 K)} (hp : Prime P) (z : ℂ) :
    EP.weight K z P = Complex.exp (-(Real.log (Ideal.absNorm P) : ℂ) * z) := by
  have hn : Ideal.absNorm P ≠ 0 := by have := norm_gt_one K hp; omega
  rw [EP.weight, LSeries.term_of_ne_zero hn, one_div,
    Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), ← Complex.natCast_log,
    ← Complex.exp_neg, neg_mul]


private theorem weight_triple {P : Ideal (𝓞 K)} (hp : Prime P) {x : ℝ} (hx : 1 < x)
    (t : ℝ) :
    ‖1 - EP.weight K (x : ℂ) P‖ ^ 3 *
        ‖1 - EP.weight K ((x : ℂ) + (t : ℂ) * Complex.I) P‖ ^ 4 *
        ‖1 - EP.weight K ((x : ℂ) + (2 : ℂ) * (t : ℂ) * Complex.I) P‖ ≤ 1 := by
  let a := Real.log (Ideal.absNorm P : ℝ)
  let r := Real.exp (-a * x)
  let u := Complex.exp (-(a : ℂ) * ((t : ℂ) * Complex.I))
  have ha : 0 < a := Real.log_pos (by exact_mod_cast norm_gt_one K hp)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) (zero_lt_one.trans hx))
  have hu : ‖u‖ = 1 := by simp [u, Complex.norm_exp, Complex.mul_re]
  have hw : EP.weight K (x : ℂ) P = (r : ℂ) := by
    rw [weight_exp K hp]
    simp only [r, a, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
  have ht : EP.weight K ((x : ℂ) + (t : ℂ) * Complex.I) P = (r : ℂ) * u := by
    rw [weight_exp K hp, mul_add, Complex.exp_add, ← hw, weight_exp K hp]
  have ht' : EP.weight K ((x : ℂ) + (2 : ℂ) * (t : ℂ) * Complex.I) P = (r : ℂ) * u^2 := by
    rw [weight_exp K hp, mul_add, Complex.exp_add, ← hw, weight_exp K hp]
    unfold u a
    rw [pow_two, ← Complex.exp_add (-(Real.log (Ideal.absNorm P) : ℂ) * ((t : ℂ) * Complex.I))]
    congr 2
    ring
  rw [hw, ht, ht']
  exact geometric_inequality (Real.exp_pos _).le hr hu

private theorem product_triple (S : Finset ℕ) {x : ℝ} (hx : 1 < x) (t : ℝ) :
    ‖sieveProduct K S (x : ℂ)‖ ^ 3 *
        ‖sieveProduct K S ((x : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 *
        ‖sieveProduct K S ((x : ℂ) + (2 : ℂ) * (t : ℂ) * Complex.I)‖ ≤ 1 := by
  simp only [sieveProduct, norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_one (fun _ _ => by positivity)
    (fun P hP => weight_triple K (EP.prime_of_mem_T K hP) hx t)

theorem continuation_triple (F : DedekindContinuation K) (t x : ℝ) (hx : 1 < x) :
    1 ≤ ‖F.value (x : ℂ)‖ ^ 3 * ‖F.value ((x : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 *
      ‖F.value ((x : ℂ) + (2 : ℂ) * (t : ℂ) * Complex.I)‖ := by
  let z := (x : ℂ) + (t : ℂ) * Complex.I
  let w := (x : ℂ) + (2 : ℂ) * (t : ℂ) * Complex.I
  have hx' : 1 < (x : ℂ).re := hx
  have hz : 1 < z.re := by simpa [z, Complex.mul_re] using hx
  have hw : 1 < w.re := by simpa [w, Complex.mul_re] using hx
  have ht := (((sieve_limit K F hx').norm.pow 3).mul
    ((sieve_limit K F hz).norm.pow 4)).mul (sieve_limit K F hw).norm
  simp only [norm_one, one_pow, one_mul] at ht
  apply le_of_tendsto ht
  refine Eventually.of_forall fun S => ?_
  simp only [norm_mul, mul_pow]
  calc
    _ = (‖sieveProduct K S (x : ℂ)‖^3 * ‖sieveProduct K S z‖^4 * ‖sieveProduct K S w‖) *
         (‖F.value (x : ℂ)‖^3 * ‖F.value z‖^4 * ‖F.value w‖) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (product_triple K S hx t)

end FrontierPrime.Expanded
