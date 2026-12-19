import OZDI_asym.DensityOne.QuantConvolution
import OZDI_asym.DensityOne.QuantCoeff
import OZDI_asym.DensityOne.PrimeControl

/-!
# Quantitative differentiation of a finite Dirichlet prefix

Differentiating in a prime coordinate consumes at most a factor q of
the prefix. Strong induction on the arithmetic coefficient absorbs the
proper divisors. Degree induction then recovers the original polynomial.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

open MvPolynomial

variable {s t q : ℕ} {C : ℝ}

/-- The estimate is triangular in n. No division by a coefficient of P
occurs, and no relation assumption is made. -/
theorem partial_prefix (pc : PrimeControl t q C)
    (hc : 2 ≤ C) (hs : (s : ℝ) ≤ C) (ht : (t.factorial : ℝ) ≤ C)
    (hg : ((grid t).card : ℝ) ≤ C) (P : Test) (hP : P.vars ⊆ grid t)
    {E : ℝ} (he : 0 ≤ E) {M : ℕ} (hm : q * M ≤ s)
    (h : ∀ n ≤ q * M, ‖coefficients P n‖ ≤ E) :
    ∀ n ≤ M, ∀ j ∈ grid t, ‖coefficients (pderiv j P) n‖ ≤ E * C ^ (8 * n) := by
  have hc1 : 1 ≤ C := le_trans (by norm_num : (1 : ℝ) ≤ 2) hc
  have hc0 := zero_le_one.trans hc1
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn j hj
    cases n with
    | zero =>
      rw [ArithmeticFunction.map_zero, norm_zero]
      exact mul_nonneg he (pow_nonneg hc0 _)
    | succ k =>
      let B := E * C ^ (8 * k)
      have hb : 0 ≤ B := mul_nonneg he (pow_nonneg hc0 _)
      have hprev (d : ℕ) (hd : d < k + 1) (l : Index) (hl : l ∈ grid t) :
          ‖coefficients (pderiv l P) d‖ ≤ B :=
        (ih d hd (hd.le.trans hn) l hl).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hc1 (Nat.mul_le_mul_left 8 (Nat.le_of_lt_succ hd))) he)
      have hlin (p : Nat.Primes) (hp : p.val ≤ q) :
          ‖∑ l ∈ grid t, coefficients (pderiv l P) (k + 1) * jetAF l p.val‖ ≤ B * C ^ 6 := by
        have hpn := Nat.mul_le_mul hp hn
        exact prime_convolution_bound p P hP (Nat.succ_pos k) (hpn.trans hm) hc hs ht hg hb
          ((h _ hpn).trans (le_mul_of_one_le_right he (one_le_pow₀ hc1))) hprev
      calc
        _ ≤ B * C ^ 6 * C := pc (fun l => coefficients (pderiv l P) (k+1))
          _ (mul_nonneg hb (pow_nonneg hc0 _)) hlin j hj
        _ = E * C ^ (8 * k + 7) := by
          unfold B
          rw [pow_add, show C ^ 7 = C ^ 6 * C from pow_succ _ 6]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc1 (by omega)) he

/-- A bound for the actual uncentered monomial coefficients, including
the constant term. At degree d the only observations are at n ≤ q^d. -/
theorem recover_prefix (pc : PrimeControl t q C) (hq : 1 ≤ q)
    (hc : 2 ≤ C) (hs : (s : ℝ) ≤ C) (ht : (t.factorial : ℝ) ≤ C)
    (hg : ((grid t).card : ℝ) ≤ C) (hcols : 1 + ((monoCols t).card : ℝ) ≤ C)
    (d : ℕ) (hd : d ≤ t) (hsize : q ^ d ≤ s)
    (P : Test) (hP : P.vars ⊆ grid t) (hdeg : P.totalDegree ≤ d)
    {E : ℝ} (he : 0 ≤ E) (h : ∀ n ≤ q ^ d, ‖coefficients P n‖ ≤ E) :
    ∀ e, ‖P.coeff e‖ ≤ E * (C ^ (8 * s + 1)) ^ (d + 1) := by
  have hc1 : 1 ≤ C := le_trans (by norm_num : (1 : ℝ) ≤ 2) hc
  have hc0 := zero_le_one.trans hc1
  have hC : 1 ≤ C ^ (8 * s + 1) := one_le_pow₀ hc1
  induction d generalizing P E with
  | zero =>
    have hconst := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg)
    have h0 := h 1 (by simp)
    have hval : coefficients P 1 = P.coeff 0 := by
      calc
        _ = coefficients (MvPolynomial.C (P.coeff 0)) 1 :=
          congrArg (fun Q : Test => coefficients Q 1) hconst
        _ = _ := by simp [coefficients, ArithmeticFunction.algebraMap_apply_one]
    rw [hval] at h0
    intro e
    refine le_trans ?_ (le_mul_of_one_le_right he (one_le_pow₀ hC))
    by_cases hz : e = 0
    · subst e; exact h0
    · rw [hconst, coeff_C_of_ne_zero hz, norm_zero]
      exact he
  | succ d ih =>
    have hprev : q ^ d ≤ s := (pow_le_pow_right₀ hq (Nat.le_succ d)).trans hsize
    have hm : q * q ^ d ≤ s := by rwa [← pow_succ']
    have hh : ∀ n ≤ q * q ^ d, ‖coefficients P n‖ ≤ E := by rwa [← pow_succ']
    have hder := partial_prefix pc hc hs ht hg P hP he hm hh
    let B := E * C ^ (8 * s)
    let D := B * (C ^ (8 * s + 1)) ^ (d + 1)
    have hb : 0 ≤ B := mul_nonneg he (pow_nonneg hc0 _)
    have hd0 : 0 ≤ D := mul_nonneg hb (pow_nonneg (zero_le_one.trans hC) _)
    have hcoeff (j : Index) (hj : j ∈ grid t) (e : Index →₀ ℕ) :
        ‖(pderiv j P).coeff e‖ ≤ D := by
      refine ih ((Nat.le_succ d).trans hd) hprev (pderiv j P)
        (Finset.Subset.trans (quant_partial_vars P j) hP)
        (quant_partial_degree P j hdeg) hb ?_ e
      intro n hn
      exact (hder n hn j hj).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hc1 (Nat.mul_le_mul_left 8 (hn.trans hprev))) he)
    have hone : ‖coefficients P 1‖ ≤ D :=
      (h 1 (one_le_pow₀ hq)).trans ((le_mul_of_one_le_right he (one_le_pow₀ hc1)).trans
        (le_mul_of_one_le_right hb (one_le_pow₀ hC)))
    intro e
    calc
      _ ≤ (1 + ((monoCols t).card : ℝ)) * D :=
        coeff_from_partials P hP hd0 hone hcoeff (hdeg.trans hd) mono_unit_bound e
      _ ≤ C * D := mul_le_mul_of_nonneg_right hcols hd0
      _ = _ := by
        unfold D B
        rw [pow_succ (C ^ (8 * s + 1)) (d + 1), pow_succ C (8 * s)]
        ring

end Secondgen.Admission.OZDIAsym.DensityOne

end
