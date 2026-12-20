import CXFourthConverse.Spine.Integrated
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CX_PNT_Q_FOURTH.main
import Mathlib.NumberTheory.Chebyshev

/-!
The arithmetic step uses the prefix sum identity on both sides.
At the upper endpoint j = N the von Mangoldt summand is zero.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse

open Filter RHRed.FourthConverse

def logC (N : ℕ) : ℝ := Real.log (primeProduct N : ℝ)

def lcmProduct (N : ℕ) : ℕ := ∏ k ∈ Finset.range N, Nat.lcmUpto k

private theorem icc_range (k : ℕ) : Finset.Icc 0 k = Finset.range (k+1) := by
  ext i
  simp [Nat.lt_succ_iff]

theorem theta_nat (k : ℕ) :
    Chebyshev.theta k = ∑ n ∈ Finset.range (k+1), primeWeight n := by
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, icc_range, Finset.sum_filter] <;> rfl

theorem psi_nat (k : ℕ) :
    Chebyshev.psi k = ∑ n ∈ Finset.range (k+1), ArithmeticFunction.vonMangoldt n := by
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, icc_range]

theorem logC_eq_prefix (N : ℕ) :
    logC N = ∑ k ∈ Finset.range N, Chebyshev.theta k := by
  by_cases h : N = 0
  · simp [h, logC, primeProduct]
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast h
  have he := log_product_riesz N
  rw [SplitPNT.riesz, ← SplitPNT.prefix_eq_riesz] at he
  simp only [theta_nat]
  unfold logC
  exact (div_mul_cancel₀ _ hN).symm.trans
    ((congrArg (fun x : ℝ => x * (N : ℝ)) he).trans (div_mul_cancel₀ _ hN))

theorem primeSum_eq_prefix (N : ℕ) :
    RHRed.primeSum N = ∑ k ∈ Finset.range N, Chebyshev.psi k := by
  simp only [psi_nat]
  rw [SplitPNT.prefix_total, RHRed.primeSum, icc_range, Finset.sum_range_succ,
    sub_self, zero_mul, add_zero]

theorem log_lcmProduct (N : ℕ) :
    Real.log (lcmProduct N : ℝ) = RHRed.primeSum N := by
  have hn (k : ℕ) (_ : k ∈ Finset.range N) : (Nat.lcmUpto k : ℝ) ≠ 0 := by
    exact_mod_cast Nat.lcmUpto_ne_zero k
  rw [lcmProduct, Nat.cast_prod, Real.log_prod hn, primeSum_eq_prefix]
  exact Finset.sum_congr rfl fun k _ => (Chebyshev.psi_eq_log_lcmUpto k).symm

/-- All higher prime powers together cost at most A N sqrt(N). -/
theorem prime_power_gap :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ, 0 ≤ RHRed.primeSum N - logC N ∧
      RHRed.primeSum N - logC N ≤ A * ((N : ℝ) * Real.sqrt N) := by
  obtain ⟨D, hD⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨|D|, abs_nonneg _, ?_⟩
  intro N
  rw [primeSum_eq_prefix, logC_eq_prefix, ← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_nonneg fun k _ => sub_nonneg.mpr (Chebyshev.theta_le_psi k)
  calc
    _ ≤ ∑ _k ∈ Finset.range N, |D| * Real.sqrt N := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkN : (k : ℝ) ≤ N := Nat.cast_le.mpr (Finset.mem_range.mp hk).le
      exact (hD k).trans (mul_le_mul (le_abs_self D) (Real.sqrt_le_sqrt hkN)
        (Real.sqrt_nonneg _) (abs_nonneg D))
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
      ring

/-- An arithmetic equivalence independent of any hypothesis on zeros. -/
theorem psi_iff_prime_lower : RootLower RHRed.primeSum ↔ RootLower logC := by
  obtain ⟨A, hA, gap⟩ := prime_power_gap
  constructor
  · rintro ⟨K, hK, h⟩
    refine ⟨K+A, add_nonneg hK hA, fun N hN => ?_⟩
    linarith only [h N hN, (gap N).2]
  · rintro ⟨K, hK, h⟩
    exact ⟨K, hK, fun N hN => (h N hN).trans (sub_nonneg.mp (gap N).1)⟩

/-- One constant for all positive m, including the first few fourth powers. -/
def FourthRootLower : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, 1 ≤ m →
    (m : ℝ)^8 / 2 - K * (m : ℝ)^6 ≤ logC (m^4)

private theorem sqrt_fourth (m : ℕ) : Real.sqrt ((m : ℝ)^4) = (m : ℝ)^2 := by
  rw [show (m : ℝ)^4 = ((m : ℝ)^2)^2 by ring, Real.sqrt_sq (sq_nonneg (m : ℝ))]

theorem fourth_of_all (h : RootLower logC) : FourthRootLower := by
  obtain ⟨K, hK, low⟩ := h
  refine ⟨K, hK, fun m hm => ?_⟩
  have hc := low (m^4) (one_le_pow₀ hm)
  rw [Nat.cast_pow, sqrt_fourth] at hc
  linarith only [hc]

/-- At the existing square endpoint, take n=m² before removing prime powers. -/
theorem fourth_of_prime_squares (h : RHRed.PrimeSquareLower) : FourthRootLower := by
  obtain ⟨A, hA, gap⟩ := prime_power_gap
  obtain ⟨K, hK, low⟩ := h
  refine ⟨K+A, add_nonneg hK hA, fun m hm => ?_⟩
  have hc := low (m^2) (one_le_pow₀ hm)
  rw [Nat.cast_pow, show (m^2)^2 = m^4 by ring] at hc
  have hg := (gap (m^4)).2
  rw [Nat.cast_pow, sqrt_fourth] at hg
  linarith only [hc, hg]

theorem cx_of_fourth (h : FourthRootLower) : CX_PNT_Q_FOURTH := by
  obtain ⟨K, hK, low⟩ := h
  intro a ha _
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (1 : ℝ) ≤ (m : ℝ)^4 := one_le_pow₀ hm'
  have hp := Real.rpow_le_rpow_of_exponent_le h1 ha.le
  rw [← Real.sqrt_eq_rpow, sqrt_fourth] at hp
  rw [Nat.cast_pow]
  apply (le_div_iff₀ (zero_lt_one.trans_le h1)).mpr
  refine le_trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hp hK) _) (by positivity)) ?_
  have hlow := low m hm
  unfold logC at hlow
  linarith only [hlow]

end Secondgen.Admission.OddURH.PrincipalFourth.Converse

end
