import PrimeRootDensity
import RHRedPrimeRoot.Spine.Principal
import KTheta6N.Spine.KTArchStirling

/-!
Ten arithmetic inputs for the prime-root binomial comparison.
Only the root-chain, divisor, elementary analytic and binomial results are used.
There is no assertion of an eventual sign for the comparison.
-/

noncomputable section
namespace RHRedPrimeRoot.BinomialTen

open Finset ArithmeticFunction PrimeSeedAdmissibility

/-- 01. The root and depth which define the filter are unique. -/
theorem rootDepth (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∃! z : ℕ × ℕ, IsPrimeRoot z.1 ∧ primeChain z.1 z.2 = p :=
  prime_root_unique_decomposition p hp hp3

/-- 02. Uniform finite cost of throwing out all small-root chains. -/
theorem smallRootCount (X h : ℕ) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p ≤ X ∧ ∃ r j : ℕ, IsPrimeRoot r ∧ r ≤ h ∧ primeChain r j = p) :
    S.card ≤ rootCount h * (Nat.log 2 (X + 1) + 1) := by
  let boxes := (primeRootsUpTo h).product (range (Nat.log 2 (X + 1) + 1))
  have sub : S ⊆ boxes.image (fun z => primeChain z.1 z.2) := by
    intro p hp
    obtain ⟨hpX, r, j, hr, hsmall, heq⟩ := hs p hp
    have hg := primeChain_growth hr.1 hr.2.1 j
    rw [heq] at hg
    have hpow : 2 ^ j ≤ X + 1 := by
      calc
        2 ^ j ≤ 2 ^ j * (r + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        _ ≤ p + 1 := hg
        _ ≤ X + 1 := Nat.succ_le_succ hpX
    have hj : j ≤ Nat.log 2 (X+1) := Nat.le_log_of_pow_le (by decide) hpow
    refine mem_image.mpr ⟨(r,j), ?_, heq⟩
    exact mem_product.mpr ⟨mem_primeRootsUpTo.mpr ⟨hsmall, hr⟩,
      mem_range.mpr (Nat.lt_succ_of_le hj)⟩
  calc
    S.card ≤ (boxes.image (fun z => primeChain z.1 z.2)).card := card_le_card sub
    _ ≤ boxes.card := card_image_le
    _ = _ := by simp only [boxes, card_product, card_range, rootCount]

/-- 03. The floor sum with the logarithmic factorial on the left. -/
theorem factorialFloor (N : ℕ) :
    Real.log (N.factorial : ℝ) = ∑ d ∈ Icc 1 N, Λ d * ((N / d : ℕ) : ℝ) := by
  have fac : Real.log (N.factorial : ℝ) = ∑ n ∈ Icc 1 N, Real.log (n : ℝ) := by
    induction N with
    | zero => simp
    | succ n ih =>
      have hn : (0 : ℝ) < (n.succ : ℝ) := by positivity
      have hf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul hn.ne' hf.ne',
        sum_Icc_succ_top (show 1 ≤ n + 1 by omega), ih, add_comm]
  calc
    _ = ∑ n ∈ Icc 1 N, Real.log (n : ℝ) := fac
    _ = ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, Λ d :=
      sum_congr rfl fun _ _ => vonMangoldt_sum.symm
    _ = ∑ d ∈ Icc 1 N, ∑ _m ∈ Icc 1 (N / d), Λ d :=
      RHRedPrimeRoot.divisor_swap N (fun d _ => Λ d)
    _ = _ := by
      refine sum_congr rfl fun d _ => ?_
      simp [Nat.card_Icc, mul_comm]

/-- 04. Explicit error interval for the factorial main term. -/
theorem factorialRemainder (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * Real.log N - N ≤ Real.log (N.factorial : ℝ) ∧
    Real.log (N.factorial : ℝ) ≤ (N : ℝ) * Real.log N - N + Real.log N / 2 + 1 :=
  ⟨KTheta.Stage3.Arch.log_factorial_ge N, KTheta.Stage3.Arch.log_factorial_le hN⟩

/-- 05. Modulus one leaves every Mangoldt term in the sum. -/
theorem harmonicAll :
    ∃ C : ℝ, ∀ N : ℕ, |(∑ d ∈ Icc 1 N, Λ d / (d : ℝ)) - Real.log N| ≤ C := by
  simpa using RHRedPrimeRoot.principal_harmonic_bound 1

/-- 06. All higher prime powers together have square-root size. -/
theorem higherPowers :
    ∃ C : ℝ, ∀ x : ℝ, Chebyshev.psi x - Chebyshev.theta x ≤ C * Real.sqrt x :=
  Chebyshev.psi_sub_theta_le_mul_sqrt

/-- 07. For h^2 ≤ N the deleted powers with base ≤ h contain two copies
of the log-LCM sum at h. Each p^j ≤ h supplies p^(2j-1) and p^(2j). -/
theorem deletedLower (h N : ℕ) (hh : 1 ≤ h) (hsq : h^2 ≤ N) :
    2 * ((h : ℝ) * Real.log 2 - Real.log ((h : ℝ) + 1)) ≤ 2 * Chebyshev.psi h ∧
    2 * Chebyshev.psi h ≤ ∑ p ∈ Nat.primesLE h, (Nat.log p N : ℝ) * Real.log p := by
  refine ⟨mul_le_mul_of_nonneg_left (Chebyshev.psi_ge h) (by norm_num), ?_⟩
  rw [Chebyshev.psi_eq_sum_mul_log_prime, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hpr : p.Prime := (Nat.mem_primesLE.mp hp).2
  have hlog : 2 * Nat.log p h ≤ Nat.log p N := by
    apply Nat.le_log_of_pow_le hpr.one_lt
    rw [Nat.mul_comm 2 (Nat.log p h), pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self p (by omega : h ≠ 0)) 2).trans hsq
  have hc : (2 : ℝ) * Nat.log p h ≤ (Nat.log p N : ℝ) := by exact_mod_cast hlog
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (Real.log_nonneg (by exact_mod_cast hpr.one_le))

/-- 08. Full weight below x, linear weight between x and 2x, zero above. -/
theorem dyadicWeight (u : ℝ) :
    max (2*u-1) 0 - 2*max (u-1) 0 = min 1 (max (2*u-1) 0) := by
  rcases le_total u 1 with hu | hu
  · rw [max_eq_right (sub_nonpos.mpr hu), min_eq_right (show max (2*u-1) 0 ≤ 1 from max_le (by linarith) (by norm_num))]
    ring
  · rw [max_eq_left (show 0 ≤ 2*u-1 by linarith), max_eq_left (sub_nonneg.mpr hu),
        min_eq_left (show 1 ≤ 2*u-1 by linarith)]
    ring

/-- 09. Each power of p contributes exactly one carry or none. -/
theorem centralCarries (N p : ℕ) (hp : p.Prime) :
    (Nat.centralBinom N).factorization p =
      ((Ico 1 (Nat.log p (N+N) + 1)).filter
        (fun i => p^i ≤ N % p^i + N % p^i)).card := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  exact Nat.factorization_choose' (n := N) (k := N) (b := Nat.log p (N+N)+1) hp (Nat.lt_succ_self _)

/-- 10. Explicit two-sided comparison at every integer, including zero. -/
theorem centralBounds (N : ℕ) :
    Nat.centralBinom N ≤ 4^N ∧ 4^N ≤ (2*N+1) * Nat.centralBinom N := by
  refine ⟨Nat.centralBinom_le_four_pow N, ?_⟩
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact Nat.four_pow_le_two_mul_add_one_mul_central_binom N

end RHRedPrimeRoot.BinomialTen
end

#check RHRedPrimeRoot.BinomialTen.rootDepth
#print axioms RHRedPrimeRoot.BinomialTen.rootDepth
#check RHRedPrimeRoot.BinomialTen.smallRootCount
#print axioms RHRedPrimeRoot.BinomialTen.smallRootCount
#check RHRedPrimeRoot.BinomialTen.factorialFloor
#print axioms RHRedPrimeRoot.BinomialTen.factorialFloor
#check RHRedPrimeRoot.BinomialTen.factorialRemainder
#print axioms RHRedPrimeRoot.BinomialTen.factorialRemainder
#check RHRedPrimeRoot.BinomialTen.harmonicAll
#print axioms RHRedPrimeRoot.BinomialTen.harmonicAll
#check RHRedPrimeRoot.BinomialTen.higherPowers
#print axioms RHRedPrimeRoot.BinomialTen.higherPowers
#check RHRedPrimeRoot.BinomialTen.deletedLower
#print axioms RHRedPrimeRoot.BinomialTen.deletedLower
#check RHRedPrimeRoot.BinomialTen.dyadicWeight
#print axioms RHRedPrimeRoot.BinomialTen.dyadicWeight
#check RHRedPrimeRoot.BinomialTen.centralCarries
#print axioms RHRedPrimeRoot.BinomialTen.centralCarries
#check RHRedPrimeRoot.BinomialTen.centralBounds
#print axioms RHRedPrimeRoot.BinomialTen.centralBounds
