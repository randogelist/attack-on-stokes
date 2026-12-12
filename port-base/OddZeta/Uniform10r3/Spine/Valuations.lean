import OddZeta.Uniform10r3.Spine.Scale

/-! Lower bounds at finitely many primes can be summed once they include
all denominator primes. Omitted numerator primes have the correct sign. -/
noncomputable section
namespace UniformOddZeta

def primeMass (S : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ S, (n.factorization p : ℝ) * Real.log (p : ℝ)

theorem primeMass_eq (n : ℕ) (S : Finset ℕ) (h : n.primeFactors ⊆ S) :
    primeMass S n = Real.log (n : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  symm
  apply Finset.sum_subset h
  intro p _ hp
  have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
  rw [hz, Nat.cast_zero, zero_mul]

theorem primeMass_le (n : ℕ) (S : Finset ℕ) :
    primeMass S n ≤ Real.log (n : ℝ) := by
  rw [← primeMass_eq n (S ∪ n.primeFactors) Finset.subset_union_right]
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
  intro p hp hs
  have hm := (Finset.mem_union.mp hp).resolve_left hs
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hm).one_le
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h1)

theorem sum_padic_le (q : ℚ) (hq : q ≠ 0) (S : Finset ℕ)
    (hp : ∀ p ∈ S, Nat.Prime p) (hden : q.den.primeFactors ⊆ S) :
    (∑ p ∈ S, (padicValRat p q : ℝ) * Real.log (p : ℝ)) ≤ Real.log |(q : ℝ)| := by
  have he : (∑ p ∈ S, (padicValRat p q : ℝ) * Real.log (p : ℝ)) =
      primeMass S q.num.natAbs - primeMass S q.den := by
    unfold primeMass
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p h => ?_
    rw [Nat.factorization_def _ (hp p h), Nat.factorization_def _ (hp p h),
      padicValRat_def, padicValInt, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_mul]
  have hn : (q.num : ℝ) ≠ 0 := by
    intro hz
    have hh : (q : ℝ) = 0 := by rw [Rat.cast_def, hz, zero_div]
    exact hq (by exact_mod_cast hh)
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  rw [he, primeMass_eq q.den S hden, Real.log_abs, Rat.cast_def, Real.log_div hn hd]
  have hh := primeMass_le q.num.natAbs S
  rw [Nat.cast_natAbs, Int.cast_abs, Real.log_abs] at hh
  linarith only [hh]

theorem local_to_global (q : ℚ) (hq : q ≠ 0) (S : Finset ℕ)
    (hp : ∀ p ∈ S, Nat.Prime p) (hden : q.den.primeFactors ⊆ S)
    (w : ℕ → ℝ) (hw : ∀ p ∈ S, w p ≤ padicValRat p q) :
    (∑ p ∈ S, w p * Real.log (p : ℝ)) ≤ Real.log |(q : ℝ)| := by
  refine le_trans (Finset.sum_le_sum ?_) (sum_padic_le q hq S hp hden)
  intro p h
  exact mul_le_mul_of_nonneg_right (hw p h)
    (Real.log_nonneg (by exact_mod_cast (hp p h).one_le))

/-- A finite certificate for a single cleared rational determinant. -/
def PrimeCertificate (r t : ℕ) (g : ℝ) (q : ℚ) : Prop :=
  ∃ (S : Finset ℕ) (w : ℕ → ℝ), (∀ p ∈ S, Nat.Prime p) ∧ q.den.primeFactors ⊆ S ∧
    (∀ p ∈ S, w p ≤ padicValRat p q) ∧
    arithmeticRate (ratio r) g - 1 / 2000 ≤
      (∑ p ∈ S, w p * Real.log (p : ℝ)) / ((r : ℝ) * (M t : ℝ)) ^ 2 +
        2 * C (ratio r) ^ 2 * Real.log (M t)

theorem certificate_lower (r t : ℕ) (g : ℝ) (q : ℚ) (hq : q ≠ 0)
    (h : PrimeCertificate r t g q) :
    arithmeticRate (ratio r) g - 1 / 2000 ≤ scaledLog r t q := by
  obtain ⟨S, w, hp, hden, hw, hsum⟩ := h
  have he := local_to_global q hq S hp hden w hw
  unfold scaledLog
  exact hsum.trans (add_le_add (div_le_div_of_nonneg_right he (sq_nonneg _)) le_rfl)

end UniformOddZeta
