import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.Core

/-!
# The BKQR prime-pair definition

An index `k`, `n` or `j` here represents the paper's positive integer
`k + 1`, `n + 1` or `j + 1`. The bound `X` on primes is inclusive.
The numerical value at a cutoff with zero mass has no effect on a limit.
-/

noncomputable section

open Filter
open scoped BigOperators ComplexConjugate Topology

namespace BKQ

/-- For primes, the divisibility test is equivalent to p ≡ 1 modulo (j+1)!. -/
def primeWindow (j X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter fun p =>
    p.Prime ∧ (j + 1).factorial ∣ p - 1

/-- The valuation uses the whole base, including when the base is composite. -/
theorem wholeBase_iff (k h b : ℕ) (hb : b ≠ 0) :
    oddOrder k ^ h ∣ b ↔ h ≤ padicValNat (oddOrder k) b :=
  Nat.pow_dvd_iff_le_padicValNat (by unfold oddOrder; omega) hb

def primeWeight (k p : ℕ) : ℝ :=
  1 - 1 / (oddOrder k : ℝ) ^ (5 * padicValNat (oddOrder k) (p - 1))

/-- The endpoint m = p is excluded from the harmonic sum. -/
def primePhase (k p : ℕ) : ℝ :=
  (p : ℝ) ^ (3 * (k + 1) - 1) * ((p : ℝ) - 1) *
    ∑ m ∈ Finset.Ico 1 p, 1 / (m : ℝ) ^ oddOrder k

/-- Integer distance from x is |x − round x|. The zeroth power is constant 1. -/
def pairKernel (n : ℕ) (x : ℝ) : ℝ :=
  (1 - 2 * |x - (round x : ℝ)|) ^ n

def pairMass (k j X : ℕ) : ℝ :=
  ∑ p ∈ primeWindow j X, primeWeight k p

/-- Both sums run over the same finite set, so diagonal pairs are included. -/
def pairAverage (k n j X : ℕ) : ℝ :=
  (∑ p ∈ primeWindow j X, ∑ q ∈ primeWindow j X,
    primeWeight k p * primeWeight k q *
      pairKernel n (primePhase k p - primePhase k q)) / pairMass k j X ^ 2

/-- Take X to infinity for each fixed j before letting j tend to infinity.
There is no arithmetic evaluation of the coefficient in this definition. -/
def PairLaw (coeff : ℕ → ℕ → ℝ) : Prop :=
  (∀ k j : ℕ, ∀ᶠ X in atTop, 0 < pairMass k j X) ∧
  ∀ k n : ℕ, ∃ row : ℕ → ℝ,
    (∀ j, Tendsto (pairAverage k n j) atTop (𝓝 (row j))) ∧
    Tendsto row atTop (𝓝 (coeff k n))

theorem primeWeight_nonneg (k p : ℕ) : 0 ≤ primeWeight k p := by
  have hg : (1 : ℝ) < oddOrder k := by
    exact_mod_cast (show 1 < oddOrder k by unfold oddOrder; omega)
  unfold primeWeight
  apply sub_nonneg.mpr
  have hpow : (1 : ℝ) ≤ (oddOrder k : ℝ) ^ (5 * padicValNat (oddOrder k) (p - 1)) :=
    one_le_pow₀ hg.le
  simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one hpow

theorem primeWeight_pos (k p : ℕ) (hp : 1 < p) (hd : oddOrder k ∣ p - 1) :
    0 < primeWeight k p := by
  have hg : (1 : ℝ) < oddOrder k := by
    exact_mod_cast (show 1 < oddOrder k by unfold oddOrder; omega)
  have hv : 1 ≤ padicValNat (oddOrder k) (p - 1) :=
    (wholeBase_iff k 1 (p - 1) (by omega)).mp (by simpa only [pow_one] using hd)
  have he : 5 * padicValNat (oddOrder k) (p - 1) ≠ 0 := by omega
  unfold primeWeight
  apply sub_pos.mpr
  simpa only [div_one] using one_div_lt_one_div_of_lt zero_lt_one (one_lt_pow₀ hg he)

/-- One prime in the progression of modulus g · (j+1)! suffices for every
larger cutoff. No asymptotic count of primes is required here. -/
theorem pairMass_eventually_pos (k j : ℕ) :
    ∀ᶠ X in atTop, 0 < pairMass k j X := by
  have hq : oddOrder k * (j + 1).factorial ≠ 0 :=
    mul_ne_zero (by unfold oddOrder; omega) (Nat.factorial_ne_zero _)
  obtain ⟨p, hp, hp', hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq 1 (a := 1) hq (by simp)
  have hd : oddOrder k * (j + 1).factorial ∣ p - 1 := hmod.symm.dvd'
  have hg : oddOrder k ∣ p - 1 := (dvd_mul_right _ _).trans hd
  have hj : (j + 1).factorial ∣ p - 1 := (dvd_mul_left _ _).trans hd
  filter_upwards [eventually_ge_atTop p] with X hX
  have hmem : p ∈ primeWindow j X :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp', hj⟩
  unfold pairMass
  exact Finset.sum_pos' (fun q _ => primeWeight_nonneg k q)
    ⟨p, hmem, primeWeight_pos k p hp hg⟩

theorem pairLaw_of_limits {coeff : ℕ → ℕ → ℝ}
    (h : ∀ k n : ℕ, ∃ row : ℕ → ℝ,
      (∀ j, Tendsto (pairAverage k n j) atTop (𝓝 (row j))) ∧
      Tendsto row atTop (𝓝 (coeff k n))) :
    PairLaw coeff :=
  ⟨pairMass_eventually_pos, h⟩

theorem pairLaw_unique {a b : ℕ → ℕ → ℝ} (ha : PairLaw a) (hb : PairLaw b) :
    a = b := by
  funext k n
  obtain ⟨u, hu, hua⟩ := ha.2 k n
  obtain ⟨v, hv, hvb⟩ := hb.2 k n
  have huv : u = v := funext fun j => tendsto_nhds_unique (hu j) (hv j)
  rw [huv] at hua
  exact tendsto_nhds_unique hua hvb

theorem pairMass_square (k j X : ℕ) :
    (∑ p ∈ primeWindow j X, ∑ q ∈ primeWindow j X,
      primeWeight k p * primeWeight k q) = pairMass k j X ^ 2 := by
  unfold pairMass
  rw [pow_two, Finset.sum_mul]
  simp_rw [Finset.mul_sum]

theorem pairAverage_first (k j X : ℕ) (hm : 0 < pairMass k j X) :
    pairAverage k 0 j X = 1 := by
  simp only [pairAverage, pairKernel, pow_zero, mul_one]
  rw [pairMass_square, div_self (pow_ne_zero 2 hm.ne')]

theorem pairLaw_first {a : ℕ → ℕ → ℝ} (ha : PairLaw a) (k : ℕ) : a k 0 = 1 := by
  obtain ⟨u, hu, hlim⟩ := ha.2 k 0
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  apply tendsto_nhds_unique_of_eventuallyEq hlim hc
  filter_upwards with j
  apply tendsto_nhds_unique_of_eventuallyEq (hu j) hc
  filter_upwards [ha.1 k j] with X hX
  exact pairAverage_first k j X hX

theorem pairKernel_mem_Icc (n : ℕ) (x : ℝ) :
    pairKernel n x ∈ Set.Icc (0 : ℝ) 1 := by
  have h₀ : 0 ≤ 1 - 2 * |x - (round x : ℝ)| := by linarith [abs_sub_round x]
  have h₁ : 1 - 2 * |x - (round x : ℝ)| ≤ 1 := by
    exact sub_le_self _ (mul_nonneg (by norm_num) (abs_nonneg _))
  exact ⟨pow_nonneg h₀ n, pow_le_one₀ h₀ h₁⟩

theorem pairAverage_mem_Icc (k n j X : ℕ) (hm : 0 < pairMass k j X) :
    pairAverage k n j X ∈ Set.Icc (0 : ℝ) 1 := by
  unfold pairAverage
  constructor
  · refine div_nonneg (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => ?_)
      (sq_nonneg _)
    exact mul_nonneg (mul_nonneg (primeWeight_nonneg k p) (primeWeight_nonneg k q))
      (pairKernel_mem_Icc n _).1
  · apply (div_le_iff₀ (pow_pos hm 2)).mpr
    rw [one_mul, ← pairMass_square]
    refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
    exact mul_le_of_le_one_right
      (mul_nonneg (primeWeight_nonneg k p) (primeWeight_nonneg k q))
      (pairKernel_mem_Icc n _).2

theorem pairLaw_mem_Icc {a : ℕ → ℕ → ℝ} (ha : PairLaw a) (k n : ℕ) :
    a k n ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨u, hu, hlim⟩ := ha.2 k n
  apply isClosed_Icc.mem_of_tendsto hlim
  filter_upwards with j
  apply isClosed_Icc.mem_of_tendsto (hu j)
  filter_upwards [ha.1 k j] with X hX
  exact pairAverage_mem_Icc k n j X hX

/-- Fourier character at integer frequency ℓ. -/
def phaseChar (ℓ : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * ℓ : ℝ) : ℂ) * (x : ℂ) * Complex.I)

theorem phaseChar_sub (ℓ : ℤ) (x y : ℝ) :
    phaseChar ℓ (x - y) = phaseChar ℓ x * conj (phaseChar ℓ y) := by
  unfold phaseChar
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

def primeMoment (k j X : ℕ) (ℓ : ℤ) : ℂ :=
  (∑ p ∈ primeWindow j X, (primeWeight k p : ℂ) * phaseChar ℓ (primePhase k p)) /
    (pairMass k j X : ℂ)

/-- The Fourier moment for all ordered pairs factors at every cutoff.
This reduces the oscillatory part of the proof to individual prime sums. -/
theorem pairMoment_factor (k j X : ℕ) (ℓ : ℤ) :
    (∑ p ∈ primeWindow j X, ∑ q ∈ primeWindow j X,
      (primeWeight k p : ℂ) * (primeWeight k q : ℂ) *
        phaseChar ℓ (primePhase k p - primePhase k q)) / (pairMass k j X : ℂ) ^ 2 =
    primeMoment k j X ℓ * conj (primeMoment k j X ℓ) := by
  unfold primeMoment
  rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, pow_two]
  apply congrArg (fun z : ℂ => z / ((pairMass k j X : ℂ) * (pairMass k j X : ℂ)))
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [phaseChar_sub, map_mul, Complex.conj_ofReal]
  ring

end BKQ

end
