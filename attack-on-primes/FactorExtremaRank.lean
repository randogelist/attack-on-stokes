import DivisorComplement
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-!
# Rank symmetry of the divisor lattice

The natural rank of a divisor is `Ω(d)`, the number of prime factors counted
with multiplicity.  Divisor complementation sends rank `k` to rank
`Ω(n)-k`, yielding an exact palindromy of finite rank slices.

Prepared source is universal and example-free. It is not a native work pass or
final certification claim.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Rank

/-- Divisors of `n` at a prescribed `Ω`-rank. -/
def rankSlice (n k : ℕ) : Finset ℕ :=
  n.divisors.filter fun d => ArithmeticFunction.Ω d = k

@[simp] theorem mem_rankSlice {n k d : ℕ} :
    d ∈ rankSlice n k ↔ d ∈ n.divisors ∧ ArithmeticFunction.Ω d = k := by
  simp [rankSlice]

/-- Complementary divisor ranks add to the total rank. -/
theorem omega_add_omega_complement {n d : ℕ} (hn : 0 < n)
    (hd : d ∈ n.divisors) :
    ArithmeticFunction.Ω d + ArithmeticFunction.Ω (n / d) =
      ArithmeticFunction.Ω n := by
  have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hqpos : 0 < n / d :=
    Nat.div_pos (Nat.le_of_dvd hn hdvd) hdpos
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
  have hΩ := ArithmeticFunction.cardFactors_mul hdpos.ne' hqpos.ne'
  rw [hmul] at hΩ
  omega

/-- Complementation reverses rank. -/
theorem omega_complement {n d : ℕ} (hn : 0 < n)
    (hd : d ∈ n.divisors) :
    ArithmeticFunction.Ω (n / d) =
      ArithmeticFunction.Ω n - ArithmeticFunction.Ω d := by
  have h := omega_add_omega_complement hn hd
  omega

/-- Prime atoms have rank one. -/
theorem omega_leastAtom {n : ℕ} (hn : 1 < n) :
    ArithmeticFunction.Ω n.minFac = 1 := by
  exact ArithmeticFunction.cardFactors_apply_prime
    (Nat.minFac_prime (by omega))

/-- The greatest prime atom also has rank one. -/
theorem omega_greatestAtom {n : ℕ} (hn : 1 < n) :
    ArithmeticFunction.Ω (maxPrimeFactor n) = 1 := by
  exact ArithmeticFunction.cardFactors_apply_prime
    (maxPrimeFactor_prime hn)

/-- The greatest coatom has complementary rank `Ω(n)-1`. -/
theorem omega_maxProperFactor {n : ℕ} (hn : 1 < n) :
    ArithmeticFunction.Ω (maxProperFactor n) =
      ArithmeticFunction.Ω n - 1 := by
  have hm := omega_complement (by omega : 0 < n)
    (minFac_mem_primeFactors hn |> Nat.dvd_of_mem_primeFactors |>
      fun hd => Nat.mem_divisors.mpr ⟨hd, by omega⟩)
  simpa [maxProperFactor, omega_leastAtom hn] using hm

/-- The least prime coatom also has rank `Ω(n)-1`. -/
theorem omega_leastPrimeCoatom {n : ℕ} (hn : 1 < n) :
    ArithmeticFunction.Ω (leastPrimeCoatom n) =
      ArithmeticFunction.Ω n - 1 := by
  have hd : maxPrimeFactor n ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨maxPrimeFactor_dvd hn, by omega⟩
  have hm := omega_complement (by omega : 0 < n) hd
  simpa [leastPrimeCoatom, omega_greatestAtom hn] using hm

/-- Complementation gives a bijection between opposite rank slices. -/
theorem RANK_SLICE_CARD_PALINDROMY {n k : ℕ} (hn : 0 < n)
    (hk : k ≤ ArithmeticFunction.Ω n) :
    (rankSlice n k).card =
      (rankSlice n (ArithmeticFunction.Ω n - k)).card := by
  apply Finset.card_bij (fun d _ => n / d)
  · intro d hd
    rcases mem_rankSlice.mp hd with ⟨hddiv, hdrank⟩
    apply mem_rankSlice.mpr
    refine ⟨Nat.mem_divisors.mpr
      ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hddiv), hn.ne'⟩, ?_⟩
    rw [omega_complement hn hddiv, hdrank]
  · intro a ha b hb hab
    have haDiv := (mem_rankSlice.mp ha).1
    have hbDiv := (mem_rankSlice.mp hb).1
    calc
      a = n / (n / a) :=
        (Nat.div_div_self (Nat.dvd_of_mem_divisors haDiv) hn.ne').symm
      _ = n / (n / b) := by rw [hab]
      _ = b := Nat.div_div_self (Nat.dvd_of_mem_divisors hbDiv) hn.ne'
  · intro e he
    rcases mem_rankSlice.mp he with ⟨heDiv, heRank⟩
    refine ⟨n / e, ?_, ?_⟩
    · apply mem_rankSlice.mpr
      refine ⟨Nat.mem_divisors.mpr
        ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors heDiv), hn.ne'⟩, ?_⟩
      rw [omega_complement hn heDiv, heRank, Nat.sub_sub_cancel hk]
    · exact Nat.div_div_self (Nat.dvd_of_mem_divisors heDiv) hn.ne'

/-- The rank-count sequence is palindromic. -/
def RankPalindromic (n : ℕ) : Prop :=
  ∀ k ≤ ArithmeticFunction.Ω n,
    (rankSlice n k).card =
      (rankSlice n (ArithmeticFunction.Ω n - k)).card

/-- Every positive integer has a palindromic divisor-rank sequence. -/
theorem DIVISOR_RANK_PALINDROMY {n : ℕ} (hn : 0 < n) :
    RankPalindromic n := by
  intro k hk
  exact RANK_SLICE_CARD_PALINDROMY hn hk

end Rank
end FactorExtrema
