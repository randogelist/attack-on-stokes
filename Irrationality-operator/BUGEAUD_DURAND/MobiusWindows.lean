import BUGEAUD_DURAND.ResidueCount

/-! Exact fixed-denominator Möbius inversion on the native hit alphabet.
The inversion eliminates the coprimality test without claiming any
estimate for the remaining modular residue windows. -/
namespace BugeaudDurand.MobiusWindows

open scoped BigOperators ArithmeticFunction.Moebius
open BugeaudDurand.ResidueCount BugeaudDurand.ArithmeticReduction
open BugeaudDurand.Native

noncomputable section

def reducedNumerators (M a q c : ℕ) : Finset ℕ := by
  classical
  exact (rawNumerators M a q c).filter (fun p => Nat.Coprime p q)

/-- Reindex the gcd divisors on the fixed denominator. -/
theorem BD_gcd_divisor_filter (p q : ℕ) (hq : 0 < q) :
    (Nat.gcd p q).divisors =
      q.divisors.filter (fun d => d ∣ p) := by
  classical
  have hg : Nat.gcd p q ≠ 0 := by
    intro hz
    have hd := Nat.gcd_dvd_right p q
    rw [hz] at hd
    exact hq.ne' (Nat.zero_dvd.mp hd)
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨⟨hp,hqd⟩,_⟩
    exact ⟨⟨hqd,hq.ne'⟩,hp⟩
  · rintro ⟨⟨hqd,_⟩,hp⟩
    exact ⟨⟨hp,hqd⟩,hg⟩

/-- At every positive denominator, reduced hits are exactly the
Möbius-weighted count of raw hits at its divisor denominators. -/
theorem BD_reducedNumerator_mobius (M a q c : ℕ) (hq : 0 < q) :
    ((reducedNumerators M a q c).card : ℤ) =
      ∑ d ∈ q.divisors,
        ArithmeticFunction.moebius d *
          ((rawNumerators M a (q/d) c).card : ℤ) := by
  classical
  have hsel (p : ℕ) :
      (∑ d ∈ (Nat.gcd p q).divisors, ArithmeticFunction.moebius d) =
        if Nat.Coprime p q then (1:ℤ) else 0 := by
    rw [BD_mobius_divisor_sum]
    by_cases h : Nat.Coprime p q
    · have h' : Nat.gcd p q = 1 := h
      rw [h',if_pos h]
      simp
    · have h' : Nat.gcd p q ≠ 1 := h
      rw [if_neg h,ArithmeticFunction.one_apply_ne h']
  have hcard (d : ℕ) (hd : d ∈ q.divisors) :
      ((rawNumerators M a q c).filter (fun p => d ∣ p)).card =
        (rawNumerators M a (q/d) c).card := by
    have hdq := (Nat.mem_divisors.mp hd).1
    have hdp : 0 < d := by
      by_contra hn
      have hz : d = 0 := by omega
      subst d
      exact hq.ne' (Nat.zero_dvd.mp hdq)
    have he : d*(q/d) = q := by
      rw [mul_comm]
      exact Nat.div_mul_cancel hdq
    have hh := BD_divisible_raw_count M a (q/d) c d hdp
    rwa [he] at hh
  calc
    _ = ∑ p ∈ rawNumerators M a q c,
        if Nat.Coprime p q then (1:ℤ) else 0 := by
      rw [← Finset.sum_filter]
      simp [reducedNumerators]
    _ = ∑ p ∈ rawNumerators M a q c,
        ∑ d ∈ (Nat.gcd p q).divisors, ArithmeticFunction.moebius d := by
      apply Finset.sum_congr rfl
      intro p hp
      exact (hsel p).symm
    _ = ∑ p ∈ rawNumerators M a q c,
        ∑ d ∈ q.divisors,
          if d ∣ p then ArithmeticFunction.moebius d else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [BD_gcd_divisor_filter p q hq, Finset.sum_filter]
    _ = ∑ d ∈ q.divisors,
        ∑ p ∈ rawNumerators M a q c,
          if d ∣ p then ArithmeticFunction.moebius d else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard d hd]
      push_cast <;> ring

/-- Exact unsmoothed Möbius formula in terms of two modular windows.
This is the input for a subsequent finite Fourier decomposition. -/
theorem BD_reducedNumerator_modular (M a q c : ℕ)
    (hq : 0 < q) (hM : 0 < M) (ha : a ≤ M)
    (hs : 2*c*q < M) :
    ((reducedNumerators M a q c).card : ℤ) =
      ∑ d ∈ q.divisors, ArithmeticFunction.moebius d *
        ((if (q/d)*a%M ≤ c*(q/d) then (1:ℤ) else 0) +
         (if M-(q/d)*a%M ≤ c*(q/d) then (1:ℤ) else 0)) := by
  classical
  rw [BD_reducedNumerator_mobius M a q c hq]
  apply Finset.sum_congr rfl
  intro d hd
  have hs' : 2*c*(q/d) < M :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.div_le_self q d)) hs
  rw [BD_rawNumerator_residue_count M a (q/d) c hM ha hs']
  push_cast <;> split_ifs <;> rfl

#print axioms BD_gcd_divisor_filter
#print axioms BD_reducedNumerator_mobius
#print axioms BD_reducedNumerator_modular

end
end BugeaudDurand.MobiusWindows
