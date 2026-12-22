import CubicPrimeWitnesses.Spine.Bounds
import CubicPrimeWitnesses.Spine.Factorial

/-! Transfer from the actual polynomial LCM to the product over distinct large primes. -/

set_option autoImplicit false
namespace CubicPrimeWitnesses
open Finset

namespace Block

private theorem f_pos (n : ℕ) : 0 < F n := by unfold F; omega

private theorem f_le {n N : ℕ} (h : n ≤ N) : F n ≤ F N :=
  Nat.add_le_add_left (Nat.mul_le_mul_left 108 (Nat.pow_le_pow_left h 6)) 1

theorem member {p N : ℕ} (hp : p ∈ (blockProduct N).primeFactors) :
    ∃ n ∈ Icc 1 N, p ∣ F n := by
  have h : Prime p := (Nat.prime_of_mem_primeFactors hp).prime
  exact h.exists_mem_finset_dvd (s := Icc 1 N) (f := F)
    (Nat.dvd_of_mem_primeFactors hp)

theorem properties {p N : ℕ} (hp : p ∈ (blockProduct N).primeFactors) :
    p % 6 = 1 ∧ split p ∧ p ≤ F N := by
  obtain ⟨n, hn, hd⟩ := member hp
  obtain ⟨h6, hs⟩ := e01 n p (Nat.prime_of_mem_primeFactors hp) hd
  exact ⟨h6, hs, (Nat.le_of_dvd (f_pos n) hd).trans (f_le (mem_Icc.mp hn).2)⟩

theorem support (N : ℕ) :
    (blockLcm N).primeFactors = (blockProduct N).primeFactors := by
  apply Finset.Subset.antisymm
  · have h : blockLcm N ∣ blockProduct N := by
      unfold blockLcm blockProduct
      exact Finset.lcm_dvd fun _ hn => Finset.dvd_prod_of_mem F hn
    exact Nat.primeFactors_mono h (blockProduct_ne_zero N)
  · intro p hp
    obtain ⟨n, hn, hd⟩ := member hp
    exact (Nat.prime_of_mem_primeFactors hp).mem_primeFactors
      (hd.trans (block_dvd_lcm hn)) (blockLcm_ne_zero N)

/-- The p-part of an LCM never exceeds the largest entry of a nonempty
block. The empty subset in the induction has LCM equal to one. -/
theorem primePart_le {p N : ℕ} (hp : p.Prime)
    (s : Finset ℕ) (hs : ∀ n ∈ s, n ≤ N) :
    p ^ ((s.lcm F).factorization p) ≤ F N := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.lcm_empty, Nat.factorization_one, Finsupp.zero_apply, pow_zero]
    exact f_pos N
  | @insert n s hn ih =>
    have hne : s.lcm F ≠ 0 :=
      Finset.lcm_ne_zero_iff.mpr fun i _ => (f_pos i).ne'
    have h₁ : p ^ ((F n).factorization p) ≤ F N := by
      have hd : p ^ ((F n).factorization p) ∣ F n :=
        (hp.pow_dvd_iff_le_factorization (f_pos n).ne').mpr le_rfl
      exact (Nat.le_of_dvd (f_pos n) hd).trans (f_le (hs n (mem_insert_self n s)))
    have h₂ := ih (fun i hi => hs i (mem_insert_of_mem hi))
    rw [Finset.lcm_insert hn, lcm_eq_nat_lcm, Nat.factorization_lcm (f_pos n).ne' hne,
      Finsupp.sup_apply]
    rcases le_total ((F n).factorization p) ((s.lcm F).factorization p) with h | h
    · rw [sup_eq_right.mpr h]
      exact h₂
    · rw [sup_eq_left.mpr h]
      exact h₁

theorem recover (N : ℕ) :
    blockLcm N = ∏ p ∈ (blockProduct N).primeFactors, p ^ ((blockLcm N).factorization p) := by
  rw [← support N]
  exact Nat.prod_primeFactors_pow_factorization (blockLcm_ne_zero N)

end Block

theorem e03 : E03 := by
  intro B hB
  have hN : 1 ≤ 64*B := by omega
  have hl : 108^(64*B) ≤ (blockLcm (64*B))^6 := by
    have hpow : 1 ≤ (64*B)^6 := Nat.one_le_pow 6 (64*B) hN
    calc
      108^(64*B) ≤ 108^(64*B) * (64*B)^6 := by
        simpa only [mul_one] using Nat.mul_le_mul_left (108^(64*B)) hpow
      _ ≤ _ := (e02 (64*B) hN).2
  constructor
  · refine product_bound B hB (blockProduct (64*B)).primeFactors
      (fun p => p ^ ((blockLcm (64*B)).factorization p)) ?_ ?_ ?_
    · intro p hp
      exact ⟨Nat.prime_of_mem_primeFactors hp, (Block.properties hp).1⟩
    · intro p hp
      exact Block.primePart_le (N := 64*B) (Nat.prime_of_mem_primeFactors hp)
        (Icc 1 (64*B)) (fun _ hn => (mem_Icc.mp hn).2)
    · rw [← Block.recover (64*B)]
      exact hl
  · intro p hp
    exact (Block.properties (N := 64*B) (p := p) (Finset.mem_filter.mp hp).1).2

end CubicPrimeWitnesses
