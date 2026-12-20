import FRONTIER_PRIME.SplitWeights.Arithmetic

/-! Two split indices use the union of their prime supports. Their common
modulus lies below the square of the sieve level. -/

set_option autoImplicit false

namespace FrontierPrime.SW
open FrontierPrime.TW

theorem good_lcm {X m J d e : ℕ} (hm : 2 ≤ m) (hj : J^20 ≤ X)
    (hd : goodIndex m J d) (he : goodIndex m J e) :
    1 ≤ Nat.lcm d e ∧ (Nat.lcm d e)^10 ≤ X ∧
      Squarefree (Nat.lcm d e) ∧ Nat.Coprime (Nat.lcm d e) m := by
  have hm0 : m ≠ 0 := by omega
  have factors {k : ℕ} (hk : goodIndex m J k) : Good m k.primeFactors := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    refine ⟨hpr, fun hpm => ?_⟩
    exact Finset.disjoint_left.mp hk.2.2.2.disjoint_primeFactors hp
      (Nat.mem_primeFactors.mpr ⟨hpr, hpm, hm0⟩)
  have hd' : num d.primeFactors = d := Nat.prod_primeFactors_of_squarefree hd.2.2.1
  have he' : num e.primeFactors = e := Nat.prod_primeFactors_of_squarefree he.2.2.1
  have hu := num_lcm (factors hd) (factors he)
  rw [hd', he'] at hu
  have hl : Nat.lcm d e ≤ J^2 := by
    have hdvd : Nat.lcm d e ∣ d * e := Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
    rw [pow_two]
    exact (Nat.le_of_dvd (Nat.mul_pos hd.1 he.1) hdvd).trans
      (Nat.mul_le_mul hd.2.1 he.2.1)
  have hgood : goodIndex m (J^2) (Nat.lcm d e) := by
    rw [hu]
    apply num_good
    refine mem_family.mpr ⟨(factors hd).union (factors he), ?_⟩
    rwa [← hu]
  refine ⟨hgood.1, ?_, hgood.2.2⟩
  calc
    _ ≤ (J^2)^10 := pow_le_pow_left₀ (Nat.zero_le _) hl 10
    _ = J^20 := by rw [← pow_mul]
    _ ≤ X := hj

end FrontierPrime.SW
