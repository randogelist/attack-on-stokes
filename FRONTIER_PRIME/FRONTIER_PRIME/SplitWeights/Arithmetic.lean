import FRONTIER_PRIME.TripleWeights.Support
import FRONTIER_PRIME.Spine.Kummer

/-! Products of distinct primes avoiding m give admissible split indices.
Their least common multiple contributes one inverse totient factor per prime. -/

set_option autoImplicit false

namespace FrontierPrime.SW
open FrontierPrime.TW

private theorem num_squarefree {m : ℕ} {s : Finset ℕ} (hs : Good m s) :
    Squarefree (num s) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [num, Finset.prod_empty]
    exact squarefree_one
  | @insert p s hps ih =>
    have hp := (hs p (Finset.mem_insert_self _ _)).1
    have ht : Good m s := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hc : Nat.Coprime p (num s) := by
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      have hmem : p ∈ (num s).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hd, ht.num_pos.ne'⟩
      rw [ht.back] at hmem
      exact hps hmem
    have he : num (insert p s) = p * num s := by
      unfold num
      rw [Finset.prod_insert hps]
    rw [he]
    exact Nat.squarefree_mul_iff.mpr ⟨hc, hp.squarefree, ih ht⟩

theorem num_good {m J : ℕ} {s : Finset ℕ} (hs : s ∈ family m J) :
    goodIndex m J (num s) := by
  obtain ⟨hg, hJ⟩ := mem_family.mp hs
  refine ⟨hg.num_pos, hJ, num_squarefree hg, ?_⟩
  unfold num
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  exact (hg p hp).1.coprime_iff_not_dvd.mpr (hg p hp).2

theorem density_union {m : ℕ} {s t : Finset ℕ} (hs : Good m s) (ht : Good m t) :
    splitDensity (num s) (num t) = ∏ p ∈ s ∪ t, ((p : ℝ) - 1)⁻¹ := by
  have hu := hs.union ht
  have hφ : (num (s ∪ t)).totient = ∏ p ∈ s ∪ t, (p - 1 : ℕ) := by
    rw [Nat.totient_eq_div_primeFactors_mul, hu.back]
    change num (s ∪ t) / num (s ∪ t) * (∏ p ∈ s ∪ t, (p - 1 : ℕ)) = _
    rw [Nat.div_self hu.num_pos, one_mul]
  unfold splitDensity
  rw [num_lcm hs ht, hφ, Nat.cast_prod, Finset.prod_inv_distrib]
  apply congrArg (fun x : ℝ => x⁻¹)
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Nat.cast_sub (show 1 ≤ p from (hu p hp).1.pos), Nat.cast_one]

end FrontierPrime.SW
