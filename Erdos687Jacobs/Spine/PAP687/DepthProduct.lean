import Mathlib

/-!
PAP-687 prelean: exact product bound for distinct large prime factors.

The combinatorial estimate is isolated from the prime-number
theorem and from the PAP analytic weights.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- Product of a finite collection of natural-number factors. -/
def factorProduct (s : Finset ℕ) : ℕ :=
  s.prod id

/-- If every factor is at least z, the product is at least z
raised to the number of factors. -/
theorem factorProduct_lower_bound
    (s : Finset ℕ) (z : ℕ)
    (hz : 0 ≤ z)
    (hfactor : ∀ q ∈ s, z ≤ q) :
    z ^ s.card ≤ factorProduct s := by
  classical
  unfold factorProduct
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_not_mem ha,
        pow_succ]
      exact Nat.mul_le_mul (hfactor a (Finset.mem_insert_self _ _))
        (ih (fun q hq => hfactor q (Finset.mem_insert_of_mem hq)))

/-- More than K distinct factors each exceeding z force the
corresponding product to exceed z^(K+1). -/
theorem depth_product_lower_bound
    (s : Finset ℕ) (z K : ℕ)
    (hfactor : ∀ q ∈ s, z < q)
    (hcard : K < s.card) :
    z ^ (K + 1) ≤ factorProduct s := by
  have hbase := factorProduct_lower_bound s z (by omega)
    (fun q hq => (hfactor q hq).le)
  have hexp : K + 1 ≤ s.card := by omega
  exact (Nat.pow_le_pow_right (by omega) hexp).trans hbase

end Erdos687Jacobs.Spine.PAP687
