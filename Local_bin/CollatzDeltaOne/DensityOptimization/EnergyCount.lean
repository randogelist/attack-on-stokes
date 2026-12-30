import Mathlib

/-!
A finite family of signed entries with bounded total absolute value.
The product allows all subsets of the ambient rectangle, including ones
that use several different nonzero entries in the same row.
-/

namespace CollatzDeltaOne.Positive.Sharp.Energy
open Finset
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private noncomputable def entry (m : ℤ) : ℝ :=
  if m = 0 then 0 else (1/16:ℝ)^m.natAbs

private theorem entry_nonneg (m : ℤ) : 0 ≤ entry m := by
  unfold entry
  split <;> positivity

private theorem row_bound :
    (∏ m ∈ Icc (-6:ℤ) 6, (1 + entry m)) ≤ (8/7:ℝ) := by
  have h : Icc (-6:ℤ) 6 = {-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6} := by decide
  rw [h]
  iterate 12 rw [prod_insert (by decide)]
  rw [prod_singleton]
  norm_num [entry, Int.natAbs]

private theorem row_nonneg : 0 ≤ ∏ m ∈ Icc (-6:ℤ) 6, (1 + entry m) :=
  prod_nonneg fun m _ => add_nonneg zero_le_one (entry_nonneg m)

private theorem subset_bound (K : ℕ) (s : Finset (ℕ × ℤ))
    (hz : ∀ p ∈ s, p.2 ≠ 0) (hk : (∑ p ∈ s, p.2.natAbs) ≤ K) :
    (1/16:ℝ)^K ≤ ∏ p ∈ s, entry p.2 := by
  calc
    _ ≤ (1/16:ℝ)^(∑ p ∈ s, p.2.natAbs) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    _ = ∏ p ∈ s, (1/16:ℝ)^p.2.natAbs :=
      (prod_pow_eq_pow_sum s (fun p => p.2.natAbs) (1/16:ℝ)).symm
    _ = _ := by
      refine prod_congr rfl ?_
      intro p hp
      rw [entry, if_neg (hz p hp)]

theorem graph_count (g K : ℕ) (S : Finset (Finset (ℕ × ℤ)))
    (h : ∀ s ∈ S, s ⊆ (Finset.range g ×ˢ Finset.Icc (-6 : ℤ) 6) ∧
      (∀ p ∈ s, p.2 ≠ 0) ∧ (∑ p ∈ s, p.2.natAbs) ≤ K) :
    (S.card:ℝ) ≤ (16:ℝ)^K * (8/7:ℝ)^g := by
  let U := range g ×ˢ Icc (-6:ℤ) 6
  have hs : S ⊆ U.powerset := fun s hmem => mem_powerset.mpr (h s hmem).1
  rw [mul_comm ((16:ℝ)^K)]
  apply (div_le_iff₀ (by positivity : 0 < (16:ℝ)^K)).mp
  calc
    _ = ∑ _s ∈ S, (1/16:ℝ)^K := by
      rw [sum_const, nsmul_eq_mul, div_pow, one_pow, mul_one_div]
    _ ≤ ∑ s ∈ S, ∏ p ∈ s, entry p.2 :=
      sum_le_sum fun s hmem => subset_bound K s (h s hmem).2.1 (h s hmem).2.2
    _ ≤ ∑ s ∈ U.powerset, ∏ p ∈ s, entry p.2 :=
      sum_le_sum_of_subset_of_nonneg hs
        (fun _ _ _ => prod_nonneg fun p _ => entry_nonneg p.2)
    _ = ∏ p ∈ U, (1 + entry p.2) :=
      (prod_one_add (f := fun p : ℕ × ℤ => entry p.2) U).symm
    _ = (∏ m ∈ Icc (-6:ℤ) 6, (1 + entry m))^g := by
      unfold U
      rw [prod_product]
      change (∏ _i ∈ range g, ∏ m ∈ Icc (-6:ℤ) 6, (1 + entry m)) = _
      rw [prod_const, card_range]
    _ ≤ _ := pow_le_pow_left₀ row_nonneg row_bound g

#print axioms graph_count

end CollatzDeltaOne.Positive.Sharp.Energy
