import Mathlib

/-! Reduction of a high exponent in a generalized Vandermonde determinant.
The characteristic product vanishes at each node, including repeated or zero
nodes. The argument does not divide by a coordinate or a difference. -/

noncomputable section
namespace UniformOddZeta.Alternant

def powers {k : ℕ} (e : Fin k → ℕ) (z : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => z j ^ e i

theorem node_recurrence {k : ℕ} (z : Fin k → ℂ) (j : Fin k) (n : ℕ) (hn : k ≤ n) :
    (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
      (∏ l ∈ S, -z l) * z j ^ (n - S.card)) = 0 := by
  have hz : (∏ l : Fin k, (-z l + z j)) = 0 := by
    exact Finset.prod_eq_zero (Finset.mem_univ j) (neg_add_cancel (z j))
  calc
    _ = (∏ l : Fin k, (-z l + z j)) * z j ^ (n - k) := by
      rw [Finset.prod_add (fun l => -z l) (fun _ => z j), Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro S hS
      have hsub := Finset.mem_powerset.mp hS
      have hcard : S.card ≤ k := by
        simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card hsub
      rw [Finset.prod_const, Finset.card_sdiff_of_subset hsub, Finset.card_univ,
        Fintype.card_fin, mul_assoc, ← pow_add,
        show k - S.card + (n - k) = n - S.card by omega]
    _ = 0 := by rw [hz, zero_mul]

private def detAtRow {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (i : Fin k) :
    (Fin k → ℂ) →ₗ[ℂ] ℂ where
  toFun x := (A.updateRow i x).det
  map_add' x y := Matrix.det_updateRow_add A i x y
  map_smul' c x := Matrix.det_updateRow_smul A i c x

theorem powers_update {k : ℕ} (e : Fin k → ℕ) (z : Fin k → ℂ) (i : Fin k) (n : ℕ) :
    (powers e z).updateRow i (fun j => z j ^ n) = powers (Function.update e i n) z := by
  apply Matrix.ext
  intro l j
  by_cases hl : l = i
  · subst l
    rw [Matrix.updateRow_self]
    simp [powers]
  · rw [Matrix.updateRow_ne hl]
    simp [powers, Function.update_of_ne hl]

theorem monomial_step {k : ℕ} (e : Fin k → ℕ) (z : Fin k → ℂ)
    (i : Fin k) (hi : k ≤ e i) :
    (powers e z).det =
      -(∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅,
        (∏ j ∈ S, -z j) * (powers (Function.update e i (e i - S.card)) z).det) := by
  let U := (Finset.univ : Finset (Fin k)).powerset
  let f (S : Finset (Fin k)) := (∏ j ∈ S, -z j) *
    (powers (Function.update e i (e i - S.card)) z).det
  have hrow :
      (∑ S ∈ U, (∏ j ∈ S, -z j) • (fun j : Fin k => z j ^ (e i - S.card))) = 0 := by
    funext j
    rw [Finset.sum_apply]
    exact node_recurrence z j (e i) hi
  have hdet := congrArg (detAtRow (powers e z) i) hrow
  rw [map_sum, map_zero] at hdet
  have hsum : (∑ S ∈ U, f S) = 0 := by
    refine Eq.trans ?_ hdet
    refine Finset.sum_congr rfl ?_
    intro S _
    rw [map_smul, smul_eq_mul]
    change f S = (∏ j ∈ S, -z j) *
      ((powers e z).updateRow i (fun j => z j ^ (e i - S.card))).det
    rw [powers_update] <;> rfl
  have he : Function.update e i (e i) = e := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · rw [Function.update_of_ne hj]
  have hzero : f ∅ = (powers e z).det := by
    simp only [f, Finset.card_empty, Nat.sub_zero, he, Finset.prod_empty, one_mul]
  have hmem : (∅ : Finset (Fin k)) ∈ U := Finset.mem_powerset.mpr (Finset.empty_subset _)
  have heq : f ∅ + (∑ S ∈ U.erase ∅, f S) = 0 :=
    (Finset.add_sum_erase U f hmem).trans hsum
  rw [hzero] at heq
  change (powers e z).det = -(∑ S ∈ U.erase ∅, f S)
  calc
    _ = ((powers e z).det + ∑ S ∈ U.erase ∅, f S) - (∑ S ∈ U.erase ∅, f S) := by abel
    _ = _ := by rw [heq, zero_sub]

end UniformOddZeta.Alternant
