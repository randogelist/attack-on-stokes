import KTheta6N.Spine.ThirdDetCollision

/-!
# Multirow collision gain for generalized alternants

This candidate uses explicit determinant-preserving row subtraction and
rowwise factor extraction. A single class of m congruent integer nodes
gives p^(m-1), not the full Vandermonde p^(m*(m-1)/2) gain. Two such
alternants give the sum of the exponents. The actual high-prime determinant
expansion and the aggregate budget remain separate tasks.

The candidate has not been compiled or audited locally.
-/

open Polynomial Finset
open scoped BigOperators

namespace KTheta.FourthHighCluster
noncomputable section

/-- Subtract the distinguished row from every other row. -/
def anchoredDifference (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ)
    (k : Fin m) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => if i = k then A i j else A i j - A k j

/-- Simultaneous subtraction of a fixed row preserves the determinant. -/
theorem anchoredDifference_det (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ)
    (k : Fin m) : (anchoredDifference m A k).det = A.det := by
  apply Matrix.det_eq_of_forall_row_eq_smul_add_const
    (fun i : Fin m => if i = k then (0 : ℤ) else -1) k
  · simp
  · intro i j
    by_cases h : i = k
    · simp [anchoredDifference, h]
    · simp [anchoredDifference, h, sub_eq_add_neg]

/-- The product of the row divisors: the anchor contributes one and the
other m-1 rows each contribute p. -/
theorem anchor_factor_product (m : ℕ) (p : ℤ) (k : Fin m) :
    (∏ i : Fin m, if i = k then (1 : ℤ) else p) = p ^ (m - 1) := by
  rw [← Finset.prod_erase_mul Finset.univ
    (fun i : Fin m => if i = k then (1 : ℤ) else p) (Finset.mem_univ k)]
  simp only [if_true, mul_one]
  calc
    (∏ i ∈ (Finset.univ : Finset (Fin m)).erase k,
        if i = k then (1 : ℤ) else p) =
      ∏ _i ∈ (Finset.univ : Finset (Fin m)).erase k, p := by
        apply Finset.prod_congr rfl
        intro i hi
        simp [(Finset.mem_erase.mp hi).1]
    _ = p ^ (m - 1) := by simp

/-- If all rows are congruent to the anchor modulo p, the determinant has
at least m-1 factors of p. This holds for an arbitrary integer modulus and
does not assume the determinant or modulus is nonzero. -/
theorem pow_dvd_det_of_rows_congruent (m : ℕ) (p : ℤ)
    (A : Matrix (Fin m) (Fin m) ℤ) (k : Fin m)
    (hrows : ∀ i j, p ∣ A i j - A k j) :
    p ^ (m - 1) ∣ A.det := by
  classical
  let d : Fin m → ℤ := fun i => if i = k then 1 else p
  let T := anchoredDifference m A k
  have hdiv : ∀ i j, d i ∣ T i j := by
    intro i j
    by_cases hik : i = k
    · simp [d, T, anchoredDifference, hik]
    · simpa [d, T, anchoredDifference, hik] using hrows i j
  choose Q hQ using hdiv
  have heq : T = Matrix.of (fun i j => d i * (Matrix.of Q) i j) := by
    ext i j
    exact hQ i j
  refine ⟨(Matrix.of Q).det, ?_⟩
  calc
    A.det = T.det := (anchoredDifference_det m A k).symm
    _ = (∏ i, d i) * (Matrix.of Q).det := by rw [heq, Matrix.det_mul_column]
    _ = p ^ (m - 1) * (Matrix.of Q).det := by rw [show (∏ i, d i) = p ^ (m - 1) from
      anchor_factor_product m p k]

/-- Any generalized power alternant gains m-1 factors when all its nodes
are congruent to the distinguished node. Exponents need not be consecutive. -/
theorem pow_dvd_alternant_cluster (m : ℕ) (p : ℤ)
    (x : Fin m → ℤ) (e : Fin m → ℕ) (k : Fin m)
    (hcollision : ∀ i, p ∣ x i - x k) :
    p ^ (m - 1) ∣ ThirdDetCollision.alternant m x e := by
  apply pow_dvd_det_of_rows_congruent m p
    (Matrix.of fun i j => x i ^ e j) k
  intro i j
  change p ∣ x i ^ e j - x k ^ e j
  exact NextStage.High.dvd_pow_sub_pow_of_dvd_sub p (x i) (x k)
    (hcollision i) (e j)

/-- Both generalized alternants carry their separate cluster factors. -/
theorem pow_dvd_alternant_product_cluster (m r : ℕ) (p : ℤ)
    (x : Fin m → ℤ) (e : Fin m → ℕ) (i : Fin m)
    (y : Fin r → ℤ) (f : Fin r → ℕ) (j : Fin r)
    (hx : ∀ t, p ∣ x t - x i) (hy : ∀ t, p ∣ y t - y j) :
    p ^ ((m - 1) + (r - 1)) ∣
      ThirdDetCollision.alternant m x e * ThirdDetCollision.alternant r y f := by
  rcases pow_dvd_alternant_cluster m p x e i hx with ⟨a, ha⟩
  rcases pow_dvd_alternant_cluster r p y f j hy with ⟨b, hb⟩
  refine ⟨a*b, ?_⟩
  rw [ha, hb, pow_add]
  ring

/-- Instantiation to the exact integer lifts of the actual KTheta nodes. -/
theorem actual_node_cluster_dvd (p m : ℕ) (a : Fin m → ℕ)
    (e : Fin m → ℕ) (k : Fin m)
    (hcollision : ∀ i, (p : ℤ) ∣
      ThirdDetCollision.nodeInt (a i) - ThirdDetCollision.nodeInt (a k)) :
    (p : ℤ) ^ (m - 1) ∣
      ThirdDetCollision.alternant m (fun i => ThirdDetCollision.nodeInt (a i)) e := by
  exact pow_dvd_alternant_cluster m (p : ℤ) _ e k hcollision

/-- An integer divisibility by p^t gives the corresponding zero-safe
p-adic lower bound after casting to the rational coefficient field. -/
theorem VG_int_of_pow_dvd (p t : ℕ) [Fact p.Prime] (z : ℤ)
    (h : (p : ℤ)^t ∣ z) : Apery.VG p (z : ℚ) (t : ℚ) := by
  by_cases hz : z = 0
  · left; simp [hz]
  right
  rw [padicValRat.of_int]
  have hval := (padicValInt_dvd_iff (p := p) t z).mp (by simpa using h)
  rcases hval with hzero | hbound
  · exact absurd hzero hz
  · exact_mod_cast hbound

/-- The one-anchor cluster bound transferred to the actual rational
generalized alternant as a constant polynomial. -/
theorem actual_node_cluster_depth (p m : ℕ) [Fact p.Prime]
    (a : Fin m → ℕ) (e : Fin m → ℕ) (k : Fin m)
    (hcollision : ∀ i, (p : ℤ) ∣
      ThirdDetCollision.nodeInt (a i) - ThirdDetCollision.nodeInt (a k)) :
    Apery.GV p (C ((Matrix.of fun i j => Family.node (a i) ^ e j).det))
      ((m - 1 : ℕ) : ℚ) := by
  rw [← ThirdDetCollision.actual_node_alternant_cast]
  exact Apery.GV.C (VG_int_of_pow_dvd p (m - 1)
    (ThirdDetCollision.alternant m (fun i => ThirdDetCollision.nodeInt (a i)) e)
    (actual_node_cluster_dvd p m a e k hcollision))

end
end KTheta.FourthHighCluster
