import OZDI_asym.DensityOne.Rectangular
import OZDI_asym.DensityOne.ShellScale
import OZDI_asym.DensityOne.CramerCost

/-! # Integral offset columns and a uniform bound for their row weights -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

/-- At offset u the common denominator for this whole frequency column
leaves the integral factor (l + 1)^(2(T - u)). -/
theorem integral_offset_entry (l : ℕ) {u T : ℕ} (hu : u ≤ T)
    {a : ℝ} (ha : ∃ z : ℤ, a = (z : ℝ)) :
    ∃ z : ℤ, (((l + 1) ^ (2 * T) : ℕ) : ℝ) * (point l ^ u * a) = (z : ℝ) := by
  obtain ⟨z, rfl⟩ := ha
  refine ⟨(((l + 1) ^ (2 * (T - u)) : ℕ) : ℤ) * z, ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_add, Nat.cast_one, ← mul_assoc]
  have h : 2 * T = 2 * (T - u) + 2 * u := by omega
  rw [h, pow_add, mul_assoc _ _ (point l ^ u)]
  have he : ((l : ℝ) + 1) ^ (2 * u) * point l ^ u = 1 := scale_point u l
  rw [he, mul_one]

/-- Re-express a row already in the span using a pivot minor. Neither the
row count nor the choice of pivot enters the final weight budget. -/
theorem pivot_weights {ι κ : Type*} [Fintype ι] [Fintype κ]
    {s T : ℕ} {U : ℝ} (hs : 8 ≤ s) (hu : 1 ≤ U) (ht : (T : ℝ) ≤ U)
    (hι : Fintype.card ι ≤ s) (u : κ → ℕ) (huT : ∀ i, u i ≤ T)
    (a : κ → ι → ℝ) (ha : ∀ i j, |a i j| ≤ Real.exp U)
    (hint : ∀ i j, ∃ z : ℤ, a i j = (z : ℝ))
    (n : Fin s) (v : Fin (n.val + 1) × ι → ℝ) (hv : ∀ k, |v k| ≤ 1)
    (hspan : ∃ z : κ → ℝ, ∀ k : Fin (n.val + 1) × ι,
      (∑ i, z i * (point k.1.val ^ u i * a i k.2)) = v k) :
    ∃ z : κ → ℝ, (∀ k : Fin (n.val + 1) × ι,
      (∑ i, z i * (point k.1.val ^ u i * a i k.2)) = v k) ∧
      (∑ i, |z i|) ≤ Real.exp (U * (s : ℝ) ^ 4) := by
  let A : Matrix κ (Fin (n.val + 1) × ι) ℝ :=
    Matrix.of fun i k => point k.1.val ^ u i * a i k.2
  let d : Fin (n.val + 1) × ι → ℕ := fun k => (k.1.val + 1) ^ (2 * T)
  have hc : Fintype.card (Fin (n.val + 1) × ι) ≤ s ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
    exact Nat.mul_le_mul n.isLt hι
  have hH : 1 ≤ Real.exp U := Real.one_le_exp_iff.mpr (zero_le_one.trans hu)
  have hA (i : κ) (k : Fin (n.val + 1) × ι) : |A i k| ≤ Real.exp U := by
    change |point k.1.val ^ u i * a i k.2| ≤ _
    rw [abs_mul, abs_of_nonneg (pow_nonneg (point_mem _).1 _)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (pow_le_one₀ (point_mem _).1 (point_mem _).2)).trans (ha i k.2)
  have hd (k) : 0 < d k := pow_pos (Nat.succ_pos _) _
  have hD (k) : d k ≤ s ^ (2 * T) :=
    Nat.pow_le_pow_left (Nat.le_trans k.1.isLt n.isLt) _
  have hD0 : 0 < s ^ (2 * T) := pow_pos (by omega) _
  have hZ (i : κ) (k : Fin (n.val + 1) × ι) :
      ∃ z : ℤ, (d k : ℝ) * A i k = (z : ℝ) :=
    integral_offset_entry k.1.val (huT i) (hint i k.2)
  obtain ⟨z, hz, hbound⟩ := exists_rectangular_weights_of_sum
    A v d hspan hH hA hv hd hD hD0 hZ
  refine ⟨z, hz, hbound.trans ?_⟩
  exact cramer_cost hs hu ht hc le_rfl (Real.exp_pos U).le le_rfl

end Secondgen.Admission.OZDIAsym.DensityOne

end
