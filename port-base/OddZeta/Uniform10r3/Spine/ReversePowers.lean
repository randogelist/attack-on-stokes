import OddZeta.Uniform10r3.Spine.CircleDet
import OddZeta.Uniform10r3.Spine.Hankel
import OddZeta.Uniform10r3.Spine.ClassMinor

/-! The two alternants occur with the actual row and column embeddings.
Reversing the exponents extracts a common power of the scale. -/
noncomputable section
namespace UniformOddZeta
open Alternant Fourier

def reversed {r t : ℕ} (I : Pick r t) (i : Fin (size r t)) : ℕ :=
  halfDegree r t - (I i).val

theorem reversed_injective {r t : ℕ} (I : Pick r t) : Function.Injective (reversed I) := by
  intro i j h
  apply I.injective
  apply Fin.ext
  have hi := (I i).isLt
  have hj := (I j).isLt
  unfold reversed at h
  omega

theorem reversed_sum {r t : ℕ} (I : Pick r t) :
    size r t * (size r t - 1) ≤ 2 * ∑ i, reversed I i := by
  have h := distinct_index_sum (k := size r t) ⟨reversed I, reversed_injective I⟩
  by_cases hn : 1 ≤ size r t
  · have hc : ((size r t * (size r t - 1) : ℕ) : ℤ) ≤
        ((2 * ∑ i, reversed I i : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
      exact h
    exact_mod_cast hc
  · rw [show size r t - 1 = 0 by omega, mul_zero]
    exact Nat.zero_le _

theorem reversed_det {r t : ℕ} (I : Pick r t) (R : ℂ) (z : Fin (size r t) → ℂ)
    (hz : ∀ i, z i ≠ 0) :
    R ^ (2 * ∑ i, reversed I i) * (powers (fun i => 2 * (I i).val) z).det =
      (∏ j, z j ^ (2 * halfDegree r t)) *
        (powers (reversed I) (fun j => (R / z j)^2)).det := by
  have he (i j : Fin (size r t)) :
      R ^ (2 * reversed I i) * z j ^ (2 * (I i).val) =
        z j ^ (2 * halfDegree r t) * ((R / z j)^2)^(reversed I i) := by
    have hi := (I i).isLt
    have hn : 2 * halfDegree r t = 2 * (I i).val + 2 * reversed I i := by
      unfold reversed
      omega
    rw [← pow_mul, div_pow, hn, pow_add, ← mul_div_assoc,
      eq_div_iff (pow_ne_zero _ (hz j))]
    ring
  have hf : R ^ (2 * ∑ i, reversed I i) = ∏ i, R ^ (2 * reversed I i) := by
    rw [Finset.mul_sum, Finset.prod_pow_eq_pow_sum]
  rw [hf, ← Matrix.det_mul_column, ← Matrix.det_mul_row]
  apply congrArg Matrix.det
  exact Matrix.ext he

theorem picked_alternants (r t : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (ht : 1 ≤ t)
    (I J : Pick r t) (m : Fin (size r t) → ℝ) (u : Fin (size r t) → ℂ)
    (hm : ∀ i, (M t:ℝ) + 1 ≤ m i) (hu : ∀ i, ‖u i‖ ≤ ((M t:ℝ)⁻¹)^3) :
    ‖(powers (reversed I) (fun i => reciprocal (M t) (m i) (u i))).det‖ *
      ‖(powers (reversed J) (fun i => reciprocal (M t) (m i) (u i))).det‖ *
        Real.exp (((r:ℝ) * M t) * (∑ i, quartic (ratio r) (((M t:ℝ) / m i)^2))) ≤
      (((2:ℝ)^(size r t))^((defect r)^2))^2 *
        Real.exp (circleCost (size r t) (M t) ((r:ℝ) * M t) (ratio r)) := by
  obtain ⟨hh,hk⟩ := size_exact r t hr h3 ht
  have hR : (4 : ℝ) ≤ M t := by exact_mod_cast (show 4 ≤ M t by unfold M; omega)
  exact circle_alternants m u _ _ _ hk hR hm hu (defect r) (reversed I) (reversed J)
    (by intro i; unfold reversed; omega) (by intro i; unfold reversed; omega)

#print axioms UniformOddZeta.Fourier.circle_bound
#print axioms UniformOddZeta.Alternant.alternant_bound
#print axioms UniformOddZeta.picked_alternants
#print axioms UniformOddZeta.reversed_sum
#print axioms UniformOddZeta.reversed_det

end UniformOddZeta
