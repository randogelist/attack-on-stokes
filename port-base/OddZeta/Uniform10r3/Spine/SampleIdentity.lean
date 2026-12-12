import OddZeta.Uniform10r3.Spine.Bilinear
import OddZeta.Uniform10r3.Spine.Hankel

/-! Split the exponential weight equally between the two sample vectors. -/
noncomputable section
namespace UniformOddZeta.Sampling
open Matrix

def rowAt {r t : ℕ} (I : Pick r t) (z : ℂ) (E : ℝ) (i : Fin (size r t)) : ℂ :=
  (↑(Real.exp (E/2)) : ℂ) / z ^ (2 * halfDegree r t) * (z^2)^(I i).val

theorem sample_identity {r t : ℕ} (I J : Pick r t) (z w : ℂ) (E B : ℝ)
    (hz : z ≠ 0) (hw : ‖w‖ * ‖z‖^(4 * halfDegree r t) ≤ B * Real.exp E)
    (c d : Fin (size r t) → ℂ) :
    ‖∑ i, ∑ j, (c i * d j) * (w * (z^2)^((I i).val + (J j).val))‖ ≤
      B * ‖c ⬝ᵥ rowAt I z E‖ * ‖d ⬝ᵥ rowAt J z E‖ := by
  let a : ℂ := (↑(Real.exp (E/2)) : ℂ) / z ^ (2 * halfDegree r t)
  let S := fun (K : Pick r t) (v : Fin (size r t) → ℂ) =>
    ∑ i, v i * (z^2)^(K i).val
  have ha : ‖a‖ * ‖a‖ = Real.exp E / ‖z‖^(4 * halfDegree r t) := by
    unfold a
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      norm_pow, div_mul_div_comm, ← Real.exp_add, ← pow_add,
      show E/2 + E/2 = E by ring,
      show 2 * halfDegree r t + 2 * halfDegree r t = 4 * halfDegree r t by omega]
  have hw' : ‖w‖ ≤ B * (‖a‖ * ‖a‖) := by
    rw [ha, ← mul_div_assoc]
    exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hz) _)).mpr hw
  have hd (K : Pick r t) (v : Fin (size r t) → ℂ) :
      v ⬝ᵥ rowAt K z E = a * S K v := by
    unfold dotProduct rowAt S a
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hs : (∑ i, ∑ j, (c i * d j) * (w * (z^2)^((I i).val + (J j).val))) =
      w * (S I c * S J d) := by
    unfold S
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  rw [hs, hd, hd, norm_mul, norm_mul, norm_mul, norm_mul]
  calc
    _ ≤ B * (‖a‖ * ‖a‖) * (‖S I c‖ * ‖S J d‖) :=
      mul_le_mul_of_nonneg_right hw' (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

end UniformOddZeta.Sampling
