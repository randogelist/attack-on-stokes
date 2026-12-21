import FRONTIER_PRIME.Euler.MixedFrame
import FRONTIER_PRIME.Euler.PlaceTrace

/-! Complex conjugation turns the Euclidean scalar product of the
reciprocally scaled mixed embeddings into the rational trace. -/
namespace FrontierPrime.Expanded.IdealOrbit
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical ComplexConjugate RealInnerProductSpace
set_option autoImplicit false
noncomputable section

variable (K : Type) [Field K] [NumberField K]

def conjugateMixed (x : mixedSpace K) : mixedSpace K := (x.1, fun w => conj (x.2 w))

theorem conjugateMixed_injective : Function.Injective (conjugateMixed K) := by
  have he (x : mixedSpace K) : conjugateMixed K (conjugateMixed K x) = x := by
    simp [conjugateMixed]
  exact Function.LeftInverse.injective he

theorem conjugateMixed_norm (x : mixedSpace K) :
    ‖flatten K (conjugateMixed K x)‖ = ‖flatten K x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [flatten_norm_sq, conjugateMixed, Complex.norm_conj]

theorem realScale_inverse (u : PlaceVector K) (c : ℝ) (w : RealPlaceIndex K) :
    realScale K u c w * realScale K (-u) c⁻¹ w = 1 := by
  simp only [realScale, Prod.fst_neg, Pi.neg_apply, Real.log_inv, ← Real.exp_add]
  have he (a b d : ℝ) : a - b/d + (-a - -b/d) = 0 := by ring
  rw [he, Real.exp_zero]

theorem complexScale_inverse (u : PlaceVector K) (c : ℝ) (w : ComplexPlaceIndex K) :
    complexScale K u c w * complexScale K (-u) c⁻¹ w = 2 := by
  simp only [complexScale, Prod.snd_neg, Pi.neg_apply, Real.log_inv]
  rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (by norm_num), ← Real.exp_add]
  have he (a b d : ℝ) : a - b/d + (-a - -b/d) = 0 := by ring
  rw [he, Real.exp_zero, mul_one]

private theorem inner_conjugate (x y : ℂ) : ⟪x, conj y⟫ = (x*y).re := by
  rw [Complex.inner, ← map_mul, Complex.conj_re, mul_comm]

theorem reciprocal_inner (u : PlaceVector K) (c : ℝ) (x y : K) :
    ⟪flatten K (scaleMixed K u c (mixedEmbedding K x)),
      flatten K (conjugateMixed K (scaleMixed K (-u) c⁻¹ (mixedEmbedding K y)))⟫ =
        ((Algebra.trace ℚ K (x*y) : ℚ) : ℝ) := by
  rw [flatten_inner, place_trace K, Finset.mul_sum, map_mul]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun w _ => ?_)
    (Finset.sum_congr rfl fun w _ => ?_)
  · change ⟪realScale K u c w • (mixedEmbedding K x).1 w,
      realScale K (-u) c⁻¹ w • (mixedEmbedding K y).1 w⟫ =
        (mixedEmbedding K x).1 w * (mixedEmbedding K y).1 w
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, realScale_inverse,
      one_mul, Real.inner_apply]
  · change ⟪complexScale K u c w • (mixedEmbedding K x).2 w,
      conj (complexScale K (-u) c⁻¹ w • (mixedEmbedding K y).2 w)⟫ =
        2 * ((mixedEmbedding K x).2 w * (mixedEmbedding K y).2 w).re
    rw [real_inner_smul_left, inner_conjugate, mul_smul_comm, Complex.smul_re,
      smul_eq_mul, ← mul_assoc, complexScale_inverse]

end
end FrontierPrime.Expanded.IdealOrbit
