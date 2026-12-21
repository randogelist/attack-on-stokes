import Mathlib

/-! The field trace over ℚ in mixed coordinates. Each complex place
accounts for two conjugate embeddings with equal real parts. -/
namespace FrontierPrime.Expanded.IdealOrbit
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical
set_option autoImplicit false

variable (K : Type) [Field K] [NumberField K]

private theorem trace_real_parts (a : K) :
    ((Algebra.trace ℚ K a : ℚ) : ℝ) = ∑ σ : K →+* ℂ, (σ a).re := by
  have h := trace_eq_sum_embeddings ℂ (K := ℚ) (x := a)
  rw [eq_ratCast, ← Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ)
    (fun f => f a) (fun φ => φ a) (fun _ => by simp [RingHom.equivRatAlgHom_apply])] at h
  simpa only [Complex.ratCast_re, Complex.re_sum] using congrArg Complex.re h

theorem place_trace (a : K) :
    ((Algebra.trace ℚ K a : ℚ) : ℝ) =
      (∑ w, (mixedEmbedding K a).1 w) + 2 * ∑ w, ((mixedEmbedding K a).2 w).re := by
  have hr (w : {w : InfinitePlace K // IsReal w}) :
      (w.val.embedding a).re = (mixedEmbedding K a).1 w := by
    rw [mixedEmbedding_apply_isReal, ← embedding_of_isReal_apply w.property, Complex.ofReal_re]
  rw [trace_real_parts, ← Equiv.sum_comp (indexEquiv K) (fun σ => (σ a).re)]
  rw [Finset.mul_sum]
  simp only [index, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
    indexEquiv_apply_isReal, indexEquiv_apply_isComplex_fst, indexEquiv_apply_isComplex_snd,
    ComplexEmbedding.conjugate_coe_eq, Complex.conj_re, mixedEmbedding_apply_isComplex,
    hr, two_mul]

end FrontierPrime.Expanded.IdealOrbit
