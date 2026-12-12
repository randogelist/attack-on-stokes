import Mathlib

/-! Finite bilinear sums of complex Taylor coefficients and truncated matrices. -/
namespace UniformOddZeta.Sampling

open Matrix

theorem bilinear_derivative {k : ℕ} (f : Fin k → Fin k → ℂ → ℂ)
    (c d : Fin k → ℂ) (h : ℕ) (z : ℂ)
    (hf : ∀ i j, ContDiffAt ℂ (↑h) (f i j) z) :
    iteratedDeriv h (fun u => ∑ i, ∑ j, (c i * d j) * f i j u) z / (h.factorial : ℂ) =
      ∑ i, ∑ j, (c i * d j) * (iteratedDeriv h (f i j) z / (h.factorial : ℂ)) := by
  let g := fun (i j : Fin k) (u : ℂ) => (c i * d j) * f i j u
  let F := fun (i : Fin k) (u : ℂ) => ∑ j, g i j u
  have hg (i j : Fin k) (_ : j ∈ Finset.univ) : ContDiffAt ℂ (↑h) (g i j) z := by
    have hij := hf i j
    unfold g
    fun_prop
  have hF (i : Fin k) (_ : i ∈ Finset.univ) : ContDiffAt ℂ (↑h) (F i) z := by
    unfold F
    exact ContDiffAt.sum (hg i)
  change iteratedDeriv h (fun u => ∑ i, F i u) z / (h.factorial : ℂ) = _
  rw [iteratedDeriv_fun_sum hF, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold F
  rw [iteratedDeriv_fun_sum (hg i), Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold g
  rw [iteratedDeriv_const_mul_field, mul_div_assoc]

theorem bilinear_truncation {k : ℕ} (N : ℕ) (A : ℕ → Fin k → Fin k → ℂ)
    (c d : Fin k → ℂ) :
    (c ⬝ᵥ ((Matrix.of fun i j => ∑ n ∈ Finset.range N, A n i j) *ᵥ d)) =
      ∑ n ∈ Finset.range N, ∑ i, ∑ j, (c i * d j) * A n i j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end UniformOddZeta.Sampling
