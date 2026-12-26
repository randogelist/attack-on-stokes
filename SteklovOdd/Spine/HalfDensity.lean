import Spine.HalfBessel
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Algebra.Polynomial.Eval.SMul

/-! Uniform approximation by cosine polynomials on the half-period.
The Chebyshev basis converts a polynomial in cos x to integer frequencies. -/

namespace SteklovOdd

private theorem halfSeries_of_polynomial (p : Polynomial ℝ) :
    ∃ (c : ℝ) (v : ℕ → ℝ) (N : ℕ), ∀ x : ℝ,
      p.eval (Real.cos x) = c + halfSeries v N x := by
  let S := Polynomial.Chebyshev.chebyshevTsequence ℝ
  have hu (i : ℕ) : IsUnit (S i).leadingCoeff :=
    isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr (S.ne_zero i))
  let B := S.basis hu
  have hb (i : ℕ) : B i = Polynomial.Chebyshev.T ℝ (i : ℤ) := S.basis_eq_self hu i
  let a := B.repr p
  let N := a.support.sup id
  have hs : a.support ⊆ Finset.range (N + 1) := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have hp : (∑ i ∈ Finset.range (N + 1), a i • B i) = p :=
    (Finsupp.sum_of_support_subset a hs (fun i r => r • B i)
      (fun _ _ => zero_smul _ _)).symm.trans (B.linearCombination_repr p)
  refine ⟨a 0, fun i => a (i + 1), N, ?_⟩
  intro x
  calc
    p.eval (Real.cos x) =
        (∑ i ∈ Finset.range (N + 1), a i • B i).eval (Real.cos x) :=
      congrArg (fun q : Polynomial ℝ => q.eval (Real.cos x)) hp.symm
    _ = ∑ i ∈ Finset.range (N + 1), a i * Real.cos ((i : ℝ) * x) := by
      rw [Polynomial.eval_finsetSum]
      simp only [hb, Polynomial.eval_smul, Polynomial.Chebyshev.T_real_cos, Int.cast_natCast,
        smul_eq_mul]
    _ = _ := by
      rw [Finset.sum_range_succ', add_comm]
      simp only [halfSeries, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]

theorem halfSeries_dense {f : ℝ → ℝ} (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ (c : ℝ) (v : ℕ → ℝ) (N : ℕ), ∀ x ∈ Set.Icc (0 : ℝ) Real.pi,
      |f x - (c + halfSeries v N x)| < ε := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1
    (fun z => f (Real.arccos z)) (hf.comp Real.continuous_arccos).continuousOn ε he
  obtain ⟨c, v, N, h⟩ := halfSeries_of_polynomial p
  refine ⟨c, v, N, ?_⟩
  intro x hx
  have hpx := hp (Real.cos x) ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩
  rw [Real.arccos_cos hx.1 hx.2, h x, abs_sub_comm] at hpx
  exact hpx

end SteklovOdd
