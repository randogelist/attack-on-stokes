import KTheta6N.Spine.KThetaConfigurationLogSplit

/-! Exact scaling of the actual D/T logarithmic contribution. Candidate for
external Lean compilation and axiom audit; the global energy bound is open. -/

open Finset Polynomial
open scoped BigOperators
namespace KTheta.ConfigurationPolynomialScale
noncomputable section

/-- Evaluating D is the positive product over the actual numerator roots. -/
theorem log_eval_D (m : ℕ) (y : ℝ) (hy : 0 < y) :
    Real.log (aeval (y^2) (Family.D m)) =
      ∑ j ∈ Icc 1 m, Real.log (y^2+(j:ℝ)^2) := by
  simp only [Family.D, map_prod, map_add, aeval_X, aeval_C,
    eq_ratCast, Rat.cast_pow, Rat.cast_natCast]
  rw [Real.log_prod (fun (j : ℕ) hj => (by positivity : y^2+(j:ℝ)^2 ≠ 0))]

/-- Evaluating the retained denominator is the product over its exact pole interval. -/
theorem log_eval_T (n : ℕ) (y : ℝ) (hy : 0 < y) :
    Real.log (aeval (y^2) (Family.T n)) =
      ∑ j ∈ Icc (n+1) (8*n), Real.log (y^2+(j:ℝ)^2) := by
  simp only [Family.T, Family.poles, map_prod, map_add, aeval_X, aeval_C,
    eq_ratCast, Rat.cast_pow, Rat.cast_natCast]
  rw [Real.log_prod (fun (j : ℕ) hj => (by positivity : y^2+(j:ℝ)^2 ≠ 0))]

/-- The frozen numerator and retained denominator partition all roots up to 8n. -/
theorem log_eval_D_split (n : ℕ) (y : ℝ) (hy : 0 < y) :
    Real.log (aeval (y^2) (Family.D (8*n))) =
      Real.log (aeval (y^2) (Family.D n)) +
        Real.log (aeval (y^2) (Family.T n)) := by
  rw [log_eval_D (8*n) y hy, log_eval_D n y hy, log_eval_T n y hy]
  have hu : Icc 1 n ∪ Icc (n+1) (8*n) = Icc 1 (8*n) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hd : Disjoint (Icc 1 n) (Icc (n+1) (8*n)) := by
    apply Finset.disjoint_left.mpr
    intro j hj hk
    simp only [Finset.mem_Icc] at hj hk
    omega
  rw [← hu, Finset.sum_union hd]

/-- Exact K-scaling of the D logarithm, with no asymptotic remainder. -/
theorem log_eval_D_scaled (m : ℕ) (K x : ℝ) (hK : 0 < K) (hx : 0 < x) :
    Real.log (aeval ((K*x)^2) (Family.D m)) =
      2*(m:ℝ)*Real.log K +
        ∑ j ∈ range m, Real.log (x^2+(((j:ℝ)+1)/K)^2) := by
  rw [log_eval_D m (K*x) (mul_pos hK hx)]
  have hI : Icc 1 m = Ico 1 (m+1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hI, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_comm 1]
  have hterm (j : ℕ) :
      (K*x)^2 + ((j:ℝ)+1)^2 = K^2*(x^2+(((j:ℝ)+1)/K)^2) := by
    field_simp [hK.ne']
    <;> ring
  have hlog (j : ℕ) :
      Real.log ((K*x)^2 + ((j:ℝ)+1)^2) =
        2*Real.log K + Real.log (x^2+(((j:ℝ)+1)/K)^2) := by
    rw [hterm j, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  simp_rw [hlog]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Exact polynomial contribution in terms of the discrete rows used by
`ConfigurationQuadrature.logRows_le`, with its full scale correction. -/
theorem polynomial_log_scaled (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : 0 < x) :
    4 * Real.log (aeval ((8*(n:ℝ)*x)^2) (Family.D n)) -
      Real.log (aeval ((8*(n:ℝ)*x)^2) (Family.T n)) =
      ConfigurationQuadrature.logRows n x -
        6*(n:ℝ)*Real.log (8*(n:ℝ)) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hK : 0 < 8*(n:ℝ) := by positivity
  have hy : 0 < 8*(n:ℝ)*x := mul_pos hK hx
  have hsplit := log_eval_D_split n (8*(n:ℝ)*x) hy
  have hsmall := log_eval_D_scaled n (8*(n:ℝ)) x hK hx
  have hlarge := log_eval_D_scaled (8*n) (8*(n:ℝ)) x hK hx
  unfold ConfigurationQuadrature.logRows
  push_cast at hlarge
  linarith

/-- The concrete polynomial factor satisfies the frozen quadrature bound. -/
theorem polynomial_log_le (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : 0 < x) :
    4 * Real.log (aeval ((8*(n:ℝ)*x)^2) (Family.D n)) -
      Real.log (aeval ((8*(n:ℝ)*x)^2) (Family.T n)) ≤
      8*(n:ℝ)*ConfigurationQuadrature.logField x +
        10*Real.log (16*(n:ℝ)) + 10 -
          6*(n:ℝ)*Real.log (8*(n:ℝ)) := by
  rw [polynomial_log_scaled n hn x hx]
  linarith [ConfigurationQuadrature.logRows_le n hn x hx]

end
end KTheta.ConfigurationPolynomialScale
