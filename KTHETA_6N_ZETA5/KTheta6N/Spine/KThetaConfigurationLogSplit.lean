import KTheta6N.Spine.KThetaConfigurationQuadrature

/-!
Exact finite log splitting for the actual compact configuration. The
unresolved steps are the scaled Vandermonde and logarithmic-energy bounds.
This candidate has not been compiled or axiom-audited.
-/

open Finset Polynomial
open scoped BigOperators

namespace KTheta.ConfigurationLogSplit
noncomputable section

/-- The density-to-envelope ratio separates into the actual D and T
polynomial factors and the actual weight-to-envelope ratio. -/
theorem log_density_div_envelope (n : ℕ) (y : ℝ) (hy : 0 < y) :
    Real.log (Positive.density n y / Stage3.Arch.envelope n y) =
      4 * Real.log (aeval (y^2) (Family.D n)) -
        Real.log (aeval (y^2) (Family.T n)) +
        Real.log (Apery.w y / Stage3.Arch.envelope n y) := by
  have hD : 0 < aeval (y^2) (Family.D n) :=
    Apery.aeval_D_pos n (sq_nonneg y)
  have hT : 0 < aeval (y^2) (Family.T n) := by
    simp only [Family.T, map_prod, map_add, aeval_X, aeval_C, eq_ratCast,
      Rat.cast_pow, Rat.cast_natCast]
    apply Finset.prod_pos
    intro j hj
    positivity
  have hw : 0 < Apery.w y := Apery.w_pos hy
  have he : 0 < Stage3.Arch.envelope n y := ConfigurationWeight.envelope_pos n hy
  unfold Positive.density
  rw [Real.log_div (mul_ne_zero (div_ne_zero (pow_ne_zero _ hD.ne') hT.ne') hw.ne') he.ne',
    Real.log_mul (div_ne_zero (pow_ne_zero _ hD.ne') hT.ne') hw.ne',
    Real.log_div (pow_ne_zero _ hD.ne') hT.ne', Real.log_pow,
    Real.log_div hw.ne' he.ne']
  ring

/-- The logarithm of the actual configuration-to-envelope ratio is a
Vandermonde log plus a sum of the actual positive density ratios. -/
theorem log_configuration_ratio (n : ℕ) (y : Fin (6*n) → ℝ)
    (hy : ∀ i, 0 < y i) (hc : 0 < Stage3.Arch.configuration n y) :
    Real.log (Stage3.Arch.configuration n y /
      ∏ i, Stage3.Arch.envelope n (y i)) =
      2 * Real.log (Matrix.vandermonde (fun j => y j ^ 2)).det +
        ∑ i, Real.log (Positive.density n (y i) /
          Stage3.Arch.envelope n (y i)) := by
  have hdet : (Matrix.vandermonde (fun j => y j ^ 2)).det ≠ 0 := by
    intro h
    have hz : Stage3.Arch.configuration n y = 0 := by
      simp [Stage3.Arch.configuration, h]
    rw [hz] at hc
    exact (lt_irrefl (0:ℝ)) hc
  have hd : 0 < ∏ i, Positive.density n (y i) := by
    apply Finset.prod_pos
    intro i hi
    exact Positive.density_pos n (hy i)
  have he : 0 < ∏ i, Stage3.Arch.envelope n (y i) := by
    apply Finset.prod_pos
    intro i hi
    exact ConfigurationWeight.envelope_pos n (hy i)
  rw [Stage3.Arch.configuration,
    Real.log_div (mul_ne_zero (pow_ne_zero _ hdet) hd.ne') he.ne',
    Real.log_mul (pow_ne_zero _ hdet) hd.ne', Real.log_pow,
    Real.log_prod (fun i _ => (Positive.density_pos n (hy i)).ne'),
    Real.log_prod (fun i _ => (ConfigurationWeight.envelope_pos n (hy i)).ne'),
    add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Real.log_div (Positive.density_pos n (hy i)).ne'
    (ConfigurationWeight.envelope_pos n (hy i)).ne']

/-- The actual weight/envelope estimate can be inserted into every node of
the exact log split; no distinctness assumption is needed beyond positivity
of the whole configuration. -/
theorem log_configuration_le_weight_split (n : ℕ)
    (y : Fin (6*n) → ℝ) (hy : ∀ i, 0 < y i)
    (hc : 0 < Stage3.Arch.configuration n y) :
    Real.log (Stage3.Arch.configuration n y /
      ∏ i, Stage3.Arch.envelope n (y i)) ≤
      2 * Real.log (Matrix.vandermonde (fun j => y j ^ 2)).det +
        ∑ i, (4 * Real.log (aeval ((y i)^2) (Family.D n)) -
          Real.log (aeval ((y i)^2) (Family.T n)) +
          (-Real.log Real.pi - 2*Real.pi*(y i) +
            (1 / (8*(n:ℝ)))*(y i))) := by
  rw [log_configuration_ratio n y hy hc]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro i hi
  rw [log_density_div_envelope n (y i) (hy i)]
  have hweight := ConfigurationWeight.log_weight_div_envelope_le n (hy i)
  linarith

end
end KTheta.ConfigurationLogSplit
