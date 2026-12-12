import KTheta6N.Spine.KThetaConfigurationPolynomialScale
import KTheta6N.Spine.KTArchField

/-!
Actual compact configuration bound reduced to the scaled finite logarithmic
energy. The pointwise polynomial and weight estimates are already audited in
R6 FIX3. These new candidate proofs have not been compiled or audited; they
do not establish the global configuration bound.
-/

open Finset Polynomial
open scoped BigOperators
namespace KTheta.ConfigurationScaledField
noncomputable section

/-- Combine the actual polynomial-factor estimate and weight estimate at the
actual node y. The field is evaluated at the explicit scaled node y/(8n). -/
theorem pointwise_scaled_bound (n : ℕ) (hn : 0 < n) (y : ℝ) (hy : 0 < y) :
    4 * Real.log (aeval (y^2) (Family.D n)) -
      Real.log (aeval (y^2) (Family.T n)) +
      (-Real.log Real.pi - 2*Real.pi*y + (1 / (8*(n:ℝ)))*y) ≤
        8*(n:ℝ)*Stage3.Arch.compactField (y/(8*(n:ℝ))) +
        10*Real.log (16*(n:ℝ)) + 10 -
        6*(n:ℝ)*Real.log (8*(n:ℝ)) - Real.log Real.pi + y/(8*(n:ℝ)) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hK : (0:ℝ) < 8*(n:ℝ) := by positivity
  let t : ℝ := y/(8*(n:ℝ))
  have ht : 0 < t := div_pos hy hK
  have hscale : 8*(n:ℝ)*t = y := by
    dsimp [t]
    field_simp [hK.ne'] <;> ring
  have hpoly := ConfigurationPolynomialScale.polynomial_log_le n hn t ht
  rw [hscale] at hpoly
  have hunit : (1 / (8*(n:ℝ)))*y = t := by
    rw [← hscale]
    field_simp [hK.ne'] <;> ring
  have hlinear : (8*(n:ℝ))*(2*Real.pi*t) = 2*Real.pi*y := by
    rw [← hscale]
    ring
  have heq :
      (8*(n:ℝ)*ConfigurationQuadrature.logField t +
        10*Real.log (16*(n:ℝ)) + 10 -
        6*(n:ℝ)*Real.log (8*(n:ℝ))) +
      (-Real.log Real.pi - 2*Real.pi*y + (1 / (8*(n:ℝ)))*y) =
        8*(n:ℝ)*Stage3.Arch.compactField t +
        10*Real.log (16*(n:ℝ)) + 10 -
        6*(n:ℝ)*Real.log (8*(n:ℝ)) - Real.log Real.pi + t := by
    rw [hunit, ← hlinear]
    unfold Stage3.Arch.compactField ConfigurationQuadrature.logField
    ring
  calc
    _ ≤ (8*(n:ℝ)*ConfigurationQuadrature.logField t +
        10*Real.log (16*(n:ℝ)) + 10 -
        6*(n:ℝ)*Real.log (8*(n:ℝ))) +
      (-Real.log Real.pi - 2*Real.pi*y + (1 / (8*(n:ℝ)))*y) :=
      add_le_add_left hpoly _
    _ = _ := by simpa only [t] using heq

/-- Concrete configuration-to-envelope bound with the remaining geometric
Vandermonde term and compact field displayed explicitly. -/
theorem configuration_le_scaled_field (n : ℕ) (hn : 0 < n)
    (y : Fin (6*n) → ℝ) (hy : ∀ i, 0 < y i)
    (hc : 0 < Stage3.Arch.configuration n y) :
    Real.log (Stage3.Arch.configuration n y /
      ∏ i, Stage3.Arch.envelope n (y i)) ≤
      2 * Real.log (Matrix.vandermonde (fun j => y j ^ 2)).det +
        ∑ i, (8*(n:ℝ)*Stage3.Arch.compactField (y i/(8*(n:ℝ))) +
          10*Real.log (16*(n:ℝ)) + 10 -
          6*(n:ℝ)*Real.log (8*(n:ℝ)) - Real.log Real.pi +
          y i/(8*(n:ℝ))) := by
  have h := ConfigurationLogSplit.log_configuration_le_weight_split n y hy hc
  apply h.trans
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro i hi
  exact pointwise_scaled_bound n hn (y i) (hy i)

end
end KTheta.ConfigurationScaledField
