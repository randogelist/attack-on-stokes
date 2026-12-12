import KTheta6N.Spine.KThetaH1CircleAssembly
import KTheta6N.Spine.KThetaConfigurationVandermondeScale

/-!
Candidate paper-to-Lean scaling bridge. The unscaled interaction estimate is
an explicit analytic premise. No Lean compilation or axiom audit was run.
-/

open Filter Finset
open scoped BigOperators

namespace KTheta.H1UnscaledCircle
noncomputable section

theorem twice_sum_fin_values (m : ℕ) :
    2 * (∑ j : Fin m, ((j : ℕ) : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.cast_zero, zero_add, Fin.val_succ,
        Nat.cast_succ, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      nlinarith [ih]

/-- Exact determinant scaling at the 6n-node, 8n-coordinate normalization. -/
theorem determinant_log_scale (n : ℕ) (hn : 0 < n)
    (x : Fin (6*n) → ℝ)
    (hdet : (Matrix.vandermonde (fun i => (x i)^2)).det ≠ 0) :
    2 * Real.log (Matrix.vandermonde (fun i => (8*(n:ℝ)*x i)^2)).det =
      (72*(n:ℝ)^2 - 12*(n:ℝ)) * Real.log (8*(n:ℝ)) +
      2 * Real.log (Matrix.vandermonde (fun i => (x i)^2)).det := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hK : (0:ℝ) < 8*(n:ℝ) := by positivity
  have hscale := ConfigurationVandermondeScale.log_det_scaled
    (6*n) (8*(n:ℝ)) hK x hdet
  have hsum := twice_sum_fin_values (6*n)
  have hcoeff :
      2 * (∑ j : Fin (6*n), ((j:ℕ):ℝ) * (2 * Real.log (8*(n:ℝ)))) =
        (72*(n:ℝ)^2 - 12*(n:ℝ)) * Real.log (8*(n:ℝ)) := by
    calc
      2 * (∑ j : Fin (6*n), ((j:ℕ):ℝ) * (2 * Real.log (8*(n:ℝ)))) =
          (2 * ∑ j : Fin (6*n), ((j:ℕ):ℝ)) * (2 * Real.log (8*(n:ℝ))) := by
            rw [← Finset.sum_mul]
            ring
      _ = (((6*n : ℕ):ℝ) * (((6*n : ℕ):ℝ) - 1)) *
            (2 * Real.log (8*(n:ℝ))) := by rw [hsum]
      _ = (72*(n:ℝ)^2 - 12*(n:ℝ)) * Real.log (8*(n:ℝ)) := by
            push_cast
            ring
  rw [hcoeff] at hscale
  exact hscale

/-- The paper's unscaled circle-interaction estimate. Its universal
potential-theory proof remains an explicit premise. -/
def UnscaledCircleInteractionBound (U : ℝ → ℝ) (I : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ x : Fin (6*n) → ℝ,
    (∀ i, 0 < x i) →
    (Matrix.vandermonde (fun j => (x j)^2)).det ≠ 0 →
    2 * Real.log (Matrix.vandermonde (fun j => (x j)^2)).det ≤
      16*(n:ℝ)*(∑ i, U ((x i)^2)) - 64*(n:ℝ)^2*I +
        12*(n:ℝ)*Real.log (8*(n:ℝ)) + 76*(n:ℝ)

theorem scaled_interaction_of_unscaled (U : ℝ → ℝ) (I : ℝ)
    (hraw : UnscaledCircleInteractionBound U I) :
    H1CircleAssembly.CircleInteractionBound U I := by
  filter_upwards [hraw, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  intro x hx hd
  have hnpos : 0 < n := by omega
  have hdet : (Matrix.vandermonde (fun j => (x j)^2)).det ≠ 0 := by
    intro hz
    have hscale := ConfigurationVandermondeScale.det_scaled (6*n) (8*(n:ℝ)) x
    rw [hz, mul_zero] at hscale
    exact hd hscale
  have hraw' := hn x hx hdet
  have hscale := determinant_log_scale n hnpos x hdet
  nlinarith only [hraw', hscale]

end
end KTheta.H1UnscaledCircle
