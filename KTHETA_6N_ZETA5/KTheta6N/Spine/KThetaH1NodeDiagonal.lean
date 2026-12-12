import KTheta6N.Spine.KThetaH1OneCircleJensen
import KTheta6N.Spine.KThetaH1NodeFinite

/-!
# Diagonal node energy from the one-circle identity

UNCOMPILED CANDIDATE. This source has not been run in Lean and has no
theorem-level axiom-audit evidence. It attempts to discharge the diagonal
pair premise of `H1NodeFinite.node_lower_of_pairwise_circle_bounds`.

It depends on the independent `H1OneCircleJensen.normalized_circle_log`
candidate and its underlying Mathlib circle-average identity. It does not
assert the off-diagonal pair bound, the full node bound, or H1.
-/

open MeasureTheory intervalIntegral

namespace KTheta.H1NodeDiagonal
noncomputable section

/-- The frozen circle parameterization. -/
def circlePoint (c : ℂ) (rho theta : ℝ) : ℂ :=
  c + (rho : ℂ) * Complex.exp ((theta : ℂ) * Complex.I)

/-- Every point on a radius-`rho` circle is at distance `rho` from its
centre, including all values of the angle. -/
theorem centre_distance (c : ℂ) (rho theta : ℝ) (hrho : 0 < rho) :
    ‖c - circlePoint c rho theta‖ = rho := by
  have hexp : ‖Complex.exp ((theta : ℂ) * Complex.I)‖ = 1 := by
    simpa using Complex.norm_exp_ofReal_mul_I theta
  have heq : c - circlePoint c rho theta =
      -((rho : ℂ) * Complex.exp ((theta : ℂ) * Complex.I)) := by
    simp only [circlePoint]
    ring
  rw [heq, norm_neg, norm_mul, hexp, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hrho]

/-- For every fixed angle, averaging the logarithmic distance to a second
point on the same circle gives `log rho`. This includes the collision angle;
the source one-circle integral handles the integrable logarithmic singularity.
-/
theorem self_section_mean (c : ℂ) (rho theta : ℝ) (hrho : 0 < rho) :
    (2 * Real.pi)⁻¹ *
      (∫ phi in (0 : ℝ)..2 * Real.pi,
        Real.log ‖circlePoint c rho theta - circlePoint c rho phi‖) =
      Real.log rho := by
  have h := H1OneCircleJensen.normalized_circle_log c
    (circlePoint c rho theta) rho hrho
  have hrad : rho⁻¹ * ‖c - circlePoint c rho theta‖ = 1 := by
    rw [centre_distance c rho theta hrho]
    exact inv_mul_cancel₀ hrho.ne'
  have hlog : Real.posLog (rho⁻¹ * ‖c - circlePoint c rho theta‖) = 0 := by
    rw [hrad]
    simp [Real.posLog_apply]
  rw [hlog, add_zero] at h
  have hflip :
      (∫ phi in (0 : ℝ)..2 * Real.pi,
        Real.log ‖circlePoint c rho theta - circlePoint c rho phi‖) =
      (∫ phi in (0 : ℝ)..2 * Real.pi,
        Real.log ‖circlePoint c rho phi - circlePoint c rho theta‖) := by
    apply intervalIntegral.integral_congr
    intro phi hphi
    change Real.log ‖circlePoint c rho theta - circlePoint c rho phi‖ =
      Real.log ‖circlePoint c rho phi - circlePoint c rho theta‖
    exact congrArg Real.log (norm_sub_rev _ _)
  rw [hflip]
  simpa only [circlePoint] using h

/-- The unnormalized double integral for one circle has exactly the two
angular mass factors. -/
theorem self_pair_integral (c : ℂ) (rho : ℝ) (hrho : 0 < rho) :
    (∫ theta in (0 : ℝ)..2 * Real.pi,
      ∫ phi in (0 : ℝ)..2 * Real.pi,
        Real.log ‖circlePoint c rho theta - circlePoint c rho phi‖) =
      (2 * Real.pi)^2 * Real.log rho := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hsection (theta : ℝ) :
      (∫ phi in (0 : ℝ)..2 * Real.pi,
        Real.log ‖circlePoint c rho theta - circlePoint c rho phi‖) =
        (2 * Real.pi) * Real.log rho := by
    have h := self_section_mean c rho theta hrho
    calc
      (∫ phi in (0 : ℝ)..2 * Real.pi,
        Real.log ‖circlePoint c rho theta - circlePoint c rho phi‖) =
          (2 * Real.pi) * ((2 * Real.pi)⁻¹ *
            (∫ phi in (0 : ℝ)..2 * Real.pi,
              Real.log ‖circlePoint c rho theta - circlePoint c rho phi‖)) := by
                field_simp [hpi]
      _ = (2 * Real.pi) * Real.log rho := by rw [h]
  simp_rw [hsection]
  rw [intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  ring

/-- Exact diagonal pair energy in the actual normalized KTheta node block. -/
theorem actual_node_diagonal (n : ℕ) (x : Fin (6*n) → ℝ)
    (rho : ℝ) (hrho : 0 < rho) (i : Fin (6*n)) :
    FirstEnergy.probabilityPairInt (MoEnergyAmend.atomCurve n x rho)
      SecondEnergy.logKernel (Sum.inl i) (Sum.inl i) = Real.log rho := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  unfold FirstEnergy.probabilityPairInt Stage3.Arch.ZeroMass.pairInt
    SecondEnergy.logKernel
  simp only [MoEnergyAmend.atomCurve, Sum.elim_inl]
  change (∫ theta in (0 : ℝ)..2 * Real.pi,
      ∫ phi in (0 : ℝ)..2 * Real.pi,
        Real.log ‖circlePoint ((x i)^2 : ℂ) rho theta -
          circlePoint ((x i)^2 : ℂ) rho phi‖) / (2 * Real.pi)^2 =
    Real.log rho
  rw [self_pair_integral _ _ hrho]
  field_simp [hpi]

/-- The radius used by the frozen H1 block certificate is strictly
positive when the index is positive. -/
theorem frozen_radius_pos (n : ℕ) (hn : 0 < n) :
    0 < H1ActualBlocks.radius n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold H1ActualBlocks.radius
  positivity

/-- Jensen's identity supplies the diagonal premise of the actual H1 node
block. Only the off-diagonal inequality remains as an explicit premise. -/
theorem node_lower_of_off_diagonal (n : ℕ) (hn : 0 < n)
    (x : Fin (6*n) → ℝ)
    (hd : (Matrix.vandermonde (fun i => (x i)^2)).det ≠ 0)
    (hoff : ∀ i j : Fin (6*n), i ≠ j →
      Real.log ((x j)^2 - (x i)^2) ≤
        FirstEnergy.probabilityPairInt
          (MoEnergyAmend.atomCurve n x (H1ActualBlocks.radius n))
          SecondEnergy.logKernel (Sum.inl i) (Sum.inl j)) :
    2 * Real.log (Matrix.vandermonde (fun i => (x i)^2)).det -
        12*(n:ℝ)*Real.log (8*(n:ℝ)) ≤
      64*(n:ℝ)^2 * SecondEnergy.nodeBlock n x (H1ActualBlocks.radius n) := by
  apply H1NodeFinite.node_lower_of_pairwise_circle_bounds n hn x hd
  · intro i
    exact le_of_eq (actual_node_diagonal n x (H1ActualBlocks.radius n)
      (frozen_radius_pos n hn) i).symm
  · exact hoff

end
end KTheta.H1NodeDiagonal
