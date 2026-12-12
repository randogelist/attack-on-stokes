import KTheta6N.Spine.KThetaH1NodeDiagonal
import KTheta6N.Spine.KThetaH1AllPairNoncollision

/-!
# Off-diagonal node interaction by two circle averages

UNCOMPILED CANDIDATE; NO LEAN RUN OR AXIOM AUDIT. This is an adaptation of
the `block_B` argument in Mo's EnergyBlocks.lean to KTheta's actual squared
node centres. It assumes integrability of the actual ordered pair kernel.
It does not assume the circles are separated. The potentially singular
outer angles at which the first circle hits the second centre form a
countable, hence null, set.

The result is a conditional edge towards the frozen node block, not H1.
-/

open MeasureTheory Set Real intervalIntegral Filter Topology

namespace KTheta.H1NodeOffDiagonal
noncomputable section

/-- Product integrability supplies integrability of the iterated section.
The two identical copies of `μcirc` are the unnormalized angular measure. -/
theorem inner_integrable_of_pair (n : ℕ) (x : Fin (6*n) → ℝ)
    (rho : ℝ) (i j : Fin (6*n))
    (hpair : Integrable
      (fun p : ℝ × ℝ => Real.log ‖MoEnergyAmend.atomCurve n x rho (Sum.inl i) p.1 -
        MoEnergyAmend.atomCurve n x rho (Sum.inl j) p.2‖)
      (Stage3.Arch.ZeroMass.μcirc.prod Stage3.Arch.ZeroMass.μcirc)) :
    IntervalIntegrable
      (fun theta => ∫ phi in (0:ℝ)..2*Real.pi,
        Real.log ‖MoEnergyAmend.atomCurve n x rho (Sum.inl i) theta -
          MoEnergyAmend.atomCurve n x rho (Sum.inl j) phi‖)
      volume 0 (2*Real.pi) := by
  have h := hpair.integral_prod_left
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)]
  exact h

/-- One-circle Jensen, with the order of the logarithmic difference reversed.
The excluded `z = c` point is essential because `Real.log 0 = 0`. -/
theorem inner_circle_lower (c z : ℂ) (rho : ℝ) (hrho : 0 < rho)
    (hne : z ≠ c) :
    (2*Real.pi) * Real.log ‖z-c‖ ≤
      ∫ phi in (0:ℝ)..2*Real.pi,
        Real.log ‖z - H1NodeDiagonal.circlePoint c rho phi‖ := by
  have h := H1OneCircleJensen.normalized_circle_log_ge c z rho hrho hne.symm
  change Real.log ‖c-z‖ ≤ (2*Real.pi)⁻¹ *
    (∫ phi in (0:ℝ)..2*Real.pi,
      Real.log ‖H1NodeDiagonal.circlePoint c rho phi-z‖) at h
  have hflip :
      (∫ phi in (0:ℝ)..2*Real.pi,
        Real.log ‖H1NodeDiagonal.circlePoint c rho phi-z‖) =
      (∫ phi in (0:ℝ)..2*Real.pi,
        Real.log ‖z-H1NodeDiagonal.circlePoint c rho phi‖) := by
    apply intervalIntegral.integral_congr
    intro phi hphi
    change Real.log ‖H1NodeDiagonal.circlePoint c rho phi - z‖ =
      Real.log ‖z - H1NodeDiagonal.circlePoint c rho phi‖
    exact congrArg Real.log (norm_sub_rev _ _)
  rw [hflip, norm_sub_rev c z] at h
  have hpi : (0:ℝ) < 2*Real.pi := by positivity
  have hpi0 : (2*Real.pi:ℝ) ≠ 0 := ne_of_gt hpi
  have hm := mul_le_mul_of_nonneg_left h hpi.le
  calc
    (2*Real.pi) * Real.log ‖z-c‖ ≤
        (2*Real.pi) * ((2*Real.pi)⁻¹ *
          (∫ phi in (0:ℝ)..2*Real.pi,
            Real.log ‖z-H1NodeDiagonal.circlePoint c rho phi‖)) := hm
    _ = _ := by field_simp [hpi0]

/-- The actual pairwise node interaction dominates the logarithm of the
centre separation. The diagonal and crossing circles are not assumed
separated; distinct centres and ordered-pair integrability are sufficient. -/
theorem actual_node_off_diagonal (n : ℕ) (x : Fin (6*n) → ℝ)
    (rho : ℝ) (hrho : 0 < rho) (i j : Fin (6*n))
    (hne : (x i)^2 ≠ (x j)^2)
    (hpair : Integrable
      (fun p : ℝ × ℝ => Real.log ‖MoEnergyAmend.atomCurve n x rho (Sum.inl i) p.1 -
        MoEnergyAmend.atomCurve n x rho (Sum.inl j) p.2‖)
      (Stage3.Arch.ZeroMass.μcirc.prod Stage3.Arch.ZeroMass.μcirc)) :
    Real.log ((x j)^2 - (x i)^2) ≤
      FirstEnergy.probabilityPairInt (MoEnergyAmend.atomCurve n x rho)
        SecondEnergy.logKernel (Sum.inl i) (Sum.inl j) := by
  let ci : ℂ := ((x i)^2 : ℂ)
  let cj : ℂ := ((x j)^2 : ℂ)
  have hcentres : ci ≠ cj := by
    dsimp [ci, cj]
    exact_mod_cast hne
  have hpi : (0:ℝ) < 2*Real.pi := by positivity
  have hpi0 : (2*Real.pi:ℝ) ≠ 0 := ne_of_gt hpi
  have houterint : IntervalIntegrable
      (fun theta => (2*Real.pi) * Real.log ‖H1NodeDiagonal.circlePoint ci rho theta-cj‖)
      volume 0 (2*Real.pi) := by
    have h := circleIntegrable_log_norm_sub_const (c := ci) (a := cj) rho
    exact (by simpa only [H1NodeDiagonal.circlePoint, circleMap] using h.const_mul (2*Real.pi))
  have hinnerint := inner_integrable_of_pair n x rho i j hpair
  have haene : ∀ᵐ theta ∂(volume : Measure ℝ),
      H1NodeDiagonal.circlePoint ci rho theta ≠ cj := by
    have hc := H1AllPairNoncollision.atom_fibre_countable n x rho hrho.ne'
      (Sum.inl i) cj
    have h := hc.ae_notMem (volume : Measure ℝ)
    filter_upwards [h] with theta ht
    simpa only [Set.mem_setOf_eq, MoEnergyAmend.atomCurve, Sum.elim_inl,
      H1NodeDiagonal.circlePoint, ci] using ht
  have houter :
      (∫ theta in (0:ℝ)..2*Real.pi,
        (2*Real.pi) * Real.log ‖H1NodeDiagonal.circlePoint ci rho theta-cj‖) ≤
      ∫ theta in (0:ℝ)..2*Real.pi, ∫ phi in (0:ℝ)..2*Real.pi,
        Real.log ‖MoEnergyAmend.atomCurve n x rho (Sum.inl i) theta -
          MoEnergyAmend.atomCurve n x rho (Sum.inl j) phi‖ := by
    refine intervalIntegral.integral_mono_ae (by positivity) houterint hinnerint ?_
    filter_upwards [haene] with theta ht
    have h := inner_circle_lower cj (H1NodeDiagonal.circlePoint ci rho theta) rho hrho ht
    simpa only [MoEnergyAmend.atomCurve, Sum.elim_inl,
      H1NodeDiagonal.circlePoint, ci, cj] using h
  have hcentrelog : Real.log ((x j)^2 - (x i)^2) = Real.log ‖ci-cj‖ := by
    have hcast : ci-cj = (((x i)^2 - (x j)^2 : ℝ) : ℂ) := by
      dsimp [ci, cj]
      push_cast
      ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, Real.log_abs]
    have heq : (x j)^2 - (x i)^2 = -((x i)^2 - (x j)^2) := by ring
    rw [heq, Real.log_neg_eq_log]
  have hjensen := H1OneCircleJensen.normalized_circle_log_ge ci cj rho hrho hcentres
  have hmul := mul_le_mul_of_nonneg_left hjensen (sq_nonneg (2*Real.pi))
  have hcancel : (2*Real.pi)^2 * ((2*Real.pi)⁻¹ *
      (∫ theta in (0:ℝ)..2*Real.pi,
        Real.log ‖ci + (rho:ℂ)*Complex.exp ((theta:ℂ)*Complex.I)-cj‖)) =
      (2*Real.pi) * (∫ theta in (0:ℝ)..2*Real.pi,
        Real.log ‖ci + (rho:ℂ)*Complex.exp ((theta:ℂ)*Complex.I)-cj‖) := by
    calc
      _ = ((2*Real.pi) * (2*Real.pi)⁻¹) *
          ((2*Real.pi) * (∫ theta in (0:ℝ)..2*Real.pi,
            Real.log ‖ci + (rho:ℂ)*Complex.exp ((theta:ℂ)*Complex.I)-cj‖)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hpi0, one_mul]
  rw [hcancel] at hmul
  have hconst :
      (∫ theta in (0:ℝ)..2*Real.pi,
        (2*Real.pi) * Real.log ‖H1NodeDiagonal.circlePoint ci rho theta-cj‖) =
      (2*Real.pi) * (∫ theta in (0:ℝ)..2*Real.pi,
        Real.log ‖ci + (rho:ℂ)*Complex.exp ((theta:ℂ)*Complex.I)-cj‖) := by
    rw [intervalIntegral.integral_const_mul]
    rfl
  rw [← hconst] at hmul
  have hfull := hmul.trans houter
  rw [← hcentrelog] at hfull
  unfold FirstEnergy.probabilityPairInt Stage3.Arch.ZeroMass.pairInt
    SecondEnergy.logKernel
  apply (le_div_iff₀ (sq_pos_of_pos hpi)).2
  simpa only [mul_comm] using hfull

/-- Conditional node-block conclusion for the exact frozen radius. The
remaining analytic input is all-node-pair logarithmic product integrability;
there are no circle-separation hypotheses. -/
theorem frozen_node_lower_of_pair_integrable (n : ℕ) (hn : 0 < n)
    (x : Fin (6*n) → ℝ)
    (hd : (Matrix.vandermonde (fun i => (x i)^2)).det ≠ 0)
    (hpair : ∀ i j : Fin (6*n), Integrable
      (fun p : ℝ × ℝ => Real.log ‖
        MoEnergyAmend.atomCurve n x (H1ActualBlocks.radius n) (Sum.inl i) p.1 -
        MoEnergyAmend.atomCurve n x (H1ActualBlocks.radius n) (Sum.inl j) p.2‖)
      (Stage3.Arch.ZeroMass.μcirc.prod Stage3.Arch.ZeroMass.μcirc)) :
    2 * Real.log (Matrix.vandermonde (fun i => (x i)^2)).det -
        12*(n:ℝ)*Real.log (8*(n:ℝ)) ≤
      64*(n:ℝ)^2 * SecondEnergy.nodeBlock n x (H1ActualBlocks.radius n) := by
  apply H1NodeDiagonal.node_lower_of_off_diagonal n hn x hd
  intro i j hij
  have hinj : Function.Injective (fun k : Fin (6*n) => (x k)^2) := by
    exact Matrix.det_vandermonde_ne_zero_iff.mp hd
  have hne : (x i)^2 ≠ (x j)^2 := fun h => hij (hinj h)
  exact actual_node_off_diagonal n x (H1ActualBlocks.radius n)
    (H1NodeDiagonal.frozen_radius_pos n hn) i j hne (hpair i j)

end
end KTheta.H1NodeOffDiagonal
