import KTheta6N.Spine.Arch

/-!
# Certified energy-diagnostic and tail bridges

Candidate source for the frozen KTheta chain. No Lean invocation was made.
This does not prove that `energyBound` encloses the real paper expression,
nor that `M` obeys the global potential bound, nor the configuration
majorant. Those facts are displayed as explicit hypotheses. In particular,
a finite Boolean check is never identified with an analytic assertion.
-/

namespace KTheta.CustomChain.NextArch

open KTheta.Analytic
open KTheta.Analytic.BoxSound

noncomputable section

/-- The already compiled finite checker contains this exact integer
ceiling equality. This declaration has not itself been externally audited. -/
theorem frozen_energy_ceiling :
    ceilDiv (10000 * energyBound.hi) scale = -6131 := by
  have h := energy_pass
  simp only [energyCheck, Bool.and_eq_true] at h
  simpa only [energyDiagnostic, decide_eq_true_eq] using h.2

/-- Convert the frozen ceiling into an integer upper inequality, without
re-evaluating the expensive fixed-point checker. -/
theorem frozen_energy_integer_upper :
    10000 * energyBound.hi ≤ -6131 * scale := by
  have hceil := frozen_energy_ceiling
  unfold ceilDiv at hceil
  have hscale : scale ≠ 0 := by norm_num [scale]
  have hquot : (-(10000 * energyBound.hi)) / scale = 6131 := by omega
  have hdiv := Int.ediv_mul_le (-(10000 * energyBound.hi)) hscale
  rw [hquot] at hdiv
  linarith

/-- If the computed interval is proved to enclose the specified real
number, the recorded diagnostic gives the strong −6131/10000 bound.
The enclosure is an essential remaining hypothesis. -/
theorem real_energy_cap_of_enclosure {x : ℝ}
    (hx : Encloses energyBound x) : x ≤ -(6131/10000 : ℝ) := by
  have hxu : x * (scale : ℝ) ≤ (energyBound.hi : ℝ) := hx.2.2
  have hcap : (10000 : ℝ) * (energyBound.hi : ℝ) ≤
      (-6131 : ℝ) * (scale : ℝ) := by
    exact_mod_cast frozen_energy_integer_upper
  norm_num [scale] at hxu hcap ⊢
  linarith

/-- Exact dual-energy expression whose real interval enclosure is needed.
`offset` is twice the constant part of the trial-measure potential. -/
def paperEnergy (offset I : ℝ) : ℝ :=
  Stage3.Arch.scaleConstant + (3/4 : ℝ) * (offset - 157/100) - I

/-- The real frozen cap follows once (i) the explicit paper energy has
been proved to lie inside the frozen integer box and (ii) the supremum
of the actual real potential has been bounded by the tangent cap.
Neither premise is proved by this theorem. -/
theorem frozenPotentialCap_of_enclosure_and_tangents (M I offset : ℝ)
    (hbox : Encloses energyBound (paperEnergy offset I))
    (hpotential : M ≤ offset - 157/100) :
    Arch.FrozenPotentialCap M I := by
  have hc := real_energy_cap_of_enclosure hbox
  unfold paperEnergy at hc
  unfold Arch.FrozenPotentialCap Arch.energyTerm
  linarith

/-- Uniform tail control from an explicitly stated analytic majorant.
The majorant's validity for the actual potential remains to be proved. -/
theorem perturbed_tail_lt_neg_eighteen (H : ℝ → ℝ) (ε t : ℝ)
    (hupper : ∀ u : ℝ, 1 ≤ u → H u ≤
      -(2 * Real.pi * u) + (9/4:ℝ) * Real.log u + 5/(512*u^2))
    (hε : ε ≤ 1) (ht : 6 ≤ t) : H t + ε*t < -18 := by
  have ht0 : 0 ≤ t := by linarith
  have hεt : ε*t ≤ t := by
    calc
      ε*t ≤ 1*t := mul_le_mul_of_nonneg_right hε ht0
      _ = t := one_mul t
  have hp := hupper t (show (1:ℝ) ≤ t by linarith)
  have ht := Arch.elementary_tail_below_six ht
  linarith

/-- If the value at the origin exceeds −18, every tail point is strictly
worse than that origin value for every ε≤1. -/
theorem perturbed_tail_below_origin (H : ℝ → ℝ) (ε t : ℝ)
    (hupper : ∀ u : ℝ, 1 ≤ u → H u ≤
      -(2 * Real.pi * u) + (9/4:ℝ) * Real.log u + 5/(512*u^2))
    (hε : ε ≤ 1) (ht : 6 ≤ t) (hzero : -18 < H 0) :
    H t + ε*t < H 0 + ε*0 := by
  have h := perturbed_tail_lt_neg_eighteen H ε t hupper hε ht
  simpa using lt_trans h hzero

end
end KTheta.CustomChain.NextArch
