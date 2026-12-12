import ZETA7_GDMRH_CONDITIONAL.Spine.CharacterCorrections
import ZETA7_GDMRH_CONDITIONAL.Spine.PrimitiveParityCore
import Mathlib.Analysis.Normed.Group.Bounded

/-! Compatibility wrapper retaining the earlier real-axis gamma bound.
The full complex comparison depends on PrimitiveParityCore instead. -/
set_option autoImplicit false
noncomputable section
open Complex Set
open scoped BigOperators Topology

namespace Zeta7GDMRH

open LanglandsAssembly.AHVRPNTSharpCutoff

private theorem digamma_continuousAt_right (z : ℂ) (hz : 0 < z.re) :
    ContinuousAt Complex.digamma z := by
  have hG : DifferentiableOn ℂ Complex.Gamma {w : ℂ | 0 < w.re} := by
    intro w hw
    apply (Complex.differentiableAt_Gamma w ?_).differentiableWithinAt
    intro n hn
    have he := congrArg Complex.re hn
    change 0 < w.re at hw
    simp only [Complex.neg_re, Complex.natCast_re] at he
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ho : IsOpen {w : ℂ | 0 < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have ha := hG.analyticAt (ho.mem_nhds hz)
  simpa only [Complex.digamma_def, logDeriv_apply] using
    ha.deriv.continuousAt.div ha.continuousAt (Complex.Gamma_ne_zero_of_re_pos hz)

private theorem centeredGamma_continuousOn (ε : ℂ) (he : 0 ≤ ε.re) :
    ContinuousOn (fun σ : ℝ => centeredGamma ε (σ : ℂ)) (Icc 1 2) := by
  intro σ hσ
  have hpos : 0 < (((σ : ℂ) + ε) / 2).re := by
    rw [Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re]
    linarith [hσ.1]
  have harg : ContinuousAt (fun x : ℝ => ((x : ℂ) + ε) / 2) σ :=
    (Complex.continuous_ofReal.continuousAt.add continuousAt_const).div_const _
  have hd := (digamma_continuousAt_right _ hpos).comp harg
  exact ((hd.sub continuousAt_const).div_const _).continuousWithinAt

theorem weightedCenteredGamma_uniform_bound (L : ℕ) [NeZero L] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {q : ℕ} [NeZero q] [Fact q.Prime],
      L.Coprime q → ∀ (a : ZMod q) (σ : ℝ), σ ∈ Icc 1 2 →
        ‖weightedCenteredGamma (L := L) a (σ : ℂ)‖ ≤ B := by
  obtain ⟨B0, h0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (centeredGamma_continuousOn 0 (by norm_num))
  obtain ⟨B1, h1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (centeredGamma_continuousOn 1 (by norm_num))
  have h0pos : 0 ≤ B0 := (norm_nonneg _).trans (h0 1 (by norm_num))
  have h1pos : 0 ≤ B1 := (norm_nonneg _).trans (h1 1 (by norm_num))
  refine ⟨(L.totient : ℝ) * (B0 + B1),
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg h0pos h1pos), ?_⟩
  intro q _ _ hc a σ hσ
  let U := (centeredGamma 0 (σ : ℂ) + centeredGamma 1 (σ : ℂ)) / 2
  let V := (centeredGamma 0 (σ : ℂ) - centeredGamma 1 (σ : ℂ)) / 2
  have hU : ‖U‖ ≤ (B0 + B1) / 2 := by
    dsimp [U]
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact div_le_div_of_nonneg_right
      ((norm_add_le _ _).trans (add_le_add (h0 σ hσ) (h1 σ hσ))) (by norm_num)
  have hV : ‖V‖ ≤ (B0 + B1) / 2 := by
    dsimp [V]
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact div_le_div_of_nonneg_right
      ((norm_sub_le _ _).trans (add_le_add (h0 σ hσ) (h1 σ hσ))) (by norm_num)
  rw [weightedCenteredGamma_eq_twoMoments]
  change ‖primitiveGaussAggregate (L := L) a 1 * U +
    primitiveGaussAggregate (L := L) a (L * q - 1) * V‖ ≤ _
  calc
    _ ≤ ‖primitiveGaussAggregate (L := L) a 1 * U‖ +
        ‖primitiveGaussAggregate (L := L) a (L * q - 1) * V‖ :=
      norm_add_le _ _
    _ ≤ (L.totient : ℝ) * ((B0 + B1) / 2) +
        (L.totient : ℝ) * ((B0 + B1) / 2) := by
      simp only [norm_mul]
      exact add_le_add
        (mul_le_mul (primitiveGaussAggregate_norm_le_totient hc a 1) hU
          (norm_nonneg _) (Nat.cast_nonneg _))
        (mul_le_mul (primitiveGaussAggregate_norm_le_totient hc a _) hV
          (norm_nonneg _) (Nat.cast_nonneg _))
    _ = _ := by ring

#check weightedCenteredGamma_eq_twoMoments
#print axioms weightedCenteredGamma_eq_twoMoments
#check weightedCenteredGamma_uniform_bound
#print axioms weightedCenteredGamma_uniform_bound
#check weightedPrincipalCoefficient
#print axioms weightedPrincipalCoefficient

end Zeta7GDMRH
