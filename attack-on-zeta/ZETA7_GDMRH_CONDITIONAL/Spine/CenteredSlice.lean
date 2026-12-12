import ZETA7_GDMRH_CONDITIONAL.Spine.DiskMean
import ZETA7_GDMRH_CONDITIONAL.Spine.PhaseLimit
import Mathlib.Data.Nat.Factorial.Basic

/-! Intermediate receiver; not an additional CX or a replacement for the
four-input upstream theorem. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory AttackOnZetaSeriousCandidateKGRH
open scoped Topology

namespace Zeta7GDMRH

structure CenteredPrimeDiskSlice (k L : ℕ) where
  modulus_ge_two : 2 ≤ L
  phase : ℕ → ℝ
  residue : ℕ → ℂ
  H : ℕ → ℂ → ℂ
  phaseLimit : Tendsto phase atTop (𝓝 (oddZeta k))
  residueLimit : Tendsto residue atTop (𝓝 0)
  holomorphic : ∀ j z, z ∈ closedBall (1 : ℂ) (1 / 4) → DifferentiableAt ℂ (H j) z
  agreement : ∀ j (σ : ℝ), 1 < σ →
    H j (σ : ℂ) = rationalPhasePrimeSeries k L (phase j) σ - residue j / ((σ : ℂ) - 1)
  diskBound : ∃ C : ℝ, ∀ j, (∫ z in ball (1 : ℂ) (1 / 4), ‖H j z‖ ^ 2) ≤ C

def CenteredPrimeDiskCofinalSeven : Prop :=
  ∀ J : ℕ, 2 ≤ J → ∃ j : ℕ, J ≤ j ∧ Nonempty (CenteredPrimeDiskSlice 3 j.factorial)

theorem boundaryBound_of_centeredSlice {k L : ℕ} (D : CenteredPrimeDiskSlice k L) :
    ∃ B : ℝ, ∀ᶠ σ : ℝ in nhdsWithin 1 (Ioi 1),
      ‖rationalPhasePrimeSeries k L (oddZeta k) σ‖ ≤ B := by
  obtain ⟨C, hC⟩ := D.diskBound
  obtain ⟨B, hB⟩ := localL2_to_uniformRealBound D.H C D.holomorphic hC
  refine ⟨B, ?_⟩
  have hupper : ∀ᶠ σ : ℝ in nhdsWithin 1 (Ioi 1), σ < 1 + 1 / 8 :=
    (gt_mem_nhds (show (1 : ℝ) < 1 + 1 / 8 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hupper] with σ hσ hσ'
  have hσ0 : 1 < σ := hσ
  have hphase := (rationalPhasePrimeSeries_continuous k L D.modulus_ge_two σ hσ0).continuousAt.tendsto.comp D.phaseLimit
  have hres : Tendsto (fun j => D.residue j / ((σ : ℂ) - 1)) atTop (𝓝 (0 : ℂ)) := by
    simpa using D.residueLimit.div_const ((σ : ℂ) - 1)
  have hlim : Tendsto (fun j => D.H j (σ : ℂ)) atTop
      (𝓝 (rationalPhasePrimeSeries k L (oddZeta k) σ)) := by
    have ht := hphase.sub hres
    rw [sub_zero] at ht
    apply ht.congr'
    exact Eventually.of_forall (fun j => (D.agreement j σ hσ0).symm)
  exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hlim)
    (Eventually.of_forall (fun j => hB j σ hσ0 hσ'))

end Zeta7GDMRH
