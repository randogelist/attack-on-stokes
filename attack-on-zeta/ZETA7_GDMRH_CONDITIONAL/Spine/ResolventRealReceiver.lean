import ZETA7_GDMRH_CONDITIONAL.Spine.CenteredComparison
import ZETA7_GDMRH_CONDITIONAL.Spine.Arithmetic
import ZETA7_GDMRH_CONDITIONAL.Spine.RealPrimeCorrection
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
Real-axis contraction of the GDMRH receiver.
The literal centered zero resolvent is holomorphic on the needed disk.
The prime series itself need not be continued. Only a real-axis bound
for its exact centered mixed-von-Mangoldt comparison remains.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open AttackOnZetaSeriousCandidateKGRH
open scoped BigOperators Topology

namespace Zeta7GDMRH

def centeredCauchyTerm (ρ w z : ℂ) : ℂ :=
  w * ((z - ρ)⁻¹ - ((2 : ℂ) - ρ)⁻¹)

private theorem criticalPoint_re (t : ℝ) :
    (LanglandsAssembly.AHVRPNTSharpCutoff.criticalPoint t).re = 1 / 2 := by
  simp [LanglandsAssembly.AHVRPNTSharpCutoff.criticalPoint, Complex.mul_re]

private theorem disk_re_gt (z : ℂ) (hz : z ∈ ball (1 : ℂ) (3 / 8)) :
    (5 / 8 : ℝ) < z.re := by
  have hn : ‖z - 1‖ < (3 / 8 : ℝ) := by
    simpa only [mem_ball, dist_eq_norm] using hz
  have hr := (abs_lt.mp ((Complex.abs_re_le_norm (z - 1)).trans_lt hn)).1
  simp only [Complex.sub_re, Complex.one_re] at hr
  linarith

theorem centeredCauchyTerm_norm_le_anchor (ρ w z : ℂ)
    (hρ : ρ.re = 1 / 2) (hz : z ∈ ball (1 : ℂ) (3 / 8)) :
    ‖centeredCauchyTerm ρ w z‖ ≤ 8 * ‖centeredCauchyTerm ρ w 1‖ := by
  have hzr := disk_re_gt z hz
  have hn : ‖z - 1‖ < (3 / 8 : ℝ) := by
    simpa only [mem_ball, dist_eq_norm] using hz
  have hlow : (1 / 8 : ℝ) < ‖z - ρ‖ := by
    have hr := Complex.re_le_norm (z - ρ)
    simp only [Complex.sub_re, hρ] at hr
    linarith
  have hz0 : z - ρ ≠ 0 := norm_pos_iff.mp (by linarith)
  have h10 : (1 : ℂ) - ρ ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    norm_num [Complex.sub_re, hρ] at hr
  have h20 : (2 : ℂ) - ρ ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    norm_num [Complex.sub_re, hρ] at hr
  have hfactor : centeredCauchyTerm ρ w z =
      ((2 - z) * (1 - ρ) / (z - ρ)) * centeredCauchyTerm ρ w 1 := by
    unfold centeredCauchyTerm
    field_simp [hz0, h10, h20] <;> ring
  have h2 : ‖(2 : ℂ) - z‖ ≤ 2 := by
    calc
      _ = ‖(1 : ℂ) + (1 - z)‖ := by congr 1; ring
      _ ≤ ‖(1 : ℂ)‖ + ‖(1 : ℂ) - z‖ := norm_add_le _ _
      _ ≤ 2 := by
        rw [norm_one, norm_sub_rev (1 : ℂ) z]
        linarith
  have hratio : ‖(1 : ℂ) - ρ‖ ≤ 4 * ‖z - ρ‖ := by
    calc
      _ = ‖((1 : ℂ) - z) + (z - ρ)‖ := by congr 1; ring
      _ ≤ ‖(1 : ℂ) - z‖ + ‖z - ρ‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_sub_rev (1 : ℂ) z]
        linarith
  have hratio' : ‖(1 : ℂ) - ρ‖ / ‖z - ρ‖ ≤ 4 :=
    (div_le_iff₀ (by linarith : 0 < ‖z - ρ‖)).mpr hratio
  have hcoef : ‖((2 : ℂ) - z) * (1 - ρ) / (z - ρ)‖ ≤ 8 := by
    rw [norm_div, norm_mul, mul_div_assoc]
    calc
      _ ≤ (2 : ℝ) * 4 := mul_le_mul h2 hratio' (by positivity) (by norm_num)
      _ = 8 := by norm_num
  rw [hfactor, norm_mul]
  exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)

theorem centeredCauchyTerm_differentiableOn (ρ w : ℂ) (hρ : ρ.re = 1 / 2) :
    DifferentiableOn ℂ (centeredCauchyTerm ρ w) (ball (1 : ℂ) (3 / 8)) := by
  intro z hz
  have hz0 : z - ρ ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.zero_re, hρ] at hr
    linarith [disk_re_gt z hz]
  have hsub : DifferentiableAt ℂ (fun x : ℂ => x - ρ) z :=
    differentiableAt_id.sub (differentiableAt_const ρ)
  have hi : DifferentiableAt ℂ (fun x : ℂ => (x - ρ)⁻¹) z := hsub.inv hz0
  exact ((hi.sub (differentiableAt_const (((2 : ℂ) - ρ)⁻¹))).const_mul w).differentiableWithinAt

/-- Only one anchored summability statement is necessary for holomorphy
on the disk. Finite-dimensional complex summability gives absolute
summability; the uniform factor 8 follows from the pole-line geometry. -/
theorem centeredCriticalSum_differentiableOn (w : ℝ → ℂ)
    (hs : Summable (fun t : ℝ =>
      centeredCauchyTerm (LanglandsAssembly.AHVRPNTSharpCutoff.criticalPoint t) (w t) 1)) :
    DifferentiableOn ℂ (fun z : ℂ => ∑' t : ℝ,
      centeredCauchyTerm (LanglandsAssembly.AHVRPNTSharpCutoff.criticalPoint t) (w t) z)
      (ball (1 : ℂ) (3 / 8)) := by
  apply Complex.differentiableOn_tsum_of_summable_norm
    (u := fun t => 8 * ‖centeredCauchyTerm
      (LanglandsAssembly.AHVRPNTSharpCutoff.criticalPoint t) (w t) 1‖)
    (hs.norm.mul_left 8)
  · intro t
    exact centeredCauchyTerm_differentiableOn _ _ (criticalPoint_re t)
  · exact isOpen_ball
  · intro t z hz
    exact centeredCauchyTerm_norm_le_anchor _ _ z (criticalPoint_re t) hz

theorem GDMRHSliceSeven.R_differentiableOn {L : ℕ} (D : GDMRHSliceSeven L)
    (j : ℕ) : DifferentiableOn ℂ (D.R j) (ball (1 : ℂ) (3 / 8)) := by
  classical
  let A := D.approximants
  letI : NeZero (A.q j) := ⟨(A.prime j).ne_zero⟩
  change DifferentiableOn ℂ (fun s : ℂ =>
    ∑ η : DirichletCharacter ℂ L, ∑ ψ : DirichletCharacter ℂ (A.q j),
      kingsGaussCoefficient (A.numerator j : ZMod (A.q j)) ψ *
        (∑' t : ℝ, A.zeroTerm D.modulus_ge_two j η ψ s t)) _
  apply DifferentiableOn.fun_sum
  intro η _
  apply DifferentiableOn.fun_sum
  intro ψ _
  letI : NeZero (L * A.q j) :=
    ⟨Nat.mul_ne_zero (by have := D.modulus_ge_two; omega) (A.prime j).ne_zero⟩
  let χ := kingsJoinedCharacter η ψ
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let w : ℝ → ℂ := fun t =>
    (LanglandsAssembly.AHVRPNTSharpCutoff.multiplicity χ.primitiveCharacter t : ℂ)
  have hone : (1 : ℂ) ∈ kingsRightHalf := by
    change (1 / 2 : ℝ) < (1 : ℂ).re
    norm_num
  have hs : Summable (fun t : ℝ =>
      centeredCauchyTerm (LanglandsAssembly.AHVRPNTSharpCutoff.criticalPoint t) (w t) 1) :=
    D.zeroSummable j η ψ 1 hone
  exact (centeredCriticalSum_differentiableOn w hs).const_mul _

theorem GDMRHSliceSeven.R_uniformRealBound {L : ℕ} (D : GDMRHSliceSeven L) :
    ∃ B : ℝ, ∀ j : ℕ, ∀ σ : ℝ, 1 < σ → σ < 1 + 1 / 8 →
      ‖D.R j (σ : ℂ)‖ ≤ B := by
  obtain ⟨C, hC⟩ := D.localDiskL2
  apply localL2_to_uniformRealBound D.R C
  · intro j z hz
    have hmem : z ∈ ball (1 : ℂ) (3 / 8) :=
      mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hz) (by norm_num))
    exact (D.R_differentiableOn j).differentiableAt (isOpen_ball.mem_nhds hmem)
  · exact fun j => (hC j).2

/-- OPEN exact comparison obligation on the real axis. This is not a
new CX. It is to be derived from the completed-L centered identity
and the uniform parity/imprimitive/principal/anchor corrections.
The prime-only and q-prime corrections are now supplied by the
unconditional RealPrimeCorrection module. -/
def GDMRHMixedRealComparisonSeven {L : ℕ} (D : GDMRHSliceSeven L) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ j : ℕ, ∀ σ : ℝ, 1 < σ → σ < 1 + 1 / 8 →
    ‖realMixedMangoldtSeries L (D.approximants.q j) (D.approximants.phase j) σ -
      D.approximants.residue j / ((σ : ℂ) - 1) + D.R j (σ : ℂ)‖ ≤ K

def GDMRHMixedRealProviderSeven : Prop :=
  ∀ L : ℕ, ∀ D : GDMRHSliceSeven L, GDMRHMixedRealComparisonSeven D

theorem boundaryBound_of_mixedRealComparison {L : ℕ} (D : GDMRHSliceSeven L)
    (hcmp : GDMRHMixedRealComparisonSeven D) :
    ∃ B : ℝ, ∀ᶠ σ : ℝ in nhdsWithin 1 (Ioi 1),
      ‖rationalPhasePrimeSeries 3 L (oddZeta 3) σ‖ ≤ B := by
  obtain ⟨K, _, hK⟩ := hcmp
  obtain ⟨B, hB⟩ := D.R_uniformRealBound
  let P := realPrimeCorrectionBound L
  refine ⟨P + K + B, ?_⟩
  have hupper : ∀ᶠ σ : ℝ in nhdsWithin 1 (Ioi 1), σ < 1 + 1 / 8 :=
    (gt_mem_nhds (show (1 : ℝ) < 1 + 1 / 8 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hupper] with σ hσ hσ'
  have hσ0 : 1 < σ := hσ
  let A := D.approximants
  let F : ℕ → ℂ := fun j =>
    rationalPhasePrimeSeries 3 L (A.phase j) σ - A.residue j / ((σ : ℂ) - 1)
  have hphase := (rationalPhasePrimeSeries_continuous 3 L
    D.modulus_ge_two σ hσ0).continuousAt.tendsto.comp A.phase_tendsto
  have hres : Tendsto (fun j => A.residue j / ((σ : ℂ) - 1)) atTop (𝓝 (0 : ℂ)) := by
    simpa using A.residue_tendsto.div_const ((σ : ℂ) - 1)
  have hlim : Tendsto F atTop (𝓝 (rationalPhasePrimeSeries 3 L (oddZeta 3) σ)) := by
    simpa only [F, sub_zero, Function.comp_def] using hphase.sub hres
  have hpoint (j : ℕ) : ‖F j‖ ≤ P + K + B := by
    let M := realMixedMangoldtSeries L (A.q j) (A.phase j) σ
    let G := M - A.residue j / ((σ : ℂ) - 1) + D.R j (σ : ℂ)
    let E := rationalPhasePrimeSeries 3 L (A.phase j) σ - M
    have hE : ‖E‖ ≤ P :=
      realPrime_mixed_difference_bound L (A.q j) D.modulus_ge_two
        (A.prime j) (A.phase j) σ hσ0
    have hG : ‖G‖ ≤ K := hK j σ hσ0 hσ'
    have he : F j = (E + G) - D.R j (σ : ℂ) := by
      dsimp [F, E, G]
      ring
    rw [he]
    calc
      _ ≤ ‖E + G‖ + ‖D.R j (σ : ℂ)‖ := norm_sub_le _ _
      _ ≤ (‖E‖ + ‖G‖) + ‖D.R j (σ : ℂ)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ P + K + B := by linarith [hB j σ hσ0 hσ']
  exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hlim)
    (Eventually.of_forall hpoint)

/-- Partial receiver only. No global holomorphic continuation of the
centered prime series is required. The exact upstream mixed real-axis
comparison remains an explicit theorem obligation. -/
theorem ZETA7_GDMRH_MIXED_REAL_RECEIVER_PUBLIC
    (hG : GDMRHCofinalSeven) (hP : GDMRHMixedRealProviderSeven) :
    Irrational (oddZeta 3) := by
  by_contra hnot
  obtain ⟨r, hr⟩ := exists_rat_of_not_irrational hnot
  let J := max 2 r.den
  obtain ⟨j, hj, ⟨D⟩⟩ := hG J (le_max_left 2 r.den)
  have hden_le : r.den ≤ j := le_trans (le_max_right 2 r.den) hj
  have hden : r.den ∣ j.factorial := Nat.dvd_factorial r.den_pos hden_le
  obtain ⟨B, hB⟩ := boundaryBound_of_mixedRealComparison D (hP j.factorial D)
  exact rationalValueContradictsBoundaryBound D.modulus_ge_two r hr hden B hB

end Zeta7GDMRH
