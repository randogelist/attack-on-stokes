import KTheta6N.Spine.KThetaH1ComparisonSectionTransfer
import KTheta6N.Spine.EnergyCurveBounds
import KTheta6N.Spine.KThetaH1MoArcsineAtoms

/-!
Candidate adapter from Mo's general arcsine logarithmic integral to the actual ten
KTheta comparison curves. This file does not establish product
integrability or H1. It has not been compiled; the local Mo port is adapted
from Lean 4.34.0-rc1 and must be rebuilt for the user's 4.33.0 setup.
No local Lean execution or audit has occurred.
-/

open MeasureTheory
open Real
namespace KTheta.H1ComparisonSectionsFromMo
noncomputable section

/-- The logarithmic potential is constant on the support of an arcsine
curve whose center equals its positive half-length. This is the inside case
of the general complex-root identity; no Mo table or 16-arc data is used. -/
theorem arcsine_inside_log_mean {r t : ℝ} (hr : 0 < r)
    (ht0 : 0 ≤ t) (ht2 : t ≤ 2*r) :
    (∫ φ in (0 : ℝ)..2*Real.pi,
      Real.log ‖(t : ℂ) - H1MoArcsinePort.arcCurve r r φ‖) =
        2*Real.pi*Real.log (r/2) := by
  let u : ℝ := (t-r)/r
  have humin : -1 ≤ u := by
    dsimp [u]
    exact (le_div_iff₀ hr).2 (by nlinarith)
  have humax : u ≤ 1 := by
    dsimp [u]
    exact (div_le_iff₀ hr).2 (by nlinarith)
  have hu2 : 0 ≤ 1-u^2 := by
    have hprod : 0 ≤ (1-u)*(1+u) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [hprod]
  let v : ℝ := Real.sqrt (1-u^2)
  have hv2 : v^2 = 1-u^2 := by
    dsimp [v]
    exact Real.sq_sqrt hu2
  have hv2C : ((v^2 : ℝ) : ℂ) = ((1-u^2 : ℝ) : ℂ) := by
    exact_mod_cast hv2
  have hs : (((v : ℂ)*Complex.I)^2) = (u : ℂ)^2-1 := by
    calc
      (((v : ℂ)*Complex.I)^2) = -((v^2 : ℝ) : ℂ) := by
        rw [mul_pow, Complex.I_sq, mul_neg, mul_one, ← Complex.ofReal_pow]
      _ = (u : ℂ)^2-1 := by rw [hv2C]; push_cast; ring
  have hplus2 : ‖(u : ℂ)+(v : ℂ)*Complex.I‖^2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, zero_add, mul_one]
    nlinarith only [hv2]
  have hminus2 : ‖(u : ℂ)-(v : ℂ)*Complex.I‖^2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, zero_sub, mul_one]
    nlinarith only [hv2]
  have hplus : ‖(u : ℂ)+(v : ℂ)*Complex.I‖ = 1 := by
    nlinarith [norm_nonneg ((u : ℂ)+(v : ℂ)*Complex.I)]
  have hminus : ‖(u : ℂ)-(v : ℂ)*Complex.I‖ = 1 := by
    nlinarith [norm_nonneg ((u : ℂ)-(v : ℂ)*Complex.I)]
  have huC : (((t : ℂ)-(r : ℂ))/(r : ℂ)) = (u : ℂ) := by
    dsimp [u]
    simp only [Complex.ofReal_div, Complex.ofReal_sub]
  have hs' : (((v : ℂ)*Complex.I)^2) =
      (((t : ℂ)-(r : ℂ))/(r : ℂ))^2-1 := by rw [huC]; exact hs
  have hmean := H1MoArcsinePort.arc_log_integral
    (z := (t : ℂ)) (m := r) (r := r) hr
    (sq := (v : ℂ)*Complex.I) hs'
  rw [huC, hplus, hminus] at hmean
  simpa [posLog_apply] using hmean

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
/-- The actual frozen radii are increasing in the index. -/
theorem comparisonRadius_mono (i j : Fin 10) (hij : i ≤ j) :
    MoEnergyAmend.comparisonRadius i ≤ MoEnergyAmend.comparisonRadius j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [MoEnergyAmend.comparisonRadius, Frontier.Arch.radii] at *
  all_goals norm_num [Fin.le_def] at hij

/-- Every point on the smaller frozen arc lies in the larger arc's support. -/
theorem arc_point_mem (i j : Fin 10) (hij : i ≤ j) (θ : ℝ) :
    let ri := MoEnergyAmend.comparisonRadius i
    let rj := MoEnergyAmend.comparisonRadius j
    0 ≤ ri^2 / 2 * (1 + Real.cos θ) ∧
      ri^2 / 2 * (1 + Real.cos θ) ≤ rj^2 := by
  dsimp
  have hri := FirstEnergy.comparisonRadius_pos i
  have hrj := FirstEnergy.comparisonRadius_pos j
  have hr := comparisonRadius_mono i j hij
  have hr2 : (MoEnergyAmend.comparisonRadius i)^2 ≤
      (MoEnergyAmend.comparisonRadius j)^2 := by nlinarith
  have hc0 : 0 ≤ 1 + Real.cos θ := by linarith [Real.neg_one_le_cos θ]
  have hc2 : 1 + Real.cos θ ≤ 2 := by linarith [Real.cos_le_one θ]
  have hmul : 0 ≤ (MoEnergyAmend.comparisonRadius i)^2 *
      (2 - (1 + Real.cos θ)) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hc2)
  constructor
  · positivity
  · nlinarith only [hr2, hmul]

/-- The local Mo arcsine integral proves the exact forward sections for the
frozen KTheta curves. This is valid also at support endpoints and diagonal
pairs. The only geometric input is radius ordering. -/
theorem forwardSections (n : ℕ) (x : Fin (6*n) → ℝ) (eps : ℝ) :
    H1ComparisonSectionTransfer.ForwardSections n x eps := by
  intro i j hij θ
  let ri := MoEnergyAmend.comparisonRadius i
  let rj := MoEnergyAmend.comparisonRadius j
  let t : ℝ := ri^2 / 2 * (1 + Real.cos θ)
  have ht : 0 ≤ t ∧ t ≤ rj^2 := by
    simpa only [t, ri, rj] using arc_point_mem i j hij θ
  have hrj : 0 < rj := FirstEnergy.comparisonRadius_pos j
  have hd : (0 : ℝ) < rj^2/2 := by positivity
  have ht2 : t ≤ 2*(rj^2/2) := by nlinarith [ht.2]
  have hmean := arcsine_inside_log_mean hd ht.1 ht2
  have harc (φ : ℝ) :
      H1MoArcsinePort.arcCurve (rj^2/2) (rj^2/2) φ =
        (((rj^2 / 2 * (1 + Real.cos φ) : ℝ) : ℂ)) := by
    unfold H1MoArcsinePort.arcCurve
    congr 1
    ring
  simp_rw [harc] at hmean
  have hhalf : (rj^2/2)/2 = rj^2/4 := by ring
  rw [hhalf] at hmean
  change (∫ φ in (0 : ℝ)..2*Real.pi,
      Real.log ‖(t : ℂ) - (((rj^2 / 2 * (1 + Real.cos φ) : ℝ) : ℂ))‖) =
        (2*Real.pi) * Real.log (rj^2 / 4)
  exact hmean

/-- The remaining product-integrability premise is explicit. Once supplied,
the actual KTheta comparison block has the finite triangular expression. -/
theorem comparisonBlock_eq_triangular_of_integrable
    (n : ℕ) (x : Fin (6*n) → ℝ) (eps : ℝ)
    (hint : H1ComparisonSectionTransfer.ComparisonPairsIntegrable n x eps) :
    SecondEnergy.comparisonBlock n x eps =
      H1ComparisonSectionTransfer.triangularComparisonEnergy := by
  exact H1ComparisonSectionTransfer.comparisonBlock_eq_triangular n x eps
    (forwardSections n x eps) hint

end
end KTheta.H1ComparisonSectionsFromMo
