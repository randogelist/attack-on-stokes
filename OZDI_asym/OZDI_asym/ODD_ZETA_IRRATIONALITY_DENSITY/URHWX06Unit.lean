import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06DiskEnergy
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Windows
import Mathlib.Analysis.Analytic.Constructions

/-!
# WX-06 section 5 and revision 5, section 41.3

A nonvanishing analytic multiplier on the disk identifies the two zero
sets. Excluding model zeros at the literal standard L-function additionally
uses the strip and pole checks when constructing the forward transfer.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter GrandReadout LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open LanglandsAssembly.GrandRHCayleyGeometry LanglandsAssembly.GrandRHTaylorObstruction
open scoped Topology

private theorem disk_denominator {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h
  have he : (1 : ℂ) = w := sub_eq_zero.mp h
  rw [← he, norm_one] at hw
  exact lt_irrefl _ hw

theorem primeCayley_right {w : ℂ} (hw : ‖w‖ < 1) :
    1/2 < (primeCayley w).re := by
  have hd := disk_denominator hw
  have ha : primeCayley w + 2 = 5 / (1 - w) := by
    unfold primeCayley
    field_simp [hd]
    ring
  have hb : primeCayley w - 3 = w * (primeCayley w + 2) := by
    rw [ha]
    unfold primeCayley
    ring
  have hne : primeCayley w + 2 ≠ 0 := by
    rw [ha]
    exact div_ne_zero (by norm_num) hd
  have hn : ‖primeCayley w - 3‖ < ‖primeCayley w + 2‖ := by
    rw [hb, norm_mul]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hne) hw
  have hg := inversePrimeCayley_normSq_gap (primeCayley w)
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hg
  nlinarith only [hg, hn, norm_nonneg (primeCayley w - 3)]

private theorem center_sub (s : ℂ) : PoissonLelong.center s = s - 1/2 := by
  apply Complex.ext <;> norm_num [PoissonLelong.center]

variable {Z : ℂ → Prop} {D : Completion Z} {E : EulerData}
    {S : AutomorphicData} {d : S.Datum}

/-- The multiplier cannot acquire zeros elsewhere on the disk. -/
def UnitMatch (D : Completion Z) (S : AutomorphicData) (d : S.Datum) : Prop :=
  ∃ U : ℂ → ℂ, AnalyticOnNhd ℂ U (Metric.ball 0 1) ∧
    (∀ w : ℂ, ‖w‖ < 1 → U w ≠ 0) ∧
    cayleyRegularized S d =ᶠ[𝓝 (0 : ℂ)]
      (fun w => U w * D.H (primeCayley w - 1/2))

private theorem analytic_pullback (D : Completion Z) {U : ℂ → ℂ}
    (hu : AnalyticOnNhd ℂ U (Metric.ball 0 1)) :
    AnalyticOnNhd ℂ (fun w => U w * D.H (primeCayley w - 1/2)) (Metric.ball 0 1) := by
  have hf : DifferentiableOn ℂ (fun w : ℂ => primeCayley w - 1/2) (Metric.ball 0 1) := by
    intro w hw
    have hw' : ‖w‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hw
    have hd := disk_denominator hw'
    apply DifferentiableAt.differentiableWithinAt
    unfold primeCayley
    fun_prop (disch := assumption)
  have hc := hf.analyticOnNhd Metric.isOpen_ball
  intro w hw
  exact (hu w hw).mul ((D.entire.analyticAt _).comp (hc w hw))

/-- The arithmetic energy test is equivalent to the original marked line
law under this match. There is no assumption on a separate readout. -/
theorem UnitMatch.energy_iff_line (h : UnitMatch D S d) (P : PrimeCayleyContinuationInputs S) :
    SparseEnergy (finitePrimeLaguerre S d) ↔ ∀ s, Z s → s.re = (1:ℝ)/2 := by
  obtain ⟨U, ha, hn, germ⟩ := h
  have eq := (P.continuation.analytic d).eqOn_of_preconnected_of_eventuallyEq
    (analytic_pullback D ha) (convex_ball (0 : ℂ) (1 : ℝ)).isPreconnected
    (show (0 : ℂ) ∈ Metric.ball 0 1 by simp) ((P.continuation.centerGerm d).trans germ)
  have at_w (w : ℂ) (hw : ‖w‖ < 1) :
      P.continuation.regularized d w = U w * D.H (PoissonLelong.center (primeCayley w)) := by
    rw [center_sub]
    exact eq (by simpa only [Metric.mem_ball, dist_zero_right] using hw)
  rw [sparseEnergy_iff_disk_nonzero P d]
  constructor
  · intro nonzero
    apply (D.fe.reflectLeft D.marks).iff_no_right.mpr
    intro s hs hp
    have hw := inversePrimeCayley_norm_lt_one s hp
    apply nonzero _ hw
    rw [at_w _ hw, primeCayley_inverse s hp, (D.marks s).mp hs, mul_zero]
  · intro line w hw
    rw [at_w w hw]
    apply mul_ne_zero (hn w hw)
    intro hz
    exact (primeCayley_right hw).ne (line _ ((D.marks _).mpr hz)).symm

theorem UnitMatch.energy_iff_windowTest (h : UnitMatch D S d)
    (P : PrimeCayleyContinuationInputs S) (W : ∀ N, RootWindow D E N) :
    SparseEnergy (finitePrimeLaguerre S d) ↔ WindowTest E :=
  (h.energy_iff_line P).trans (line_iff_windowTest W)

/-- Only the direction into the model requires reading the literal product. -/
theorem UnitMatch.diskMatch (h : UnitMatch D S d)
    (strip : ∀ s : ℂ, Z s → 1/2 < s.re → s.re < 1 ∧ S.poleFactor d s ≠ 0) :
    DiskMatch Z S d := by
  obtain ⟨U, ha, _, germ⟩ := h
  refine ⟨_, analytic_pullback D ha, germ, ?_⟩
  intro s hs hp
  obtain ⟨hu, hq⟩ := strip s hs hp
  refine ⟨hu, hq, ?_⟩
  have hz := (D.marks s).mp hs
  rw [center_sub] at hz
  change U (inversePrimeCayley s) * D.H (primeCayley (inversePrimeCayley s) - 1/2) = 0
  rw [primeCayley_inverse s hp, hz, mul_zero]

end Secondgen.Admission.OddURH.WX06

end
