import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Correction
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06PoleProduct
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06CharacterEuler

/-!
# WX-06. Recover the local logarithmic derivatives from actual factors

A nonvanishing analytic unit on the half-plane can multiply the product
of the listed linear factors. Agreement with the model is local at 3.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open LanglandsAssembly.GrandRHPoleRegularization
open scoped Topology

variable {S : AutomorphicData} {d : S.Datum} {B : PoleList}

def PoleGerm (S : AutomorphicData) (d : S.Datum) (B : PoleList) : Prop :=
  ∃ U : ℂ → ℂ, AnalyticOnNhd ℂ U {s : ℂ | 1/2 < s.re} ∧
    (∀ s : ℂ, 1/2 < s.re → U s ≠ 0) ∧ S.poleFactor d =ᶠ[𝓝 (3:ℂ)] U * B.factor

theorem PoleGerm.of_factor (h : S.poleFactor d =ᶠ[𝓝 (3:ℂ)] B.factor) : PoleGerm S d B := by
  refine ⟨fun _ => 1, fun _ _ => analyticAt_const, fun _ _ => one_ne_zero, ?_⟩
  filter_upwards [h] with s hs
  simpa only [Pi.mul_apply, one_mul] using hs

theorem cayley_tendsto_three : Tendsto primeCayley (𝓝 0) (𝓝 3) := by
  simpa [primeCayley] using (analytic_cayley_disk 0 (by simp)).continuousAt.tendsto

def PoleRegularAtCenter (S : AutomorphicData) (d : S.Datum) : Prop :=
  ∀ᶠ w : ℂ in 𝓝 0, DifferentiableAt ℂ (fun z => S.poleFactor d (primeCayley z)) w ∧
    S.poleFactor d (primeCayley w) ≠ 0

theorem PoleGerm.outputs (h : PoleGerm S d B) :
    PoleRegularAtCenter S d ∧ PoleNormalization S d B := by
  obtain ⟨U, hu, hn, hg⟩ := h
  let A : ℂ → ℂ := fun w => deriv U (primeCayley w) / U (primeCayley w)
  have ha : AnalyticOnNhd ℂ A (Metric.ball 0 1) := by
    intro w hw
    have hr := primeCayley_right (w := w)
      (by simpa only [Metric.mem_ball, dist_zero_right] using hw)
    exact ((hu.deriv _ hr).div (hu _ hr) (hn _ hr)).comp (analytic_cayley_disk w hw)
  have both : ∀ᶠ w : ℂ in 𝓝 0,
      (DifferentiableAt ℂ (fun z => S.poleFactor d (primeCayley z)) w ∧
        S.poleFactor d (primeCayley w) ≠ 0) ∧
      poleLogDerivative S d w = deriv primeCayley w * (B.polar (primeCayley w) + A w) := by
    filter_upwards [cayley_re_near_center, cayley_tendsto_three.eventually hg.eventuallyEq_nhds,
      Metric.ball_mem_nhds (0:ℂ) one_pos] with w hw hq hmem
    have h1 : 1 < (primeCayley w).re := by linarith
    have h2 : 1/2 < (primeCayley w).re := by linarith
    have un := hn _ h2
    have bn := B.factor_ne h1
    have hd := ((hu _ h2).differentiableAt.hasDerivAt.mul
      (B.factor_hasDerivAt h1)).congr_of_eventuallyEq hq
    have hc := hd.comp w (analytic_cayley_disk w hmem).differentiableAt.hasDerivAt
    have eq : S.poleFactor d (primeCayley w) = U (primeCayley w) * B.factor (primeCayley w) :=
      hq.eq_of_nhds
    refine ⟨⟨hc.differentiableAt, eq.symm ▸ mul_ne_zero un bn⟩, ?_⟩
    change deriv (S.poleFactor d ∘ primeCayley) w / S.poleFactor d (primeCayley w) = _
    rw [hc.deriv, eq]
    dsimp only [A]
    field_simp [un, bn] <;> ring
  exact ⟨both.mono fun _ hw => hw.1, A, ha, both.mono fun _ hw => hw.2⟩

theorem LocalLogLaw.eulerCenter (law : LocalLogLaw S d) (reg : PoleRegularAtCenter S d) :
    EulerCenter S d := by
  unfold LocalLogLaw at law
  unfold PoleRegularAtCenter at reg
  unfold EulerCenter
  filter_upwards [law, reg, Metric.ball_mem_nhds (0:ℂ) one_pos] with w hl hq hw
  obtain ⟨hl, lnz, he⟩ := hl
  obtain ⟨hq, qnz⟩ := hq
  have hc := hl.hasDerivAt.comp w (analytic_cayley_disk w hw).differentiableAt.hasDerivAt
  have hd := hq.hasDerivAt.mul hc
  change deriv ((fun z => S.poleFactor d (primeCayley z)) * (S.standardL d ∘ primeCayley)) w /
    (S.poleFactor d (primeCayley w) * S.standardL d (primeCayley w)) =
      poleLogDerivative S d w - deriv primeCayley w * eulerSeries S d w
  rw [hd.deriv, he]
  simp only [poleLogDerivative, Function.comp_apply]
  field_simp [qnz, lnz] <;> ring

theorem PoleGerm.mellin (hp : PoleGerm S d B) (law : LocalLogLaw S d)
    (C : CayleyHolomorphicContinuation S) (he : SquareRootError (polarError S d B)) :
    MellinMatch (C.regularized d) (polarError S d B) :=
  mellinMatch_of_continuation C d (law.eulerCenter hp.outputs.1)
    (sampleCorrection_of_poles S d B hp.outputs.2 he)

end Secondgen.Admission.OddURH.WX06

end
