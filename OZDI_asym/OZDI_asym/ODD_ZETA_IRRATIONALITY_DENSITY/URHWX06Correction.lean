import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Decomposition

/-!
# WX-06. Construct the sampling correction

The main term is fixed by the pole list. Only its local normalization
is needed here. There is no input concerning a global error transform.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open scoped Topology

variable {S : AutomorphicData}

/-- Equation (44.1), pulled back to the disk. -/
def PoleNormalization (S : AutomorphicData) (d : S.Datum) (B : PoleList) : Prop :=
  ∃ A : ℂ → ℂ, AnalyticOnNhd ℂ A (Metric.ball 0 1) ∧
    (poleLogDerivative S d =ᶠ[𝓝 (0 : ℂ)]
      fun w => deriv primeCayley w * (B.polar (primeCayley w) + A w))

theorem cayley_re_near_center : ∀ᶠ w : ℂ in 𝓝 0, 2 < (primeCayley w).re := by
  have hc := (analytic_cayley_disk 0 (by simp)).continuousAt
  have hr : 2 < (primeCayley 0).re := by norm_num [primeCayley]
  exact (Complex.continuous_re.continuousAt.comp hc).eventually (Ioi_mem_nhds hr)

theorem cayley_ne_on_disk {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    primeCayley w ≠ 0 := by
  have hr := primeCayley_right (w := w)
    (by simpa only [Metric.mem_ball, dist_zero_right] using hw)
  intro h
  rw [h, Complex.zero_re] at hr
  norm_num at hr

def discreteCorrection (E : ℕ → ℂ) (B : PoleList) (w : ℂ) : ℂ :=
  (abelTransform E (primeCayley w) + B.regular (primeCayley w)) /
    primeCayley w - sampledMellin E w

theorem SquareRootError.correction_analytic {E : ℕ → ℂ} (he : SquareRootError E)
    (h0 : E 0 = 0) (B : PoleList) :
    AnalyticOnNhd ℂ (discreteCorrection E B) (Metric.ball 0 1) := by
  intro w hw
  have hp := analytic_cayley_disk w hw
  have hr := primeCayley_right (w := w)
    (by simpa only [Metric.mem_ball, dist_zero_right] using hw)
  have ha := (he.abel_analytic h0 (primeCayley w) hr).comp hp
  have hb := (B.regular_analytic (primeCayley w) (Set.mem_univ _)).comp hp
  exact ((ha.add hb).div hp (cayley_ne_on_disk hw)).sub (he.analytic w hw)

theorem sampleCorrection_of_poles (S : AutomorphicData)
    (d : S.Datum) (B : PoleList) (hp : PoleNormalization S d B)
    (he : SquareRootError (polarError S d B)) : SampleCorrection S d B.mainTerm := by
  obtain ⟨A, ha, hpole⟩ := hp
  refine ⟨A, discreteCorrection (polarError S d B) B, fun w => B.polar (primeCayley w),
    ha, he.correction_analytic (polarError_zero S d B) B, hpole, ?_⟩
  filter_upwards [cayley_re_near_center, Metric.ball_mem_nhds (0:ℂ) one_pos] with w hw hd
  rw [eulerSeries_decomposition S d B he hw]
  unfold discreteCorrection polarError
  field_simp [cayley_ne_on_disk hd] <;> ring

theorem sparseEnergy_of_polarError (P : PrimeCayleyContinuationInputs S)
    (d : S.Datum) (B : PoleList) (euler : EulerCenter S d)
    (hp : PoleNormalization S d B) (he : SquareRootError (polarError S d B)) :
    SparseEnergy (finitePrimeLaguerre S d) :=
  sparseEnergy_of_squareRootError P d
    (mellinMatch_of_center P d euler (sampleCorrection_of_poles S d B hp he)) he

end Secondgen.Admission.OddURH.WX06

end
