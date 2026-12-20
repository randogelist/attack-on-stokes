import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Mellin

/-!
# WX-06. Separate the Euler, pole and sampling identities

The center identity involves only the original logarithmic derivatives
and the actual coefficients. No global continuation of the Euler series
is required here. The two correction functions must be analytic on the disk.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open LanglandsAssembly.GrandRHTaylorObstruction
open LanglandsAssembly.GrandRHPoleRegularization
open scoped Topology

variable {S : AutomorphicData}

def eulerSeries (S : AutomorphicData) (d : S.Datum) (w : ℂ) : ℂ :=
  LSeries (fun n => if 2 ≤ n then S.vonMangoldt d n else 0) (primeCayley w)

def EulerCenter (S : AutomorphicData) (d : S.Datum) : Prop :=
  cayleyLogDerivative S d =ᶠ[𝓝 (0 : ℂ)]
    fun w => poleLogDerivative S d w - deriv primeCayley w * eulerSeries S d w

/-- B is the common polar term pulled back by φ. The identities concern
the same B at the same center, with A and R separately holomorphic. -/
def SampleCorrection (S : AutomorphicData) (d : S.Datum) (M : ℕ → ℂ) : Prop :=
  ∃ A R B : ℂ → ℂ,
    AnalyticOnNhd ℂ A (Metric.ball 0 1) ∧ AnalyticOnNhd ℂ R (Metric.ball 0 1) ∧
    (poleLogDerivative S d =ᶠ[𝓝 (0 : ℂ)]
      fun w => deriv primeCayley w * (B w + A w)) ∧
    (eulerSeries S d =ᶠ[𝓝 (0 : ℂ)]
      fun w => B w + primeCayley w * (sampledMellin (centeredPrime S d M) w + R w))

theorem mellinMatch_of_continuation (C : CayleyHolomorphicContinuation S) (d : S.Datum)
    {M : ℕ → ℂ} (euler : EulerCenter S d) (corr : SampleCorrection S d M) :
    MellinMatch (C.regularized d) (centeredPrime S d M) := by
  obtain ⟨A, R, B, ha, hr, hp, hs⟩ := corr
  refine ⟨fun w => deriv primeCayley w * (A w - primeCayley w * R w), ?_, ?_⟩
  · intro w hw
    exact (analytic_cayley_disk.deriv w hw).mul
      ((ha w hw).sub ((analytic_cayley_disk w hw).mul (hr w hw)))
  have he := C.centerGerm d
  have hn := (C.analytic d 0 (by simp)).continuousAt.eventually_ne
    (C.centerNonzero d)
  unfold EulerCenter at euler
  filter_upwards [he.deriv, he, hn, euler, hp, hs] with w hder hval hne hlog hpw hsw
  have hl : deriv (C.regularized d) w / C.regularized d w =
      poleLogDerivative S d w - deriv primeCayley w * eulerSeries S d w := by
    change deriv (C.regularized d) w = deriv (cayleyRegularized S d) w at hder
    change C.regularized d w = cayleyRegularized S d w at hval
    rw [hder, hval]
    exact hlog
  rw [hpw, hsw] at hl
  simp only [Pi.mul_apply, mellinSlope, (div_eq_iff hne).mp hl]
  ring

/-- Retain the full-package entry point for the radius and energy route. -/
theorem mellinMatch_of_center (P : PrimeCayleyContinuationInputs S) (d : S.Datum)
    {M : ℕ → ℂ} (euler : EulerCenter S d) (corr : SampleCorrection S d M) :
    MellinMatch (P.continuation.regularized d) (centeredPrime S d M) :=
  mellinMatch_of_continuation P.continuation d euler corr

end Secondgen.Admission.OddURH.WX06

end
