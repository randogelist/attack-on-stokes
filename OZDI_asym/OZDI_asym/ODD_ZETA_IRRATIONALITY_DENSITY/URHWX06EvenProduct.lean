import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06EvenImage
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Literal

/-!
# WX-06. One even reading with an explicit pole model

Reflect the continued function. In the product equation the coefficients
of the Dirichlet series become twice their real parts. This does not
require any identification of a second datum.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open scoped Topology
open LanglandsAssembly.GrandRHTaylorObstruction
open scoped ComplexConjugate
open LanglandsAssembly.GrandRHPoleRegularization LanglandsAssembly.GrandRHPrimeTail

variable {E v : ℕ → ℂ} {F G : ℂ → ℂ}

private theorem product_series {w : ℂ} (hw : w ∈ Metric.ball (0:ℂ) 1)
    (hs : 2 < (primeCayley w).re) (hv : LSeriesSummable v (primeCayley w))
    (h0 : E 0 = 0) (hd : ∀ n : ℕ, E (n+1) - E n = v (n+1))
    (he : HalfBound (fun n => (E n).re)) :
    deriv primeCayley w * (G w - LSeries v (primeCayley w)) +
      conj (deriv primeCayley (conj w) * (G (conj w) - LSeries v (primeCayley (conj w)))) =
    deriv primeCayley w * (G w + reflected G w - abelTransform (twiceReal E) (primeCayley w)) := by
  have h := twiceReal_bound he
  have hz : twiceReal E 0 = 0 := by simp [twiceReal, h0]
  have hi (n : ℕ) : twiceReal E (n+1) - twiceReal E n = twiceReal v (n+1) := by
    unfold twiceReal
    rw [← hd n, map_sub]
    ring
  have ha := h.abel_summable hz (s := primeCayley w) (by linarith)
  rw [abelTransform_eq hz hi h hs (h.increment_summable hz hi hs) ha,
    twiceReal_LSeries hv, reflected_argument w, map_mul, reflected_cayley_deriv hw, map_sub,
    reflected]
  ring

theorem nonzero_of_real_increments
    (hf : AnalyticOnNhd ℂ F (Metric.ball 0 1)) (hf0 : F 0 ≠ 0)
    (hg : AnalyticOnNhd ℂ G (Metric.ball 0 1))
    (h0 : E 0 = 0) (hd : ∀ n : ℕ, E (n+1) - E n = v (n+1))
    (he : HalfBound (fun n => (E n).re))
    (germ : ∀ᶠ w : ℂ in 𝓝 0, LSeriesSummable v (primeCayley w) ∧
      deriv F w = F w * (deriv primeCayley w * (G w - LSeries v (primeCayley w)))) :
    ∀ w : ℂ, ‖w‖ < 1 → F w ≠ 0 := by
  let V := F * reflected F
  let D := fun w => deriv primeCayley w *
    (G w + reflected G w - abelTransform (twiceReal E) (primeCayley w))
  have hv : AnalyticOnNhd ℂ V (Metric.ball 0 1) := hf.mul (reflected_analytic hf)
  have hv0 : V 0 ≠ 0 := by simp [V, reflected, hf0]
  have hD : AnalyticOnNhd ℂ D (Metric.ball 0 1) := by
    intro w hw
    have hr := primeCayley_right (w := w)
      (by simpa only [Metric.mem_ball, dist_zero_right] using hw)
    have hz : twiceReal E 0 = 0 := by simp [twiceReal, h0]
    have ha := ((twiceReal_bound he).abel_analytic hz (primeCayley w) hr).comp
      (analytic_cayley_disk w hw)
    exact (analytic_cayley_disk.deriv w hw).mul
      (((hg w hw).add (reflected_analytic hg w hw)).sub ha)
  have hlocal : deriv V =ᶠ[𝓝 (0:ℂ)] V * D := by
    filter_upwards [germ, reflect_tendsto_zero.eventually germ,
      Metric.ball_mem_nhds (0:ℂ) one_pos, cayley_re_near_center] with w h hc hw hr
    have prod := reflected_product_ode hf hw h.2 hc.2
    rw [product_series (G := G) hw hr h.1 h0 hd he] at prod
    exact prod
  have ode := hv.deriv.eqOn_of_preconnected_of_eventuallyEq (hv.mul hD)
    (convex_ball (0:ℂ) (1:ℝ)).isPreconnected (show (0:ℂ) ∈ Metric.ball 0 1 by simp) hlocal
  intro w hw hz
  apply analyticODE_zeroFree V D 1 one_pos hv hD hv0 ode w
    (by simpa only [Metric.mem_ball, dist_zero_right] using hw)
  simp [V, hz]

variable {S : AutomorphicData} {d : S.Datum} {B : PoleList}

def InitialSeries (S : AutomorphicData) (d : S.Datum) : Prop :=
  ∀ᶠ w : ℂ in 𝓝 0, LSeriesSummable (primeRow S d) (primeCayley w)

theorem initialSeries_of_inputs (P : PrimeCayleyContinuationInputs S) (d : S.Datum) :
    InitialSeries S d := by
  let t : ℂ := ((5/4 : ℝ) : ℂ)
  have he : (fun n => ‖LSeries.term (primeRow S d) t n‖) = absolutePrimeWeight S d := by
    funext n
    by_cases hn : 2 ≤ n
    · have hne : n ≠ 0 := by omega
      simp only [LSeries.norm_term_eq, if_neg hne, primeRow, if_pos hn, absolutePrimeWeight,
        t, Complex.ofReal_re]
      rfl
    · simp [LSeries.norm_term_eq, primeRow, absolutePrimeWeight, hn]
  have ht : LSeriesSummable (primeRow S d) t := by
    unfold LSeriesSummable
    apply Summable.of_norm
    rw [he]
    exact P.absoluteMoment d
  unfold InitialSeries
  filter_upwards [cayley_re_near_center] with w hw
  apply ht.of_re_le_re
  simp only [t, Complex.ofReal_re]
  linarith

theorem PoleGerm.nonzero_of_even (hp : PoleGerm S d B) (law : LocalLogLaw S d)
    (C : CayleyHolomorphicContinuation S) (hi : InitialSeries S d)
    (test : EvenTest (polarError S d B)) :
    ∀ w : ℂ, ‖w‖ < 1 → C.regularized d w ≠ 0 := by
  obtain ⟨reg, A, ha, hpole⟩ := hp.outputs
  have euler := law.eulerCenter reg
  let G := fun w => A w - B.regular (primeCayley w)
  have hg : AnalyticOnNhd ℂ G (Metric.ball 0 1) := by
    intro w hw
    exact (ha w hw).sub ((B.regular_analytic _ (Set.mem_univ _)).comp
      (analytic_cayley_disk w hw))
  have hz := polarError_zero S d B
  refine nonzero_of_real_increments (C.analytic d) (C.centerNonzero d) hg hz
    (polarError_step S d B) (even_halfBound hz test) ?_
  have h := C.centerGerm d
  have hn := (C.analytic d 0 (by simp)).continuousAt.eventually_ne (C.centerNonzero d)
  unfold InitialSeries at hi
  unfold EulerCenter at euler
  filter_upwards [hi, h.deriv, h, hn, euler, hpole, cayley_re_near_center]
    with w hs hder hval hne hl hq hw
  obtain ⟨hb, hb'⟩ := B.row_series hw
  refine ⟨hs.sub hb, ?_⟩
  have he : deriv (C.regularized d) w / C.regularized d w =
      poleLogDerivative S d w - deriv primeCayley w * LSeries (primeRow S d) (primeCayley w) := by
    rw [hder, hval]
    exact hl
  rw [hq] at he
  rw [(div_eq_iff hne).mp he, LSeries_sub hs hb, hb']
  dsimp only [G]
  ring

end Secondgen.Admission.OddURH.WX06

end
