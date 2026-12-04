import XRegular.QFATestGraphDensity
import QFASafeH1Restart.NonlinearRestart
import MethbokeAddon.QuasiFeffermanA.PhysicalH1Divergence

/-! QFA3 Bottom-Up C01: compact solenoidal tests in the actual physical H¹
graph. This is an opt-in proof candidate, not an assertion of a compiler pass.
The heat route uses the existing fourth-moment density theorem; no unfinished
quadratic-weighted range module is imported. -/

namespace MethbokeAddon.QuasiFeffermanA.CompactTestDensity

open Set Filter MeasureTheory FourierTransform
open scoped FourierTransform ContDiff Topology
open QFA.Endpoints.Agmon (ComplexVector ComplexL2)
open QFA.Endpoints.Representation
open PhysicalH1Divergence H1Spectral

noncomputable section

/-- The actual smooth compact momentum test as a Schwartz field. -/
def qfaTestSchwartz (f : SpatialMomentumTest) : SchwartzMap Space Space :=
  f.compact_support.toSchwartzMap f.smooth

theorem qfaTestSchwartz_velocity (f : SpatialMomentumTest) :
    (qfaTestSchwartz f).toLp 2 volume = f.toSpatialL2 := by
  apply Lp.ext
  exact ((qfaTestSchwartz f).coeFn_toLp 2 volume).trans
    (f.smooth.continuous.memLp_of_hasCompactSupport (p := 2) f.compact_support).coeFn_toLp.symm

/-- Source calibration: pointwise compact divergence gives distributional
solenoidality of the very same L² velocity. -/
theorem qfaTestSchwartz_solenoidal (f : SpatialMomentumTest) :
    Solenoidal ((qfaTestSchwartz f).toLp 2 volume) := by
  let s := qfaTestSchwartz f
  let G := fun j => (LineDeriv.lineDerivOp (coordinateVector j) s).toLp 2 volume
  apply (spatialWeakGradient_solenoidal_iff_trace_eq_zero (schwartz_spatialWeakGradient s)).mpr
  apply Lp.ext
  have rep : ∀ᵐ x : Space ∂volume, ∀ j, G j x = (LineDeriv.lineDerivOp (coordinateVector j) s) x :=
    ae_all_iff.mpr fun j => (LineDeriv.lineDerivOp (coordinateVector j) s).coeFn_toLp 2 volume
  filter_upwards [spatialGradientTrace_ae G, rep, Lp.coeFn_zero Space 2 (volume : Measure Space)] with x he hg hz
  rw [he,hz]
  have div : ∑ j : Fin 3, (G j x) j = 0 := by
    simp only [hg,SchwartzMap.lineDerivOp_apply_eq_fderiv]
    exact f.solenoidal x
  rw [div,zero_smul]
  rfl

/-- Actual compact momentum tests embedded in the native graph. -/
def qfaTestH1 (f : SpatialMomentumTest) : PhysicalH1Sigma :=
  schwartzToPhysicalH1Sigma (qfaTestSchwartz f) (qfaTestSchwartz_solenoidal f)

theorem qfaTestH1_velocity (f : SpatialMomentumTest) :
    (qfaTestH1 f).val 0 = f.toSpatialL2 :=
  qfaTestSchwartz_velocity f

theorem qfaTestH1_gradient (f : SpatialMomentumTest) (j : Fin 3) :
    (qfaTestH1 f).val j.succ =
      (LineDeriv.lineDerivOp (coordinateVector j) (qfaTestSchwartz f)).toLp 2 volume := rfl

theorem qfaTestH1_gradient_ae (f : SpatialMomentumTest) (j : Fin 3) :
    (⇑((qfaTestH1 f).val j.succ)) =ᵐ[volume]
      (fun x : Space => fderiv ℝ f.value x (coordinateVector j)) := by
  rw [qfaTestH1_gradient]
  have h := (LineDeriv.lineDerivOp (coordinateVector j) (qfaTestSchwartz f)).coeFn_toLp 2 (volume : Measure Space)
  filter_upwards [h] with x hx
  rw [hx, SchwartzMap.lineDerivOp_apply_eq_fderiv] <;> rfl

/-- The fourth Fourier moment is supplied by the actual weak Hessian.
This reuses exactly the first-gradient Plancherel identity twice. -/
theorem qfa_fourthMoment_of_weakHessian {u : SpatialL2}
    {G : Fin 3 → SpatialL2} {H : Fin 3 → Fin 3 → SpatialL2}
    (hu : SpatialWeakGradient u G) (hg : ∀ j, SpatialWeakGradient (G j) (H j)) :
    Integrable (fun ξ : Space => ‖ξ‖^4 * ‖(𝓕 (complexifyL2 u) : ComplexL2) ξ‖^2) volume := by
  let F (z : SpatialL2) := (𝓕 (complexifyL2 z) : ComplexL2)
  let d (j : Fin 3) (ξ : Space) := (2 * Real.pi)^2 * ‖ξ‖^2 * ‖F (G j) ξ‖^2
  have hd (j : Fin 3) : Integrable (d j) volume := integrable_fourier_gradient (hg j)
  have he : (fun ξ : Space => ∑ j, d j ξ) =ᵐ[volume]
      (fun ξ => (2 * Real.pi)^4 * ‖ξ‖^4 * ‖F u ξ‖^2) := by
    filter_upwards [spatialWeakGradient_fourier_norm_ae hu] with ξ hξ
    change (∑ j, (2 * Real.pi)^2 * ‖ξ‖^2 * ‖F (G j) ξ‖^2) = _
    rw [← Finset.mul_sum]
    change (∑ j, ‖F (G j) ξ‖^2) = (2 * Real.pi)^2 * ‖ξ‖^2 * ‖F u ξ‖^2 at hξ
    rw [hξ]
    ring
  have hint := (integrable_finsetSum Finset.univ (fun j _ => hd j)).congr he
  have hpi : (2 * Real.pi)^4 ≠ 0 := by positivity
  have h := hint.const_mul ((2 * Real.pi)^4)⁻¹
  simpa only [← mul_assoc, inv_mul_cancel₀ hpi, one_mul, F] using h

/-- A graph with finite fourth moment lies in the H¹ closure of the actual
compact momentum tests. The H² convergence is used only at this static
density step, not for the moving-test limit. -/
theorem qfaTestH1_mem_closure_of_fourthMoment (d : PhysicalH1Sigma)
    (h4 : Integrable (fun ξ : Space => ‖ξ‖^4 *
      ‖(𝓕 (complexifyL2 (d.val 0)) : ComplexL2) ξ‖^2) volume) :
    d ∈ closure (range qfaTestH1) := by
  obtain ⟨H,z,f,_,hzf,hv,hD⟩ := compact_tests_fourth_moment
    (physicalH1Sigma_solenoidal d) (physicalH1Sigma_weakGradient d) h4
  have eq (n : ℕ) : z n = qfaTestSchwartz (f n) :=
    SchwartzMap.ext (congrFun (hzf n))
  have vel : Tendsto (fun n => (qfaTestH1 (f n)).val 0) atTop (𝓝 (d.val 0)) := by
    change Tendsto (fun n => (qfaTestSchwartz (f n)).toLp 2 volume) atTop (𝓝 (d.val 0))
    simpa only [eq] using hv
  have grad (j : Fin 3) : Tendsto (fun n => (qfaTestH1 (f n)).val j.succ)
      atTop (𝓝 (d.val j.succ)) := by
    simp only [qfaTestH1_gradient]
    simpa only [eq] using (hD j).1
  have packed : Tendsto (fun n => (qfaTestH1 (f n)).val) atTop (𝓝 d.val) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => SpatialL2)).continuousAt.tendsto.comp
    apply tendsto_pi_nhds.mpr
    intro k
    exact Fin.cases vel grad k
  apply mem_closure_of_tendsto (f := fun n => qfaTestH1 (f n)) (tendsto_subtype_rng.mpr packed)
  exact .of_forall fun n => ⟨f n, rfl⟩

/-- Positive-time heat of a native H¹ datum has a weak Hessian: apply
the existing L²-to-H¹ heat theorem to each of its original derivatives. -/
theorem qfaTestH1_heat_mem_closure {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (d : PhysicalH1Sigma) :
    wholeSpaceHeatH1Sigma hν.le ht.le d ∈ closure (range qfaTestH1) := by
  let w := wholeSpaceHeatH1Sigma hν.le ht.le d
  have hH (j : Fin 3) : ∃ H : Fin 3 → SpatialL2, SpatialWeakGradient (w.val j.succ) H := by
    obtain ⟨H,h,_⟩ := exists_spatialWeakGradient_realWholeSpaceHeat hν ht (d.val j.succ)
    exact ⟨H, by simpa only [w,wholeSpaceHeatH1Sigma,physicalH1SigmaOfWeakGradient_gradient] using h⟩
  choose H hH using hH
  exact qfaTestH1_mem_closure_of_fourthMoment w
    (qfa_fourthMoment_of_weakHessian (physicalH1Sigma_weakGradient w) hH)

/-- C01: no data smallness, mean-zero premise or periodic adapter. -/
theorem denseRange_qfaTestH1 : DenseRange qfaTestH1 := by
  intro d
  let V := fun t : ℝ => wholeSpaceHeatH1Sigma (ν := 1) (by norm_num) (le_max_right t 0) d
  have h0 : V 0 = d := by
    simpa only [V,max_self] using (wholeSpaceHeatH1Sigma_zero (ν := 1) (by norm_num) d)
  have hc : Continuous V := continuous_wholeSpaceHeatH1Sigma (ν := 1) (by norm_num) d
  have hlim : Tendsto V (𝓝[>] (0 : ℝ)) (𝓝 d) := by
    rw [← h0]
    exact (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply isClosed_closure.mem_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
  have ht' : 0 < t := ht
  simpa only [V,max_eq_left ht'.le] using
    qfaTestH1_heat_mem_closure (ν := 1) (by norm_num) ht' d

end
end MethbokeAddon.QuasiFeffermanA.CompactTestDensity
