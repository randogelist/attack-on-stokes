import WeakMomentum
import LocalizedDatum
import SingularClosure.CriticalPeriodicIBP
import SingularClosure.PeriodicSobolev

open SingularClosure ModifiedNSE MeasureTheory Filter
open scoped BigOperators ContDiff Topology

namespace D1Transfer.Vorticity

private noncomputable abbrev D (i : Fin 3) (f : Vec → ℝ) (x : Vec) :=
  fderiv ℝ f x (unitVector i)
private abbrev c (u : Field) (i : Fin 3) (x : Vec) := u x i
private noncomputable abbrev P (i : Fin 3) : Vec →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i

private theorem cs {u : Field} (h : ContDiff ℝ ∞ u) (i : Fin 3) : ContDiff ℝ ∞ (c u i) :=
  (P i).contDiff.comp h

private theorem ds {f : Vec → ℝ} (h : ContDiff ℝ ∞ f) (i : Fin 3) : ContDiff ℝ ∞ (D i f) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

private theorem dc {u : Field} (h : ContDiff ℝ ∞ u) (i j : Fin 3) :
    D i (c u j) = c (coordinateDerivative u i) j := by
  funext x
  exact congrArg (fun L : Vec →L[ℝ] ℝ => L (unitVector i))
    (((P j).hasFDerivAt.comp x (h.differentiable (by simp) x).hasFDerivAt).fderiv)

/-- Antisymmetric coordinate derivative, with indices in the order ∂ᵢuⱼ − ∂ⱼuᵢ. -/
noncomputable def component (u : Field) (i j : Fin 3) (x : Vec) : ℝ :=
  D i (c u j) x - D j (c u i) x

private theorem ws {u : Field} (h : ContDiff ℝ ∞ u) (i j : Fin 3) :
    ContDiff ℝ ∞ (component u i j) := (ds (cs h j) i).sub (ds (cs h i) j)

private theorem cubeInt {f : Vec → ℝ} (h : Continuous f) :
    IntegrableOn f unitCube volume := h.continuousOn.integrableOn_compact isCompact_unitCube

private theorem cubeIBP {f g : Vec → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (pf : SpatialPeriodic f) (pg : SpatialPeriodic g) (i : Fin 3) :
    (∫ x in unitCube, D i f x * g x) = -(∫ x in unitCube, f x * D i g x) := by
  have hp : SpatialPeriodic (fun x => f x * g x) := fun x j => congrArg₂ (· * ·) (pf x j) (pg x j)
  have he (x : Vec) : D i (fun x => f x * g x) x = D i f x * g x + f x * D i g x := by
    have H := congrArg (fun L : Vec →L[ℝ] ℝ => L (unitVector i))
      (((hf.differentiable (by simp) x).hasFDerivAt.mul (hg.differentiable (by simp) x).hasFDerivAt).fderiv)
    simpa [D, add_comm, mul_comm, Pi.mul_def] using H
  have hz := critical_integral_real_directionalDerivative_eq_zero _ (hf.mul hg) hp i
  change (∫ x in unitCube, D i (fun x => f x * g x) x) = 0 at hz
  simp_rw [he] at hz
  rw [integral_add (f := fun x => D i f x * g x) (g := fun x => f x * D i g x) (cubeInt ((ds hf i).continuous.mul hg.continuous))
    (cubeInt (hf.continuous.mul (ds hg i).continuous))] at hz
  linarith

/-- On the native three-torus the sum of the three vorticity component
energies is exactly the dissipation used by the local restart theorem. -/
theorem periodic_dissipation_eq_vorticity {u : Field} (hu : SmoothSigmaZero u) :
    physicalDissipation u = ∫ x in unitCube, (component u 0 1 x)^2 +
      (component u 0 2 x)^2 + (component u 1 2 x)^2 := by
  let d (i j : Fin 3) := D i (c u j)
  have sm (i j : Fin 3) : ContDiff ℝ ∞ (d i j) := ds (cs hu.smooth j) i
  have per (j : Fin 3) : SpatialPeriodic (c u j) := fun x k => congrArg (P j) (hu.periodic x k)
  have pd (i j : Fin 3) : SpatialPeriodic (d i j) := by
    change SpatialPeriodic (D i (c u j))
    rw [dc hu.smooth]
    exact fun x k => congrArg (P j) (coordinateDerivative_spatialPeriodic i u hu.periodic x k)
  let minor (i j : Fin 3) (x : Vec) := d i j x * d j i x - d j j x * d i i x
  have cm (i j : Fin 3) : Continuous (minor i j) :=
    ((sm i j).continuous.mul (sm j i).continuous).sub ((sm j j).continuous.mul (sm i i).continuous)
  have zm (i j : Fin 3) : (∫ x in unitCube, minor i j x) = 0 := by
    have h₁ := cubeIBP (cs hu.smooth j) (sm j i) (per j) (pd j i) i
    have h₂ := cubeIBP (cs hu.smooth j) (sm i i) (per j) (pd i i) j
    have he (x : Vec) : D i (d j i) x = D j (d i i) x := Localization.commD (cs hu.smooth i) i j x
    simp_rw [he] at h₁
    unfold minor
    rw [integral_sub (f := fun x => d i j x * d j i x) (g := fun x => d j j x * d i i x) (cubeInt ((sm i j).continuous.mul (sm j i).continuous))
      (cubeInt ((sm j j).continuous.mul (sm i i).continuous))]
    exact sub_eq_zero.mpr (h₁.trans h₂.symm)
  let W (x : Vec) := (component u 0 1 x)^2 + (component u 0 2 x)^2 + (component u 1 2 x)^2
  have cw : Continuous W := (((ws hu.smooth 0 1).continuous.pow 2).add
    ((ws hu.smooth 0 2).continuous.pow 2)).add ((ws hu.smooth 1 2).continuous.pow 2)
  have he (x : Vec) : gradientSquareDensity u x =
      W x + 2 * (minor 0 1 x + minor 0 2 x + minor 1 2 x) := by
    have hd := hu.divergence_free x
    change (∑ i : Fin 3, c (coordinateDerivative u i) i x) = 0 at hd
    change (∑ i : Fin 3, ∑ j : Fin 3, (c (coordinateDerivative u i) j x)^2) = _
    have proj (i j : Fin 3) : c (coordinateDerivative u i) j x = D i (c u j) x :=
      congrFun (dc hu.smooth i j).symm x
    simp only [proj, Fin.sum_univ_three] at hd ⊢
    dsimp only [W, component, minor, d]
    linear_combination (D 0 (c u 0) x + D 1 (c u 1) x + D 2 (c u 2) x) * hd
  change (∫ x in unitCube, gradientSquareDensity u x) = ∫ x in unitCube, W x
  simp_rw [he]
  have hsum := ((cm 0 1).add (cm 0 2)).add (cm 1 2)
  rw [integral_add (g := fun x => 2 * (minor 0 1 x + minor 0 2 x + minor 1 2 x)) (cubeInt cw) ((cubeInt hsum).const_mul 2), integral_const_mul,
    integral_add (f := fun x => minor 0 1 x + minor 0 2 x) (cubeInt ((cm 0 1).add (cm 0 2))) (cubeInt (cm 1 2)),
    integral_add (cubeInt (cm 0 1)) (cubeInt (cm 0 2)), zm, zm, zm]
  ring

#print axioms periodic_dissipation_eq_vorticity

/-- The compact solenoidal velocity test dual to one component of vorticity. -/
noncomputable def curlTest (f : Vec → ℝ) (i j : Fin 3) (x : Vec) : Vec :=
  D j f x • unitVector i - D i f x • unitVector j

theorem curlTest_admissible {f : Vec → ℝ} (hf : ContDiff ℝ ∞ f) (kf : HasCompactSupport f)
    (i j : Fin 3) : ContDiff ℝ ∞ (curlTest f i j) ∧ HasCompactSupport (curlTest f i j) ∧
      ∀ x, Euclidean.divergence (curlTest f i j) x = 0 := by
  refine ⟨((ds hf j).smul contDiff_const).sub ((ds hf i).smul contDiff_const), ?_, ?_⟩
  · have ks (a b : Fin 3) : HasCompactSupport (D a f • (fun _ : Vec => unitVector b)) :=
      (kf.fderiv_apply ℝ (unitVector a)).smul_right
    exact (ks j i).sub (ks i j)
  intro x
  have H := ((((ds hf j).differentiable (by simp) x).hasFDerivAt.smul_const (unitVector i)).sub
    (((ds hf i).differentiable (by simp) x).hasFDerivAt.smul_const (unitVector j))).fderiv
  change fderiv ℝ (curlTest f i j) x = _ at H
  change (∑ k : Fin 3, fderiv ℝ (curlTest f i j) x (unitVector k) k) = 0
  rw [H]
  simp only [sub_apply, ContinuousLinearMap.smulRight_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, unitVector, PiLp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib]
  have comm : D i (D j f) x = D j (D i f) x := Localization.commD hf i j x
  simpa [D, unitVector] using sub_eq_zero.mpr comm

/-- Testing velocity against curlTest gives the distributional vorticity integral. -/
theorem velocityPair_curlTest {u : Field} (hu : ContDiff ℝ ∞ u) {f : Vec → ℝ}
    (hf : ContDiff ℝ ∞ f) (kf : HasCompactSupport f) (i j : Fin 3) :
    WeakMomentum.velocityPair u (curlTest f i j) = ∫ x, component u i j x * f x := by
  have hh := curlTest_admissible hf kf i j
  have integrable (k : Fin 3) : Integrable (fun x => u x k * curlTest f i j x k) :=
    ((cs hu k).continuous.mul (cs hh.1 k).continuous).integrable_of_hasCompactSupport
      (hh.2.1.comp_left (g := P k) (map_zero _)).mul_left
  change (∑ k : Fin 3, ∫ x, u x k * curlTest f i j x k) = _
  rw [← integral_finsetSum _ (fun k _ => integrable k)]
  have he (x : Vec) : (∑ k : Fin 3, u x k * curlTest f i j x k) =
      u x i * D j f x - u x j * D i f x := by
    simp [curlTest, PiLp.sub_apply, PiLp.smul_apply, unitVector,
      mul_sub, mul_ite, Finset.sum_sub_distrib]
  simp_rw [he]
  have ibp (l k : Fin 3) : (∫ x, u x k * D l f x) = -(∫ x, D l (c u k) x * f x) := by
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (((ds (cs hu k) l).continuous.mul hf.continuous).integrable_of_hasCompactSupport kf.mul_left)
      (((cs hu k).continuous.mul (ds hf l).continuous).integrable_of_hasCompactSupport
        (kf.fderiv_apply ℝ _).mul_left)
      (((cs hu k).continuous.mul hf.continuous).integrable_of_hasCompactSupport kf.mul_left)
      (fun x _ => (cs hu k).differentiable (by simp) x) (fun x _ => hf.differentiable (by simp) x)
  have intD (l k : Fin 3) : Integrable (fun x => u x k * D l f x) :=
    ((cs hu k).continuous.mul (ds hf l).continuous).integrable_of_hasCompactSupport (kf.fderiv_apply ℝ _).mul_left
  have intF (l k : Fin 3) : Integrable (fun x => D l (c u k) x * f x) :=
    ((ds (cs hu k) l).continuous.mul hf.continuous).integrable_of_hasCompactSupport kf.mul_left
  simp only [component, sub_mul]
  rw [integral_sub (intD j i) (intD i j), integral_sub (intF i j) (intF j i), ibp, ibp]
  ring

#print axioms curlTest_admissible
#print axioms velocityPair_curlTest

private def fstAxis : Fin 3 → Fin 3 := ![0,0,1]
private def sndAxis : Fin 3 → Fin 3 := ![1,2,2]
private noncomputable abbrev vort (u : Field) (k : Fin 3) := component u (fstAxis k) (sndAxis k)
private noncomputable abbrev χ (x : Vec) : ℝ := unitCubeSobolevBump x

/-- Sum of the three cutoff-weighted local vorticity energies. -/
noncomputable def cutoffEnstrophy (v : Field) : ℝ :=
  ∑ k : Fin 3, ∫ x, χ x * (vort v k x)^2

/-- Three compact solenoidal tests adapted to the target periodic slice. -/
noncomputable def restartTest (u : Field) (k : Fin 3) : Field :=
  curlTest (fun x => χ x * vort u k x) (fstAxis k) (sndAxis k)

theorem restartTest_admissible {u : Field} (hu : ContDiff ℝ ∞ u) (k : Fin 3) :
    ContDiff ℝ ∞ (restartTest u k) ∧ HasCompactSupport (restartTest u k) ∧
    ∀ x, Euclidean.divergence (restartTest u k) x = 0 :=
  curlTest_admissible (unitCubeSobolevBump.contDiff.mul (ws hu _ _))
    unitCubeSobolevBump.hasCompactSupport.mul_right _ _

theorem restartTest_support (u : Field) (k : Fin 3) :
    tsupport (restartTest u k) ⊆ Metric.closedBall 0 3 := by
  let f (x : Vec) := χ x * vort u k x
  have sub : tsupport f ⊆ tsupport (unitCubeSobolevBump : Vec → ℝ) := tsupport_mul_subset_left
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra hn
  have hχ : x ∉ tsupport (unitCubeSobolevBump : Vec → ℝ) := by
    rwa [unitCubeSobolevBump.tsupport_eq]
  have hzero := fderiv_of_notMem_tsupport ℝ (fun h => hχ (sub h))
  apply hx
  change fderiv ℝ f x (unitVector (sndAxis k)) • unitVector (fstAxis k) -
    fderiv ℝ f x (unitVector (fstAxis k)) • unitVector (sndAxis k) = 0
  simp [hzero]

private theorem intEnergy {u : Field} (hu : ContDiff ℝ ∞ u) (k : Fin 3) :
    Integrable (fun x => χ x * (vort u k x)^2) :=
  (unitCubeSobolevBump.continuous.mul ((ws hu _ _).continuous.pow 2)).integrable_of_hasCompactSupport
    unitCubeSobolevBump.hasCompactSupport.mul_right

private theorem selfPair {u : Field} (hu : ContDiff ℝ ∞ u) (k : Fin 3) :
    WeakMomentum.velocityPair u (restartTest u k) = ∫ x, χ x * (vort u k x)^2 := by
  have H := velocityPair_curlTest hu (unitCubeSobolevBump.contDiff.mul (ws hu (fstAxis k) (sndAxis k)))
    unitCubeSobolevBump.hasCompactSupport.mul_right (fstAxis k) (sndAxis k)
  apply H.trans
  apply integral_congr_ae (Filter.Eventually.of_forall _)
  intro x
  change vort u k x * (χ x * vort u k x) = _
  ring

private theorem dissipation_le_cutoff {u : Field} (hu : SmoothSigmaZero u) :
    physicalDissipation u ≤ cutoffEnstrophy u := by
  let g (k : Fin 3) (x : Vec) := (vort u k x)^2
  have ig (k : Fin 3) : IntegrableOn (g k) unitCube volume := cubeInt ((ws hu.smooth _ _).continuous.pow 2)
  have he : physicalDissipation u = ∫ x in unitCube, ∑ k : Fin 3, g k x := by
    rw [periodic_dissipation_eq_vorticity hu]
    simp only [Fin.sum_univ_three]
    rfl
  rw [he, integral_finsetSum _ (fun k _ => ig k)]
  apply Finset.sum_le_sum
  intro k _
  calc
    _ = ∫ x in unitCube, χ x * g k x := by
      apply setIntegral_congr_fun isCompact_unitCube.measurableSet
      intro x hx
      simp only [χ, unitCubeSobolevBump_eq_one hx, one_mul]
    _ ≤ _ := setIntegral_le_integral (intEnergy hu.smooth k)
      (Filter.Eventually.of_forall (fun _ => mul_nonneg unitCubeSobolevBump.nonneg (sq_nonneg _)))

/-- A single smooth comparison slice bounds native dissipation with an
explicit signed error measured on three compact solenoidal velocity tests. -/
theorem dissipation_le_comparison_and_test_errors {u v : Field} (hu : SmoothSigmaZero u)
    (hv : ContDiff ℝ ∞ v) :
    physicalDissipation u ≤ cutoffEnstrophy v + 2 * ∑ k : Fin 3,
      (WeakMomentum.velocityPair u (restartTest u k) - WeakMomentum.velocityPair v (restartTest u k)) := by
  let E (w : Field) (k : Fin 3) := ∫ x, χ x * (vort w k x)^2
  have cross (k : Fin 3) : 2 * WeakMomentum.velocityPair v (restartTest u k) ≤ E u k + E v k := by
    let f (x : Vec) := χ x * vort u k x
    have hf : ContDiff ℝ ∞ f := unitCubeSobolevBump.contDiff.mul (ws hu.smooth _ _)
    have kf : HasCompactSupport f := unitCubeSobolevBump.hasCompactSupport.mul_right
    have H := velocityPair_curlTest hv hf kf (fstAxis k) (sndAxis k)
    change WeakMomentum.velocityPair v (restartTest u k) = ∫ x, vort v k x * f x at H
    rw [H, ← integral_const_mul]
    unfold E
    rw [← integral_add (intEnergy hu.smooth k) (intEnergy hv k)]
    apply integral_mono
    · exact (((ws hv _ _).continuous.mul hf.continuous).integrable_of_hasCompactSupport kf.mul_left).const_mul 2
    · exact (intEnergy hu.smooth k).add (intEnergy hv k)
    · intro x
      dsimp only [f]
      nlinarith only [mul_nonneg (unitCubeSobolevBump.nonneg (x := x)) (sq_nonneg (vort u k x - vort v k x))]
  apply (dissipation_le_cutoff hu).trans
  unfold cutoffEnstrophy
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  rw [selfPair hu.smooth]
  change E u k ≤ E v k + 2 * (E u k - _)
  linarith only [cross k]

#print axioms dissipation_le_comparison_and_test_errors

/-- A fixed global Euclidean solution has continuous cutoff enstrophy at
every positive time, including any finite endpoint of the periodic front. -/
theorem euclidean_cutoffEnstrophy_continuousOn {ν : ℝ} {a : Euclidean.Datum 3}
    {v : Euclidean.Velocity 3} {p : Euclidean.Pressure 3} (e : Euclidean.Evolution ν a v p ⊤) :
    ContinuousOn (fun s => cutoffEnstrophy (v s)) (Set.Ioi 0) := by
  let S := Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Vec)
  have so : IsOpen S := isOpen_Ioi.prod isOpen_univ
  let U (z : ℝ × Vec) := v z.1 z.2
  have sm : ContDiffOn ℝ ∞ U S := e.velocity_smooth.mono (fun _ hz => ⟨le_of_lt hz.1, ENNReal.ofReal_lt_top⟩)
  have sc (i j : Fin 3) : ContinuousOn (fun z : ℝ × Vec => D i (c (v z.1) j) z.2) S := by
    let F (z : ℝ × Vec) := U z j
    have sf : ContDiffOn ℝ ∞ F S := (P j).contDiff.comp_contDiffOn sm
    have hD : ContinuousOn (fun z => fderiv ℝ F z (0,unitVector i)) S :=
      (sf.continuousOn_fderiv_of_isOpen so (by simp)).clm_apply continuousOn_const
    apply hD.congr
    intro z hz
    have hd := ((sf.contDiffAt (so.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have line := (hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id z.2)
    exact congrArg (fun L : Vec →L[ℝ] ℝ => L (unitVector i)) (hd.comp z.2 line).fderiv
  have rate (k : Fin 3) : ContinuousOn (fun s => ∫ x, χ x * (vort (v s) k x)^2) (Set.Ioi 0) := by
    apply continuousOn_integral_of_compact_support unitCubeSobolevBump.hasCompactSupport
    · exact (unitCubeSobolevBump.continuous.comp continuous_snd).continuousOn.mul
        (((sc (fstAxis k) (sndAxis k)).sub (sc (sndAxis k) (fstAxis k))).pow 2)
    · intro s x _ hx
      simp only [χ, image_eq_zero_of_notMem_tsupport hx, zero_mul]
  simpa only [cutoffEnstrophy, Fin.sum_univ_three, Pi.add_def] using ((rate 0).add (rate 1)).add (rate 2)

#print axioms euclidean_cutoffEnstrophy_continuousOn
end D1Transfer.Vorticity
