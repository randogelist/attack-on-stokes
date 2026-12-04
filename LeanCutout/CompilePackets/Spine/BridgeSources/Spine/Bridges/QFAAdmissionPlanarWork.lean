import Spine.Bridges.QFAAdmissionPlanarTime

/-! # O1/M2: actual spatial integration by parts and fixed-band work

Extend the original compact-vector weak-gradient tests to Schwartz
vectors by the continuous L2 pairings and the retained compact-Schwartz
density theorem, in arbitrary finite dimension. In the plane this
moves viscosity onto the second spatial derivative of the test.

The raw kinetic budget bounds the quadratic convection. The actual
joint measurability of velocity and gradient gives measurability of
the original fixedWork. The resulting bounded work is genuinely
integrable on each finite time interval; these estimates discharge
both integrability premises of the preceding time-boundary bridge.

The band increment estimate applies to a spatial Schwartz stream
whose complexified Fourier spectrum has the prescribed support.
Identification of all low-band L2 directions by such streams is
the remaining duality obligation. No O1 closure or compilation
receipt is asserted by this source.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace AttackOnStokes.Bridges.QFAAdmissionPlanarWork

open MeasureTheory Set Filter FourierTransform
open scoped ENNReal Topology ContDiff InnerProductSpace SchwartzMap LineDeriv FourierTransform
open D3_QFB.EnergyPath WeakQFDimensional
open QFAAdmissionGradient QFAAdmissionPlanarStream QFAAdmissionPlanarResidual
open QFAAdmissionPlanarBernstein QFAAdmissionPlanarTime

noncomputable section

section Spatial

variable {d : ℕ}

abbrev SpatialTest (d : ℕ) := 𝓢(Vec d, Vec d)

/-- Literal spatial coordinate derivative as a continuous Schwartz map.
The target can also be the complexified vector space. -/
def dTest {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) : 𝓢(Vec d,F) →L[ℝ] 𝓢(Vec d,F) :=
  lineDerivOpCLM ℝ _ (EuclideanSpace.single i 1)

theorem dx_dTest {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (phi : 𝓢(Vec d,F)) (i : Fin d) (x : Vec d) :
    dx (euclidean d) phi i x = dTest i phi x := by
  let v : Vec d := EuclideanSpace.single i 1
  have hl : HasDerivAt (fun s : ℝ => x+s • v) v 0 := by
    have hc : HasDerivAt (fun _ : ℝ => x) 0 0 := hasDerivAt_const _ _
    simpa only [Pi.add_apply, zero_add, one_smul] using
      hc.add ((hasDerivAt_id' (0:ℝ)).smul_const v)
  have hd := (phi.hasFDerivAt (x+(0:ℝ) • v)).comp_hasDerivAt hl
  change deriv (fun s : ℝ => phi (x+s • v)) 0 = fderiv ℝ phi x v
  simpa only [zero_smul,add_zero,Function.comp_apply] using hd.deriv

private theorem field_pairing (u : Field (euclidean d)) (f : Vec d → Vec d)
    (hu : (fun x => u x) =ᵐ[volume] f) (phi : SpatialTest d) :
    ⟪u,phi.toLp 2 (volume : Measure (Vec d))⟫_ℝ =
      ∫ x : Vec d, ⟪f x,phi x⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu,phi.coeFn_toLp 2 volume] with x hx hp
  rw [hx,hp]

/-- Every actual physical weak gradient acts by integration by parts
on arbitrary vector Schwartz tests. Compact density is used only
after representing both pairings by continuous linear maps. -/
theorem weakGradient_schwartz
    (u : Field (euclidean d)) (v : Vec d → Vec d)
    (g : Fin d → Vec d → Vec d) (G : Fin d → Field (euclidean d))
    (hu : (fun x => u x) =ᵐ[volume] v)
    (hG : ∀ i, (fun x => G i x) =ᵐ[volume] g i)
    (hweak : weakGradient (euclidean d) v g)
    (i : Fin d) (phi : SpatialTest d) :
    (∫ x : Vec d, ⟪g i x,phi x⟫_ℝ) =
      -(∫ x : Vec d, ⟪v x,dTest i phi x⟫_ℝ) := by
  let L : SpatialTest d →L[ℝ] Field (euclidean d) :=
    SchwartzMap.toLpCLM ℝ (Vec d) 2 volume
  let A : SpatialTest d →L[ℝ] ℝ :=
    (innerSL ℝ (G i)).comp L + (innerSL ℝ u).comp (L.comp (dTest i))
  have eval (q : SpatialTest d) : A q =
      (∫ x : Vec d, ⟪g i x,q x⟫_ℝ) +
        (∫ x : Vec d, ⟪v x,dTest i q x⟫_ℝ) := by
    change ⟪G i,q.toLp 2 volume⟫_ℝ + ⟪u,(dTest i q).toLp 2 volume⟫_ℝ = _
    rw [field_pairing (G i) (g i) (hG i) q,
      field_pairing u v hu (dTest i q)]
  let C : Set (SpatialTest d) := {q | HasCompactSupport (q : Vec d → Vec d)}
  have hdense : Dense C := SchwartzMap.qfa_dense_hasCompactSupport
  have hclosed : IsClosed {q : SpatialTest d | A q = 0} :=
    isClosed_eq A.continuous continuous_const
  have sub : C ⊆ {q : SpatialTest d | A q = 0} := by
    intro q hq
    have htest : test (euclidean d) q := by
      refine ⟨hq, ?_⟩
      intro x
      change ContDiff ℝ ∞ (fun z : Vec d => q (x+z))
      exact (q.smooth ⊤).comp (contDiff_const.add contDiff_id)
    have h := hweak i q htest
    simp_rw [dx_dTest] at h
    change A q = 0
    rw [eval]
    linarith only [h]
  have hz : A phi = 0 := hclosed.closure_subset sub (hdense phi)
  rw [eval] at hz
  linarith only [hz]

/-- Ordinary Holder pairing with a Schwartz test; the real integral
is not a totalized value of a possibly nonintegrable function. -/
theorem spatial_pair_integrable (u : Vec d → Vec d)
    (hu : MemLp u 2 (volume : Measure (Vec d))) (phi : SpatialTest d) :
    Integrable (fun x : Vec d => ⟪u x,phi x⟫_ℝ) volume :=
  memLp_one_iff_integrable.mp
    ((innerSL ℝ (E:=Vec d)).memLp_of_bilin 1 hu (phi.memLp 2 volume))

/-- Coordinate derivatives commute with any real continuous linear
postcomposition, including the native complexification. -/
theorem dTest_postcomp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (phi : 𝓢(Vec d,E)) (i : Fin d) :
    (dTest i phi).postcompCLM L = dTest i (phi.postcompCLM L) := by
  apply SchwartzMap.ext
  intro x
  change L (fderiv ℝ phi x (EuclideanSpace.single i 1)) =
    fderiv ℝ (fun y : Vec d => L (phi y)) x (EuclideanSpace.single i 1)
  exact (congrArg (fun A : Vec d →L[ℝ] F => A (EuclideanSpace.single i 1))
    (L.hasFDerivAt.comp x (phi.hasFDerivAt x)).fderiv).symm

end Spatial

section Work

variable {ν : ℝ} {a : Field (euclidean 2)}

private theorem raw_mem (p : LHPath (euclidean 2) ν a) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (p.2.raw t) 2 (volume : Measure Plane) :=
  (memLp_congr_ae (p.2.represents t ht)).mp (Lp.memLp (p.1 t))

private theorem kinetic_norm (hν : 0 < ν) (p : LHPath (euclidean 2) ν a)
    {t : ℝ} (ht : 0 ≤ t) : ‖p.1 t‖ ≤ ‖a‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg a)
  have hn : 0 ≤ ∫ s in Icc (0:ℝ) t,dissip (euclidean 2) p.2.grad s :=
    integral_nonneg (fun _ => integral_nonneg (fun _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _))
  linarith only [p.2.energy t ht,mul_nonneg (show 0 ≤ 2*ν by positivity) hn]

def convDensity (p : LHPath (euclidean 2) ν a) (phi : SpatialVector)
    (i : Fin 2) (t : ℝ) (x : Plane) : ℝ :=
  p.2.raw t x i * ⟪p.2.raw t x,dTest i phi x⟫_ℝ

def convWork (p : LHPath (euclidean 2) ν a) (phi : SpatialVector)
    (i : Fin 2) (t : ℝ) : ℝ := ∫ x : Plane, convDensity p phi i t x

/-- At each physical time the quadratic contribution is integrable
and bounded by the initial kinetic energy times the test derivative. -/
theorem convection_at (hν : 0 < ν) (p : LHPath (euclidean 2) ν a)
    (phi : SpatialVector) (i : Fin 2) {t B : ℝ} (ht : 0 ≤ t)
    (hB : 0 ≤ B) (hb : ∀ x : Plane, ‖dTest i phi x‖ ≤ B) :
    Integrable (convDensity p phi i t) volume ∧
      ‖convWork p phi i t‖ ≤ B*‖a‖^2 := by
  have hu := raw_mem p ht
  have hi : AEStronglyMeasurable (fun x : Plane => p.2.raw t x i) volume :=
    (EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp_aestronglyMeasurable hu.1
  have hm : AEStronglyMeasurable (convDensity p phi i t) volume :=
    hi.mul (hu.1.inner (dTest i phi).continuous.aestronglyMeasurable)
  have bound (x : Plane) : ‖convDensity p phi i t x‖ ≤ B*‖p.2.raw t x‖^2 := by
    unfold convDensity
    rw [norm_mul]
    calc
      _ ≤ ‖p.2.raw t x i‖ * (‖p.2.raw t x‖ * ‖dTest i phi x‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
      _ ≤ ‖p.2.raw t x‖ * (‖p.2.raw t x‖ * B) :=
        mul_le_mul (PiLp.norm_apply_le (p.2.raw t x) i)
          (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _))
          (by positivity) (norm_nonneg _)
      _ = _ := by ring
  obtain ⟨hI,hE⟩ := raw_kinetic hν p ht
  have major := hI.const_mul B
  refine ⟨major.mono' hm (.of_forall bound), ?_⟩
  unfold convWork
  calc
    _ ≤ ∫ x : Plane, B*‖p.2.raw t x‖^2 :=
      norm_integral_le_of_norm_le major (.of_forall bound)
    _ = B*(∫ x : Plane, ‖p.2.raw t x‖^2) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hE hB

private theorem conv_integrable (hν : 0 < ν) (p : LHPath (euclidean 2) ν a)
    (phi : SpatialVector) (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (convDensity p phi i t) volume :=
  (convection_at hν p phi i ht
    (show 0 ≤ SchwartzMap.seminorm ℝ 0 0 (dTest i phi) by positivity)
    (SchwartzMap.norm_le_seminorm ℝ (dTest i phi))).1

/-- Actual spatial integrability at almost every physical time. -/
theorem fixed_spatial_integrable (hν : 0 < ν) (p : LHPath (euclidean 2) ν a)
    (phi : SpatialVector) :
    ∀ᵐ t ∂timeMeasure,
      Integrable (fun x : Plane => ⟪p.2.raw t x,phi x⟫_ℝ) volume ∧
      Integrable (workDensity p phi t) volume := by
  filter_upwards [p.2.gradient,ae_restrict_mem measurableSet_Ici] with t hg ht
  refine ⟨spatial_pair_integrable _ (raw_mem p ht) phi,?_⟩
  have hc (i : Fin 2) := conv_integrable hν p phi i ht
  have hi (i : Fin 2) := spatial_pair_integrable _ (hg.1 i) (dTest i phi)
  simp_rw [workDensity,dx_dTest]
  exact (integrable_finsetSum Finset.univ (fun i _ => hc i)).sub
    ((integrable_finsetSum Finset.univ (fun i _ => hi i)).const_mul ν)

/-- The same physical fixedWork now has an expression in the kinetic
field alone. In particular no pointwise upper bound on the weak
gradient is needed in the subsequent time estimate. -/
theorem work_formula (hν : 0 < ν) (p : LHPath (euclidean 2) ν a)
    (phi : SpatialVector) {t : ℝ} (ht : 0 ≤ t)
    (hg : ∀ i, MemLp (p.2.grad t i) 2 (volume : Measure Plane))
    (hw : weakGradient (euclidean 2) (p.2.raw t) (p.2.grad t)) :
    fixedWork p phi t =
      (∑ i : Fin 2, convWork p phi i t) +
        ν*(∑ i : Fin 2, tracePairing p (dTest i (dTest i phi)) t) := by
  let G : Fin 2 → Field (euclidean 2) := fun i => (hg i).toLp (p.2.grad t i)
  have hG (i : Fin 2) : (fun x => G i x) =ᵐ[volume] p.2.grad t i :=
    (hg i).coeFn_toLp
  have hpair (i : Fin 2) :
      (∫ x : Plane, ⟪p.2.grad t i x,dTest i phi x⟫_ℝ) =
        -(tracePairing p (dTest i (dTest i phi)) t) := by
    rw [tracePairing_raw p _ ht]
    exact weakGradient_schwartz (p.1 t) (p.2.raw t) (p.2.grad t)
      G (p.2.represents t ht) hG hw i (dTest i phi)
  have hc (i : Fin 2) := conv_integrable hν p phi i ht
  have hi (i : Fin 2) := spatial_pair_integrable _ (hg i) (dTest i phi)
  unfold fixedWork workDensity
  simp_rw [dx_dTest]
  change (∫ x : Plane, (∑ i : Fin 2, convDensity p phi i t x) -
    ν*(∑ i : Fin 2, ⟪p.2.grad t i x,dTest i phi x⟫_ℝ)) = _
  rw [integral_sub (integrable_finsetSum Finset.univ (fun i _ => hc i))
    ((integrable_finsetSum Finset.univ (fun i _ => hi i)).const_mul ν),
    integral_const_mul, integral_finsetSum Finset.univ (fun i _ => hc i),
    integral_finsetSum Finset.univ (fun i _ => hi i)]
  simp_rw [hpair,Finset.sum_neg_distrib]
  unfold convWork
  ring

/-- Quantitative fixed-test work bound after spatial integration by
parts. Both constants refer to actual derivatives of the same test. -/
theorem work_bound (hν : 0 < ν) (p : LHPath (euclidean 2) ν a)
    (phi : SpatialVector) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hfirst : ∀ (i : Fin 2) (x : Plane), ‖dTest i phi x‖ ≤ B)
    (hsecond : ∀ i : Fin 2, ‖(dTest i (dTest i phi)).toLp 2 volume‖ ≤ C) :
    ∀ᵐ t ∂timeMeasure, ‖fixedWork p phi t‖ ≤
      2*(B*‖a‖^2 + ν*‖a‖*C) := by
  filter_upwards [p.2.gradient,ae_restrict_mem measurableSet_Ici] with t hg ht
  rw [work_formula hν p phi ht hg.1 hg.2]
  have hcv (i : Fin 2) : ‖convWork p phi i t‖ ≤ B*‖a‖^2 :=
    (convection_at hν p phi i ht hB (hfirst i)).2
  have hp (i : Fin 2) : ‖tracePairing p (dTest i (dTest i phi)) t‖ ≤ ‖a‖*C := by
    unfold tracePairing
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (kinetic_norm hν p ht) (hsecond i) (norm_nonneg _) (norm_nonneg _))
  have hsum : ‖∑ i : Fin 2, convWork p phi i t‖ ≤ 2*(B*‖a‖^2) :=
    (norm_sum_le _ _).trans (by
      calc
        _ ≤ ∑ _i : Fin 2, B*‖a‖^2 := Finset.sum_le_sum fun i _ => hcv i
        _ = _ := by simp [Fin.sum_univ_two]; ring)
  have hsum' : ‖∑ i : Fin 2, tracePairing p (dTest i (dTest i phi)) t‖ ≤ 2*(‖a‖*C) :=
    (norm_sum_le _ _).trans (by
      calc
        _ ≤ ∑ _i : Fin 2, ‖a‖*C := Finset.sum_le_sum fun i _ => hp i
        _ = _ := by simp [Fin.sum_univ_two]; ring)
  calc
    _ ≤ ‖∑ i : Fin 2, convWork p phi i t‖ +
      ‖ν*(∑ i : Fin 2, tracePairing p (dTest i (dTest i phi)) t)‖ :=
      norm_add_le _ _
    _ ≤ 2*(B*‖a‖^2) + ν*(2*(‖a‖*C)) := by
      rw [norm_mul,Real.norm_of_nonneg hν.le]
      exact add_le_add hsum (mul_le_mul_of_nonneg_left hsum' hν.le)
    _ = _ := by ring

/-- Genuine joint measurability of the original work integrand.
The a.e. time gradient is never replaced by a chosen smooth field. -/
theorem work_measurable (p : LHPath (euclidean 2) ν a) (phi : SpatialVector) :
    AEStronglyMeasurable (fun z : Z => workDensity p phi z.1 z.2) jointMeasure := by
  have hu : AEStronglyMeasurable (fun z : Z => p.2.raw z.1 z.2) jointMeasure :=
    p.2.measurableRaw
  have hphi (i : Fin 2) : AEStronglyMeasurable (fun z : Z => dTest i phi z.2) jointMeasure :=
    ((dTest i phi).continuous.comp continuous_snd).aestronglyMeasurable
  have hc (i : Fin 2) : AEStronglyMeasurable (fun z : Z => convDensity p phi i z.1 z.2) jointMeasure :=
    ((EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp_aestronglyMeasurable hu).mul
      (hu.inner (hphi i))
  have hg (i : Fin 2) : AEStronglyMeasurable
      (fun z : Z => ⟪p.2.grad z.1 i z.2,dTest i phi z.2⟫_ℝ) jointMeasure :=
    (p.2.measurableGrad i).inner (hphi i)
  simp only [workDensity,dx_dTest,Fin.sum_univ_two]
  exact ((hc 0).add (hc 1)).sub (aestronglyMeasurable_const.mul ((hg 0).add (hg 1)))

/-- All finite-window work integrability follows from the actual
energy witness and the fixed Schwartz test, without a new premise. -/
theorem fixedWork_integrable (hν : 0 < ν) (p : LHPath (euclidean 2) ν a)
    (phi : SpatialVector) (T : ℝ) :
    IntegrableOn (fixedWork p phi) (Icc 0 T) := by
  let B : ℝ := ∑ i : Fin 2, SchwartzMap.seminorm ℝ 0 0 (dTest i phi)
  let C : ℝ := ∑ i : Fin 2, ‖(dTest i (dTest i phi)).toLp 2 volume‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => by positivity
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hb (i : Fin 2) (x : Plane) : ‖dTest i phi x‖ ≤ B :=
    (SchwartzMap.norm_le_seminorm ℝ (dTest i phi) x).trans
      (Finset.single_le_sum (fun j _ => show 0 ≤ SchwartzMap.seminorm ℝ 0 0 (dTest j phi) by positivity)
        (Finset.mem_univ i))
  have hc (i : Fin 2) : ‖(dTest i (dTest i phi)).toLp 2 volume‖ ≤ C :=
    Finset.single_le_sum (fun j _ => norm_nonneg ((dTest j (dTest j phi)).toLp 2 volume))
      (Finset.mem_univ i)
  have hm : AEStronglyMeasurable (fixedWork p phi) timeMeasure :=
    (work_measurable p phi).integral_prod_right'
  have sub : volume.restrict (Icc (0:ℝ) T) ≤ timeMeasure :=
    Measure.restrict_mono Icc_subset_Ici_self le_rfl
  let K := 2*(B*‖a‖^2+ν*‖a‖*C)
  have hi : IntegrableOn (fun _ : ℝ => K) (Icc 0 T) :=
    integrableOn_const (by simp)
  exact hi.mono' (hm.mono_measure sub)
    ((work_bound hν p phi hB hC hb hc).filter_mono (ae_mono sub))

/-- No remaining spatial or time-integrability premise on the fixed
Schwartz stream. This is the exact native time-boundary identity. -/
theorem native_stream_boundary (hν : 0 < ν) (p : LHPath (euclidean 2) ν a)
    (psi : SpatialScalar) {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    (∫ q in Icc r t, fixedWork p (spatialStream psi) q) =
      tracePairing p (spatialStream psi) t - tracePairing p (spatialStream psi) r := by
  have ht : 0 < t+1 := by linarith
  exact stream_boundary hν p psi ht
    (fixed_spatial_integrable hν p _)
    (fixedWork_integrable hν p _ (t+1)) hr hrt (by linarith)

/-- Uniform Lipschitz increment for fixed spatial stream tests, with
constants controlled by first and second test derivatives. -/
theorem native_stream_increment (hν : 0 < ν) (p : LHPath (euclidean 2) ν a)
    (psi : SpatialScalar) {B C r t : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hfirst : ∀ (i : Fin 2) (x : Plane), ‖dTest i (spatialStream psi) x‖ ≤ B)
    (hsecond : ∀ i : Fin 2,
      ‖(dTest i (dTest i (spatialStream psi))).toLp 2 volume‖ ≤ C)
    (hr : 0 ≤ r) (hrt : r ≤ t) :
    ‖tracePairing p (spatialStream psi) t - tracePairing p (spatialStream psi) r‖ ≤
      (t-r)*(2*(B*‖a‖^2+ν*‖a‖*C)) := by
  let K := 2*(B*‖a‖^2+ν*‖a‖*C)
  have sub : volume.restrict (Icc r t) ≤ timeMeasure :=
    Measure.restrict_mono (fun _ hx => hr.trans hx.1) le_rfl
  have hi : IntegrableOn (fun _ : ℝ => K) (Icc r t) :=
    integrableOn_const (by simp)
  rw [← native_stream_boundary hν p psi hr hrt]
  calc
    _ ≤ ∫ _q in Icc r t, K := norm_integral_le_of_norm_le hi
      ((work_bound hν p _ hB hC hfirst hsecond).filter_mono (ae_mono sub))
    _ = _ := by
      rw [setIntegral_const,Measure.real_def,Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hrt),smul_eq_mul]

end Work

/-- Exact L2 norm of a complexified real Schwartz test. -/
theorem complexified_test_norm (phi : SpatialVector) :
    ‖(phi.postcompCLM (complexify 2)).toLp 2 (volume : Measure Plane)‖ =
      ‖phi.toLp 2 (volume : Measure Plane)‖ := by
  apply le_antisymm
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(phi.postcompCLM (complexify 2)).coeFn_toLp 2 volume,
      phi.coeFn_toLp 2 volume] with x hx hy
    rw [hx,hy]
    exact (complexify_norm (phi x)).le
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(phi.postcompCLM (complexify 2)).coeFn_toLp 2 volume,
      phi.coeFn_toLp 2 volume] with x hx hy
    rw [hx,hy]
    exact (complexify_norm (phi x)).ge

/-- The actual native planar momentum increment has the R^2 factor.
The stream realization is an explicit test-class condition, not a
regularity assumption on the velocity. The remaining step is to
prove that these test directions norm the exact physical Fourier band. -/
theorem band_stream_increment {ν : ℝ} {a : Field (euclidean 2)}
    (hν : 0 < ν) (p : LHPath (euclidean 2) ν a)
    (psi : SpatialScalar) (f : SpectrumTest) {R r t : ℝ} (hR : 0 ≤ R)
    (hf : BandSupported R f)
    (realization : (spatialStream psi).postcompCLM (complexify 2) = (𝓕⁻ f : SpectrumTest))
    (hr : 0 ≤ r) (hrt : r ≤ t) :
    ‖tracePairing p (spatialStream psi) t - tracePairing p (spatialStream psi) r‖ ≤
      (t-r)*R^2*(2*(Real.sqrt Real.pi/(2*Real.pi)*‖a‖^2+ν*‖a‖))*
        ‖f.toLp 2 (volume : Measure Plane)‖ := by
  let B := (Real.sqrt Real.pi/(2*Real.pi))*R^2*‖f.toLp 2 volume‖
  let C := R^2*‖f.toLp 2 volume‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hfirst (i : Fin 2) (x : Plane) : ‖dTest i (spatialStream psi) x‖ ≤ B := by
    rw [← complexify_norm (dTest i (spatialStream psi) x)]
    change ‖((dTest i (spatialStream psi)).postcompCLM (complexify 2)) x‖ ≤ B
    rw [dTest_postcomp,realization]
    exact bernstein_first f hR hf i x
  have hsecond (i : Fin 2) : ‖(dTest i (dTest i (spatialStream psi))).toLp 2 volume‖ ≤ C := by
    rw [← complexified_test_norm (dTest i (dTest i (spatialStream psi))),
      dTest_postcomp,dTest_postcomp,realization]
    exact bernstein_second f hR hf i i
  calc
    _ ≤ (t-r)*(2*(B*‖a‖^2+ν*‖a‖*C)) :=
      native_stream_increment hν p psi hB hC hfirst hsecond hr hrt
    _ = _ := by dsimp [B,C]; ring

#check @weakGradient_schwartz
#check @fixed_spatial_integrable
#check @work_formula
#check @fixedWork_integrable
#check @native_stream_boundary
#check @native_stream_increment
#check @band_stream_increment

end
end AttackOnStokes.Bridges.QFAAdmissionPlanarWork
