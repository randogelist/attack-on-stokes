import Spine.Bridges.QFAAdmissionPlanarBernstein
import Spine.Bridges.O3MomentumLocalization
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # O1/M2: separated Schwartz stream tests and physical time pairing

The time test is not a new weak path: multiply a scalar spatial stream
by a scalar time test, then apply the native spacetime stream map.
The tensor is proved Schwartz using both factors' decay and contraction
of the coordinate projections. Its spatial stream is exactly the product
of the time test with the spatial curl.

The fixed-test boundary estimate uses the original velocity at both
endpoints. Genuine local integrability of the spatial work is retained
as an explicit premise in the time integration lemma; it must be
discharged before claiming the native low-band estimate. This file
does not assert LowBandControl or an O1 work pass.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace AttackOnStokes.Bridges.QFAAdmissionPlanarTime

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace SchwartzMap LineDeriv Interval
open D3_QFB.EnergyPath WeakQFDimensional QFAAdmissionPlanarStream
open QFAAdmissionPlanarResidual

noncomputable section

/-- Precomposition by a contraction cannot increase the iterated
derivative norm beyond the corresponding derivative at its image. -/
private theorem derivative_comp_contraction
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : G →L[ℝ] E) (hL : ‖L‖ ≤ 1) (f : E → F)
    (hf : ContDiff ℝ ∞ f) (z : G) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (f ∘ L) z‖ ≤ ‖iteratedFDeriv ℝ n f (L z)‖ := by
  rw [L.iteratedFDeriv_comp_right hf z (by simp)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n f (L z)‖ * ∏ _i : Fin n, ‖L‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ n f (L z)‖ * 1 := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg L) hL
    _ = _ := mul_one _

/-- Product of a scalar temporal Schwartz function and a spatial
Schwartz function on the genuine product space, not a postulated
tensor realization. -/
def separated {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (eta : 𝓢(ℝ,ℝ)) (psi : 𝓢(Plane,F)) : 𝓢(Z,F) where
  toFun := fun z => eta z.1 • psi z.2
  smooth' := ((eta.smooth ⊤).comp contDiff_fst).smul
    ((psi.smooth ⊤).comp contDiff_snd)
  decay' k n := by
    let A (i : ℕ) := SchwartzMap.seminorm ℝ k i eta
    let A0 (i : ℕ) := SchwartzMap.seminorm ℝ 0 i eta
    let B (i : ℕ) := SchwartzMap.seminorm ℝ k i psi
    let B0 (i : ℕ) := SchwartzMap.seminorm ℝ 0 i psi
    refine ⟨∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
      (A i * B0 (n-i) + A0 i * B (n-i)), ?_⟩
    intro z
    let L := ContinuousLinearMap.fst ℝ ℝ Plane
    let P := ContinuousLinearMap.snd ℝ ℝ Plane
    have hL (i : ℕ) : ‖iteratedFDeriv ℝ i (fun q : Z => eta q.1) z‖ ≤
        ‖iteratedFDeriv ℝ i eta z.1‖ :=
      derivative_comp_contraction L (ContinuousLinearMap.norm_fst_le ℝ ℝ Plane)
        eta (eta.smooth ⊤) z i
    have hP (i : ℕ) : ‖iteratedFDeriv ℝ i (fun q : Z => psi q.2) z‖ ≤
        ‖iteratedFDeriv ℝ i psi z.2‖ :=
      derivative_comp_contraction P (ContinuousLinearMap.norm_snd_le ℝ ℝ Plane)
        psi (psi.smooth ⊤) z i
    have hprod := norm_iteratedFDeriv_smul_le
      ((eta.smooth ⊤).comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Z → ℝ)))
      ((psi.smooth ⊤).comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : Z → Plane)))
      z (n:=n) (by simp)
    have hpow : ‖z‖^k ≤ ‖z.1‖^k + ‖z.2‖^k := by
      change (max ‖z.1‖ ‖z.2‖)^k ≤ ‖z.1‖^k + ‖z.2‖^k
      rcases le_total ‖z.1‖ ‖z.2‖ with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) _)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _)
    calc
      _ ≤ ‖z‖^k * ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun q : Z => eta q.1) z‖ *
          ‖iteratedFDeriv ℝ (n-i) (fun q : Z => psi q.2) z‖ :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ ≤ ‖z‖^k * ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i eta z.1‖ * ‖iteratedFDeriv ℝ (n-i) psi z.2‖ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hL i) (by positivity))
          (hP (n-i)) (norm_nonneg _) (by positivity)
      _ = ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
          (‖z‖^k * (‖iteratedFDeriv ℝ i eta z.1‖ *
            ‖iteratedFDeriv ℝ (n-i) psi z.2‖)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          _ ≤ (‖z.1‖^k + ‖z.2‖^k) *
              (‖iteratedFDeriv ℝ i eta z.1‖ * ‖iteratedFDeriv ℝ (n-i) psi z.2‖) :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
          _ = (‖z.1‖^k * ‖iteratedFDeriv ℝ i eta z.1‖) *
                ‖iteratedFDeriv ℝ (n-i) psi z.2‖ +
              ‖iteratedFDeriv ℝ i eta z.1‖ *
                (‖z.2‖^k * ‖iteratedFDeriv ℝ (n-i) psi z.2‖) := by ring
          _ ≤ A i * B0 (n-i) + A0 i * B (n-i) := by
            exact add_le_add
              (mul_le_mul (SchwartzMap.le_seminorm ℝ k i eta z.1)
                (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ psi (n-i) z.2)
                (norm_nonneg _) (by positivity))
              (mul_le_mul (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ eta i z.1)
                (SchwartzMap.le_seminorm ℝ k (n-i) psi z.2)
                (by positivity) (by positivity))

@[simp]
theorem separated_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (eta : 𝓢(ℝ,ℝ)) (psi : 𝓢(Plane,F)) (t : ℝ) (x : Plane) :
    separated eta psi (t,x) = eta t • psi x := rfl

abbrev SpatialScalar := 𝓢(Plane,ℝ)
abbrev SpatialVector := 𝓢(Plane,Plane)

/-- Spatial scalar stream map, with exactly the same orientation as
the spacetime stream map. -/
def spatialStream : SpatialScalar →L[ℝ] SpatialVector :=
  (SchwartzMap.postcompCLM
    (ContinuousLinearMap.toSpanSingleton ℝ (e 0))).comp
      (lineDerivOpCLM ℝ SpatialScalar (e 1)) -
  (SchwartzMap.postcompCLM
    (ContinuousLinearMap.toSpanSingleton ℝ (e 1))).comp
      (lineDerivOpCLM ℝ SpatialScalar (e 0))

theorem spatialStream_apply (psi : SpatialScalar) (x : Plane) :
    spatialStream psi x = fderiv ℝ psi x (e 1) • e 0 -
      fderiv ℝ psi x (e 0) • e 1 := rfl

private theorem separated_spatial_derivative (eta : 𝓢(ℝ,ℝ))
    (psi : SpatialScalar) (t : ℝ) (x : Plane) (i : Fin 2) :
    fderiv ℝ (separated eta psi : Z → ℝ) (t,x) (spatial i) =
      eta t * fderiv ℝ psi x (e i) := by
  let L := ContinuousLinearMap.fst ℝ ℝ Plane
  let P := ContinuousLinearMap.snd ℝ ℝ Plane
  have ha := ((eta.hasFDerivAt t).comp (t,x) L.hasFDerivAt)
  have hb := ((psi.hasFDerivAt x).comp (t,x) P.hasFDerivAt)
  have hd := (ha.mul hb).fderiv
  change fderiv ℝ (fun z : Z => eta z.1 * psi z.2) (t,x) (spatial i) = _
  rw [hd]
  simp [L,P,spatial]

theorem stream_separated (eta : 𝓢(ℝ,ℝ)) (psi : SpatialScalar) :
    stream (separated eta psi) = separated eta (spatialStream psi) := by
  apply SchwartzMap.ext
  rintro ⟨t,x⟩
  rw [stream_apply, separated_spatial_derivative, separated_spatial_derivative,
    separated_apply, spatialStream_apply]
  simp only [smul_sub, mul_smul]

/-- Every separated Schwartz stream is a genuine test for the
already constructed native residual, including noncompact spatial streams. -/
theorem separated_momentum {ν : ℝ} {a : Field (euclidean 2)}
    (hν : 0 < ν) (p : LHPath (euclidean 2) ν a)
    (eta : 𝓢(ℝ,ℝ)) (psi : SpatialScalar) :
    nativeResidual p (separated eta (spatialStream psi)) = 0 := by
  rw [← stream_separated]
  exact nativeResidual_stream hν p (separated eta psi)

section Boundary

variable {ν : ℝ} {a : Field (euclidean 2)}

/-- Read the original physical velocity, not an arbitrarily chosen
a.e. time representative, in the fixed spatial test pairing. -/
def tracePairing (p : LHPath (euclidean 2) ν a) (phi : SpatialVector) (t : ℝ) : ℝ :=
  ⟪p.1 t, phi.toLp 2 (volume : Measure Plane)⟫_ℝ

theorem tracePairing_continuous (p : LHPath (euclidean 2) ν a)
    (phi : SpatialVector) :
    ContinuousOn (tracePairing p phi) (Ici (0:ℝ)) :=
  p.2.weakContinuous (phi.toLp 2 volume)

theorem tracePairing_raw (p : LHPath (euclidean 2) ν a)
    (phi : SpatialVector) {t : ℝ} (ht : 0 ≤ t) :
    tracePairing p phi t = ∫ x : Plane, ⟪p.2.raw t x,phi x⟫_ℝ := by
  unfold tracePairing
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [p.2.represents t ht, phi.coeFn_toLp 2 volume] with x hx hphi
  rw [hx,hphi]

/-- The actual fixed-test spatial work, with the original physical
gradient. Moving the derivative from the gradient onto the test is
a subsequent spatial integration-by-parts step. -/
def workDensity (p : LHPath (euclidean 2) ν a) (phi : SpatialVector)
    (t : ℝ) (x : Plane) : ℝ :=
  (∑ i : Fin 2, p.2.raw t x i *
    ⟪p.2.raw t x, dx (euclidean 2) phi i x⟫_ℝ) -
  ν * (∑ i : Fin 2, ⟪p.2.grad t i x, dx (euclidean 2) phi i x⟫_ℝ)

def fixedWork (p : LHPath (euclidean 2) ν a) (phi : SpatialVector) (t : ℝ) : ℝ :=
  ∫ x : Plane, workDensity p phi t x

/-- Literal expansion of the separated momentum integrand; no time
differentiability of the weak path is used. -/
private theorem separated_density (p : LHPath (euclidean 2) ν a)
    (eta : 𝓢(ℝ,ℝ)) (phi : SpatialVector) (t : ℝ) (x : Plane) :
    ⟪p.2.raw t x,deriv (fun s => separated eta phi (s,x)) t⟫_ℝ +
      (∑ i : Fin 2, p.2.raw t x i *
        ⟪p.2.raw t x,dx (euclidean 2) (fun y => separated eta phi (t,y)) i x⟫_ℝ) -
      ν*(∑ i : Fin 2, ⟪p.2.grad t i x,
        dx (euclidean 2) (fun y => separated eta phi (t,y)) i x⟫_ℝ) =
    deriv eta t * ⟪p.2.raw t x,phi x⟫_ℝ + eta t * workDensity p phi t x := by
  have ht : deriv (fun s => separated eta phi (s,x)) t = deriv eta t • phi x := by
    change deriv (fun s => eta s • phi x) t = _
    exact (eta.differentiableAt.hasDerivAt.smul_const (phi x)).deriv
  have hs (i : Fin 2) :
      dx (euclidean 2) (fun y => separated eta phi (t,y)) i x =
        eta t • dx (euclidean 2) phi i x := by
    unfold dx
    exact deriv_fun_const_smul_field _ _
  rw [ht]
  simp only [hs, real_inner_smul_right, workDensity]
  have hc : (∑ i : Fin 2, p.2.raw t x i *
      (eta t * ⟪p.2.raw t x,dx (euclidean 2) phi i x⟫_ℝ)) =
      eta t * ∑ i : Fin 2, p.2.raw t x i *
        ⟪p.2.raw t x,dx (euclidean 2) phi i x⟫_ℝ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hc, ← Finset.mul_sum]
  ring

/-- Isolate the exact weak time equation from separated momentum.
The two integrability premises concern the actual displayed
physical densities and not an assumed momentum or regularity result. -/
theorem stream_weak_time (hν : 0 < ν) (p : LHPath (euclidean 2) ν a)
    (psi : SpatialScalar) {T : ℝ} (hT : 0 < T)
    (spatialIntegrable : ∀ᵐ t ∂timeMeasure,
      Integrable (fun x : Plane => ⟪p.2.raw t x,spatialStream psi x⟫_ℝ) volume ∧
      Integrable (workDensity p (spatialStream psi) t) volume)
    (workIntegrable : IntegrableOn (fixedWork p (spatialStream psi)) (Icc 0 T)) :
    WeakTime.WeakDerivativeOn T (tracePairing p (spatialStream psi))
      (fixedWork p (spatialStream psi)) := by
  intro eta he
  let et := he.2.1.toSchwartzMap he.1
  let phi := spatialStream psi
  have hzero : eta 0 = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hz => (he.2.2 hz).1.false)
  have hm := separated_momentum hν p et psi
  unfold nativeResidual at hm
  have hi : (∫ x : Plane, ⟪a x,separated et phi (0,x)⟫_ℝ) = 0 := by
    change (∫ x : Plane, ⟪a x,eta 0 • phi x⟫_ℝ) = 0
    simp [hzero]
  change (∫ t ∂timeMeasure, ∫ x : Plane,
      ⟪p.2.raw t x,deriv (fun s => separated et phi (s,x)) t⟫_ℝ +
      (∑ i : Fin 2, p.2.raw t x i *
        ⟪p.2.raw t x,dx (euclidean 2) (fun y => separated et phi (t,y)) i x⟫_ℝ) -
      ν*(∑ i : Fin 2, ⟪p.2.grad t i x,
        dx (euclidean 2) (fun y => separated et phi (t,y)) i x⟫_ℝ)) +
        (∫ x : Plane, ⟪a x,separated et phi (0,x)⟫_ℝ) = 0 at hm
  rw [hi,add_zero] at hm
  let f (t : ℝ) := deriv eta t * tracePairing p phi t +
    eta t * fixedWork p phi t
  have eq : (∫ t ∂timeMeasure, ∫ x : Plane,
      ⟪p.2.raw t x,deriv (fun s => separated et phi (s,x)) t⟫_ℝ +
      (∑ i : Fin 2, p.2.raw t x i *
        ⟪p.2.raw t x,dx (euclidean 2) (fun y => separated et phi (t,y)) i x⟫_ℝ) -
      ν*(∑ i : Fin 2, ⟪p.2.grad t i x,
        dx (euclidean 2) (fun y => separated et phi (t,y)) i x⟫_ℝ)) =
      ∫ t ∂timeMeasure, f t := by
    apply integral_congr_ae
    filter_upwards [spatialIntegrable, ae_restrict_mem measurableSet_Ici] with t hs ht
    simp_rw [separated_density]
    rw [integral_add (hs.1.const_mul _) (hs.2.const_mul _),
      integral_const_mul, integral_const_mul]
    change deriv eta t * (∫ x : Plane, ⟪p.2.raw t x,phi x⟫_ℝ) +
      eta t * fixedWork p phi t = f t
    rw [← tracePairing_raw p phi ht]
    rfl
  rw [eq] at hm
  have restrict : (∫ t ∂timeMeasure, f t) = ∫ t in Icc (0:ℝ) T, f t := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici Icc_subset_Ici_self
    intro t ht
    have hn : t ∉ tsupport eta := fun hz => ht.2 (Ioo_subset_Icc_self (he.2.2 hz))
    have hz : eta t = 0 := image_eq_zero_of_notMem_tsupport hn
    have hd : deriv eta t = 0 :=
      notMem_support.mp (fun h => hn (support_deriv_subset h))
    simp [f,hz,hd]
  rw [restrict, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le] at hm
  have hp := ((tracePairing_continuous p phi).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le
  have hw := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr workIntegrable
  have h1 : IntervalIntegrable (fun t => deriv eta t * tracePairing p phi t) volume 0 T :=
    hp.continuousOn_mul (he.1.continuous_deriv (by simp)).continuousOn
  have h2 : IntervalIntegrable (fun t => eta t * fixedWork p phi t) volume 0 T :=
    hw.continuousOn_mul he.1.continuous.continuousOn
  dsimp only [f] at hm
  rw [intervalIntegral.integral_add h1 h2] at hm
  simpa only [smul_eq_mul] using hm

/-- The physical test pairing has an exact endpoint identity, by the
retained weak-time primitive theorem. All times refer to the original
velocity. -/
theorem stream_boundary (hν : 0 < ν) (p : LHPath (euclidean 2) ν a)
    (psi : SpatialScalar) {T : ℝ} (hT : 0 < T)
    (spatialIntegrable : ∀ᵐ t ∂timeMeasure,
      Integrable (fun x : Plane => ⟪p.2.raw t x,spatialStream psi x⟫_ℝ) volume ∧
      Integrable (workDensity p (spatialStream psi) t) volume)
    (workIntegrable : IntegrableOn (fixedWork p (spatialStream psi)) (Icc 0 T))
    {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ T) :
    (∫ q in Icc r t, fixedWork p (spatialStream psi) q) =
      tracePairing p (spatialStream psi) t - tracePairing p (spatialStream psi) r :=
  O3MomentumLocalization.boundary_pairing hT _ _
    ((tracePairing_continuous p _).mono Icc_subset_Ici_self)
    workIntegrable (stream_weak_time hν p psi hT spatialIntegrable workIntegrable)
    hr hrt ht

end Boundary

#check @separated
#check @stream_separated
#check @separated_momentum
#check @tracePairing_raw
#check @stream_weak_time
#check @stream_boundary

end
end AttackOnStokes.Bridges.QFAAdmissionPlanarTime
