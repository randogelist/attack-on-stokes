import MMSMPhysical.LocalNative.Deterministic.PW.Spine.Competitors

/-!
Whole-space energy jets from the original field moments. The argument
precedes the transverse lift. It only uses the unrestricted L² Fourier
transform, pointwise inversion and the directional multiplier.
-/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace FourierTransform Real
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.LocalNative.Deterministic.PW
variable {d : ℕ}

namespace JetAnalysis
open AttackOnStokes.Bridges.EuclideanSobolev
open Competitors

theorem orders {v : Euclidean.Field d} (hv : RegularSlice v) :
    AllOrders (fourierField (Angular.input v hv.finite)) := by
  intro m i
  let F := fourierField (Angular.input v hv.finite) i
  have hw : Measurable (fun k : Space d => weight k ^ ((m : ℝ) / 2)) := by
    unfold weight
    fun_prop
  have hm : Measurable (level (m : ℝ) F) :=
    hw.smul (Lp.stronglyMeasurable F).measurable
  apply ((weighted_mem hv (2*m)).comp_measurePreserving
    (Cycles.toAngular d)).norm.mono' hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro k
  let q := (2 * π) • k
  have he : AngularMoment.raw v hv.finite q i = F k := by
    change F ((2 * π)⁻¹ • ((2 * π) • k)) = _
    rw [inv_smul_smul₀ (by positivity : 2 * π ≠ 0)]
  change ‖level (m : ℝ) F k‖ ≤ ‖weightedRaw v hv.finite (2*m) q‖
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have hwq : (angular d).bessel q ^ (2*m) = weight k ^ m := by
    rw [pow_mul, show (angular d).bessel q ^ 2 = weight k from Cycles.bessel_sq k]
  rw [level_norm, weightedRaw, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (pow_nonneg ((angular d).bessel_pos q).le _), hwq, ← he]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (PiLp.norm_apply_le (AngularMoment.raw v hv.finite q) i) 2)
    (pow_nonneg ((norm_nonneg _).trans (norm_le_weight k)) _)

structure Moments (f : Space d → ℂ) : Prop where
  meas : Measurable f
  absolute : ∀ n : ℕ, Integrable (fun k => ‖k‖ ^ n * ‖f k‖)
  square : ∀ n : ℕ, MemLp (fun k => ‖k‖ ^ n * ‖f k‖) 2 volume

theorem spectrum_moments (b : Spectrum d) (i : Fin d) : Moments (b.val i) := by
  refine ⟨(Lp.stronglyMeasurable (b.val i)).measurable, moment_integrable b i, ?_⟩
  intro n
  have hm : Measurable (fun k : Space d => ‖k‖ ^ n * ‖b.val i k‖) :=
    (measurable_id.norm.pow_const n).mul (Lp.stronglyMeasurable (b.val i)).measurable.norm
  apply (b.orders (2*n) i).norm.mono' hm.aestronglyMeasurable
  filter_upwards with k
  change ‖‖k‖ ^ n * ‖b.val i k‖‖ ≤ ‖level (↑(2*n : ℕ)) (b.val i) k‖
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg k) n) (norm_nonneg _))]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [level_norm, mul_pow, ← pow_mul, mul_comm n 2]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_weight k) _) (sq_nonneg _)

theorem transform_moments {v : Euclidean.Field d} (hv : RegularSlice v) (i : Fin d) :
    Moments (fourierField (Angular.input v hv.finite) i) :=
  spectrum_moments ⟨_, orders hv⟩ i

variable {f : Space d → ℂ}

theorem Moments.integrable (h : Moments f) : Integrable f := by
  apply (integrable_norm_iff h.meas.aestronglyMeasurable).mp
  simpa only [pow_zero, one_mul] using h.absolute 0

theorem Moments.two (h : Moments f) : MemLp f 2 volume := by
  apply (h.square 0).mono' h.meas.aestronglyMeasurable
  exact .of_forall fun k => by simp

theorem Moments.step (h : Moments f) (a : Space d) :
    Moments (PressureSpatial.symbol a f) := by
  let B := ‖a‖ * ‖2 * π‖
  have hs : Continuous (fun k : Space d =>
      (inner ℝ a ((2 * π) • k) : ℂ) * Complex.I) := by fun_prop
  have hm : Measurable (PressureSpatial.symbol a f) := hs.measurable.mul h.meas
  have hm' (n : ℕ) : Measurable (fun k : Space d =>
      ‖k‖ ^ n * ‖PressureSpatial.symbol a f k‖) := (measurable_id.norm.pow_const n).mul hm.norm
  have hb (n : ℕ) (k : Space d) :
      ‖‖k‖ ^ n * ‖PressureSpatial.symbol a f k‖‖ ≤ B * (‖k‖ ^ (n+1) * ‖f k‖) := by
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg k) n) (norm_nonneg _)),
      PressureSpatial.symbol, norm_mul, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real]
    have hi := norm_inner_le_norm (𝕜 := ℝ) a ((2 * π) • k)
    rw [norm_smul] at hi
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi (norm_nonneg (f k)))
      (pow_nonneg (norm_nonneg k) n)).trans_eq ?_
    unfold B
    rw [pow_succ]
    ring
  refine ⟨hm, fun n => ((h.absolute (n+1)).const_mul B).mono'
    (hm' n).aestronglyMeasurable (.of_forall (hb n)), ?_⟩
  intro n
  let L := B • ContinuousLinearMap.id ℝ ℝ
  apply (L.comp_memLp' (h.square (n+1))).mono' (hm' n).aestronglyMeasurable
  exact .of_forall (hb n)

theorem Moments.bound (h : Moments f) : MemLp (𝓕⁻ f) ∞ volume := by
  apply memLp_top_of_bound (PressureSpatial.inverse_smooth h.absolute).continuous.aestronglyMeasurable
    (∫ k, ‖f k‖)
  filter_upwards with x
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_eq]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp_rw [Circle.norm_smul]

def Decoded (v : Euclidean.Field d) : Prop :=
  ∀ i, ∃ f : Space d → ℂ, Moments f ∧ (fun x => v x i) = fun x => (𝓕⁻ f x).re

theorem decoded {v : Euclidean.Field d} (hv : RegularSlice v) : Decoded v := by
  let b : Spectrum d := ⟨fourierField (Angular.input v hv.finite), orders hv⟩
  intro i
  refine ⟨b.val i, spectrum_moments b i, ?_⟩
  have he : inverseField b.val i = Angular.input v hv.finite i :=
    fourierInv_fourier_eq (Angular.input v hv.finite i)
  have hi := inverse_integral_ae b i
  rw [he] at hi
  have hL : Continuous (fun x => v x i) :=
    (EuclideanSpace.proj i : Space d →L[ℝ] ℝ).continuous.comp hv.smooth.continuous
  have hae : (fun x : Space d => v x i) =ᵐ[volume]
      (fun x => (𝓕⁻ (b.val i : Space d → ℂ) x).re) := by
    filter_upwards [hi, (hv.finite i).coeFn_toLp] with x hx hx'
    exact congrArg Complex.re (hx'.symm.trans hx)
  exact Measure.eq_of_ae_eq hae hL
    (Complex.reCLM.continuous.comp
      (AttackOnStokes.Bridges.EuclideanSobolev.inverse_smooth b i).continuous)

variable {v : Euclidean.Field d}

theorem Decoded.smooth (h : Decoded v) : ContDiff ℝ ∞ v := by
  apply (contDiff_piLp 2).2
  intro i
  obtain ⟨g,hg,e⟩ := h i
  change ContDiff ℝ ∞ (fun x => v x i)
  rw [e]
  exact Complex.reCLM.contDiff.comp (PressureSpatial.inverse_smooth hg.absolute)

theorem Decoded.deriv (h : Decoded v) (i : Fin d) :
    Decoded (Euclidean.spatialDerivative v i) := by
  intro j
  obtain ⟨g,hg,e⟩ := h j
  let a := Euclidean.basis i
  refine ⟨PressureSpatial.symbol a g, hg.step a, ?_⟩
  funext x
  let L : Space d →L[ℝ] ℝ := EuclideanSpace.proj j
  have hl := L.hasFDerivAt.comp x ((h.smooth.differentiable (by simp) x).hasFDerivAt)
  have hr := Complex.reCLM.hasFDerivAt.comp x
    (((PressureSpatial.inverse_smooth hg.absolute).differentiable (by simp) x).hasFDerivAt)
  have eL := congrArg (fun A : Space d →L[ℝ] ℝ => A a) hl.fderiv
  have eR := congrArg (fun A : Space d →L[ℝ] ℝ => A a) hr.fderiv
  change fderiv ℝ (fun y => v y j) x a = Euclidean.spatialDerivative v i x j at eL
  change fderiv ℝ (fun y => (𝓕⁻ g y).re) x a = (fderiv ℝ (𝓕⁻ g) x a).re at eR
  have h1 : Integrable (fun k => ‖k‖ * ‖g k‖) := by simpa only [pow_one] using hg.absolute 1
  rw [e] at eL
  rw [Solenoidal.directional hg.integrable h1 x a] at eR
  exact eL.symm.trans eR

private theorem component_mem {p : ℝ≥0∞}
    (h : ∀ i : Fin d, MemLp (fun x => v x i) p volume) : MemLp v p volume := by
  let u (i : Fin d) (x : Space d) := v x i • Euclidean.basis i
  have hu (i : Fin d) : MemLp (u i) p volume :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (Euclidean.basis i)).comp_memLp' (h i)
  apply (memLp_finsetSum (f := u) Finset.univ (fun i _ => hu i)).ae_eq
  exact .of_forall fun x => by
    ext k
    change (PiLp.proj 2 (fun _ : Fin d => ℝ) k : Space d →L[ℝ] ℝ)
      (∑ i : Fin d, u i x) = v x k
    rw [map_sum]
    simp [u, Euclidean.basis]

theorem Decoded.bounded (h : Decoded v) : MemLp v ∞ volume := by
  apply component_mem
  intro i
  obtain ⟨g,hg,e⟩ := h i
  rw [e]
  exact Complex.reCLM.comp_memLp' hg.bound

theorem Decoded.mem (h : Decoded v) : MemLp v 2 volume := by
  apply component_mem
  intro i
  obtain ⟨g,hg,e⟩ := h i
  rw [e]
  exact Complex.reCLM.comp_memLp' (inverse_mem_two _ hg.integrable hg.two)

end JetAnalysis

theorem energyJets {v : Euclidean.Field d} (hv : RegularSlice v) : EnergyJets v :=
  let h := JetAnalysis.decoded hv
  ⟨h.bounded, fun i => (h.deriv i).mem, fun i => ((h.deriv i).deriv i).mem⟩

end MMSMPhysical.LocalNative.Deterministic.PW
end
