import MMSMPhysical.LocalNative.Deterministic.main

/-! P13. The inverse chart on the full smooth core, before the evolution. -/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal ContDiff Topology FourierTransform ComplexConjugate Real
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 100000

namespace MMSMPhysical.LocalNative.Deterministic.PW
open AttackOnStokes.Bridges.EuclideanSobolev
variable {d : ℕ}

namespace Cycles

theorem toAngular (d : ℕ) :
    MeasurePreserving (fun k : Space d => (2 * π) • k) volume (angular d).μ := by
  refine ⟨(continuous_id.const_smul (2 * π)).measurable, ?_⟩
  have hr : 0 < 2 * π := by positivity
  change Measure.map (fun k : Space d => (2 * π) • k) volume =
    ENNReal.ofReal (((2 * π) ^ d)⁻¹) • volume
  rw [Measure.map_addHaar_smul volume hr.ne']
  simp [Space, finrank_euclideanSpace, abs_of_nonneg (pow_nonneg hr.le _)]

theorem fromAngular (d : ℕ) :
    MeasurePreserving (fun k : Space d => (2 * π)⁻¹ • k) (angular d).μ volume := by
  have hr : 0 < 2 * π := by positivity
  have hc : Measurable (fun k : Space d => (2 * π)⁻¹ • k) :=
    (continuous_id.const_smul ((2 * π)⁻¹ : ℝ)).measurable
  refine ⟨hc, ?_⟩
  rw [← (toAngular d).map_eq, Measure.map_map hc (toAngular d).measurable]
  have hid : (fun k : Space d => (2 * π)⁻¹ • k) ∘
      (fun k : Space d => (2 * π) • k) = id := by
    funext k
    exact inv_smul_smul₀ hr.ne' k
  rw [hid, Measure.map_id]

def raw (x : (angular d).X) (i : Fin d) (k : Space d) : ℂ :=
  coefficients (angular d) x ((2 * π) • k) i

theorem raw_meas (x : (angular d).X) (i : Fin d) : Measurable (raw x i) := by
  have hv := (Lp.stronglyMeasurable x.val).measurable.comp (toAngular d).measurable
  have hw : Measurable (fun k : Space d =>
      (Real.sqrt ((angular d).bessel ((2 * π) • k) ^ d))⁻¹) := by
    change Measurable (fun k : Space d => (Real.sqrt
      (Real.sqrt (1 + ‖(2 * π) • k‖ ^ 2) ^ d))⁻¹)
    fun_prop
  exact (PiLp.continuous_apply 2 _ i).measurable.comp (hw.smul hv)

theorem raw_mem (x : (angular d).X) (i : Fin d) : MemLp (raw x i) 2 volume := by
  apply ((Lp.memLp x.val).comp_measurePreserving (toAngular d)).norm.mono'
    (raw_meas x i).aestronglyMeasurable
  exact .of_forall fun k =>
    (PiLp.norm_apply_le (coefficients (angular d) x ((2 * π) • k)) i).trans
      (AngularMoment.coeff_le x ((2 * π) • k))

def field (x : (angular d).X) : Field d := fun i => (raw_mem x i).toLp (raw x i)

theorem field_ae (x : (angular d).X) :
    ∀ᵐ k : Space d ∂volume, ∀ i, field x i k = raw x i k :=
  ae_all_iff.mpr fun i => (raw_mem x i).coeFn_toLp

theorem bessel_sq (k : Space d) :
    (angular d).bessel ((2 * π) • k) ^ 2 = weight k := by
  change Real.sqrt (1 + ‖(2 * π) • k‖ ^ 2) ^ 2 = 1 + 4 * π ^ 2 * ‖k‖ ^ 2
  rw [Real.sq_sqrt (by positivity), norm_smul, Real.norm_of_nonneg (by positivity)]
  ring

theorem orders {x : (angular d).X} (hx : x ∈ (angular d).smoothCore) :
    AllOrders (field x) := by
  intro m i
  have hw : Measurable (fun k : Space d => weight k ^ ((m : ℝ) / 2)) := by
    unfold weight
    fun_prop
  have hm : Measurable (level (m : ℝ) (field x i)) :=
    hw.smul (Lp.stronglyMeasurable (field x i)).measurable
  apply ((Lp.memLp ((angular d).higher m x).val).comp_measurePreserving
    (toAngular d)).norm.mono' hm.aestronglyMeasurable
  filter_upwards [field_ae x, (toAngular d).quasiMeasurePreserving.ae
    (higher_spec (angular d) hx m)] with k he hh
  let q := (2 * π) • k
  change ((angular d).higher m x).val q = (angular d).bessel q ^ m • x.val q at hh
  change ‖level (m : ℝ) (field x i) k‖ ≤ ‖((angular d).higher m x).val q‖
  rw [hh, norm_smul, Real.norm_of_nonneg (pow_nonneg ((angular d).bessel_pos q).le _)]
  have hc : ‖raw x i k‖ ≤ ‖x.val q‖ :=
    (PiLp.norm_apply_le (coefficients (angular d) x q) i).trans (AngularMoment.coeff_le x q)
  apply le_of_sq_le_sq _ (mul_nonneg (pow_nonneg ((angular d).bessel_pos q).le _) (norm_nonneg _))
  have hwq : weight k ^ m = ((angular d).bessel q ^ m) ^ 2 := by
    rw [← bessel_sq, ← pow_mul, ← pow_mul, mul_comm 2 m]
  rw [level_norm, he i, hwq, mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hc 2) (sq_nonneg _)

theorem admissible {x : (angular d).X} (hx : x ∈ (angular d).smoothCore) :
    Admissible (⟨field x, orders hx⟩ : Spectrum d) := by
  have hg : (angular d).good x.val := x.property
  have h := (toAngular d).quasiMeasurePreserving.ae hg
  have hn := (Measure.measurePreserving_neg (volume : Measure (Space d))).quasiMeasurePreserving.ae
    (field_ae x)
  constructor
  · intro i
    filter_upwards [h,field_ae x,hn] with k hk he hne
    change conj (field x i (-k)) = field x i k
    rw [hne i, he i, raw, raw, smul_neg]
    have hr : x.val (-((2 * π) • k)) i = conj (x.val ((2 * π) • k) i) := hk.1 i
    simp only [coefficients, Chart.bessel, (angular d).even, PiLp.smul_apply, hr,
      Complex.real_smul, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  · filter_upwards [h,field_ae x] with k hk he
    let q := (2 * π) • k
    have hz : (∑ i, ((q i : ℝ) : ℂ) * x.val q i) = 0 := hk.2.1
    have hz' : (∑ i, (k i : ℂ) * x.val q i) = 0 := by
      have hp : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show 2 * π ≠ 0 by positivity)
      exact (mul_eq_zero.mp (show ((2 * π : ℝ) : ℂ) * (∑ i, (k i : ℂ) * x.val q i) = 0 from
        by simpa only [q, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc,
          Finset.mul_sum] using hz)).resolve_left hp
    change (∑ i, (k i : ℂ) * field x i k) = 0
    let c := (Real.sqrt ((angular d).bessel q ^ d))⁻¹
    calc
      _ = (c : ℂ) * ∑ i, (k i : ℂ) * x.val q i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [he i]
        change (k i : ℂ) * (c • x.val q i) = _
        rw [Complex.real_smul, mul_left_comm]
      _ = 0 := by rw [hz', mul_zero]

end Cycles

theorem coeff_moments (hd : 2 ≤ d) {x : (angular d).X} (hx : x ∈ (angular d).smoothCore)
    (i : Fin d) : ∀ n : ℕ, Integrable (fun k : Euclidean.Space d =>
      ‖k‖ ^ n * ‖coefficients (angular d) x ((2 * Real.pi) • k) i‖) := by
  intro n
  exact (moment_integrable ⟨Cycles.field x, Cycles.orders hx⟩ i n).congr
    ((Cycles.field_ae x).mono fun k hk =>
      congrArg (fun w : ℂ => ‖k‖ ^ n * ‖w‖) (hk i))

theorem wholeTransform (d : ℕ) (_hd : 2 ≤ d) : WholeTransform d := by
  intro x hx
  let b : Spectrum d := ⟨Cycles.field x, Cycles.orders hx⟩
  have hs : Solenoidal (inverse b) := (admissible_iff _).mpr (by
    rw [transform_inverse]; exact Cycles.admissible hx)
  let v := wholeVelocity x
  have hi (i : Fin d) :
      (inverse b).val i =ᵐ[volume] Euclidean.vectorComponent v i := by
    have he : (b.val i : Space d → ℂ) =ᵐ[volume] Cycles.raw x i :=
      (Cycles.raw_mem x i).coeFn_toLp
    have hi' := inverse_integral_ae b i
    rw [show 𝓕⁻ (b.val i : Space d → ℂ) = 𝓕⁻ (Cycles.raw x i) from
      funext (Real.fourierInv_congr_ae he)] at hi'
    filter_upwards [hi', hs.1 i] with y hy hr
    change (inverse b).val i y = ((𝓕⁻ (Cycles.raw x i) y).re : ℂ)
    change (inverse b).val i y = 𝓕⁻ (Cycles.raw x i) y at hy
    rw [← hy]
    exact (Complex.conj_eq_iff_re.mp hr).symm
  have hv : Euclidean.FiniteSlice v := fun i => (Lp.memLp _).ae_eq (hi i)
  have he : Angular.input v hv = (inverse b).val := by
    funext i
    exact Lp.ext ((hv i).coeFn_toLp.trans (hi i).symm)
  have hf : fourierField (Angular.input v hv) = b.val := by
    rw [he]
    exact congrArg Spectrum.val (transform_inverse b)
  have hc : ∀ᵐ q ∂(angular d).μ, angularCoeff v hv q = ratio (angular d) q • x.val q := by
    filter_upwards [(Cycles.fromAngular d).quasiMeasurePreserving.ae (Cycles.field_ae x)] with q hq
    have hraw : (WithLp.toLp 2 (Euclidean.angularFourier v hv q) : Fiber d) =
        coefficients (angular d) x q := by
      apply PiLp.ext
      intro i
      change fourierField (Angular.input v hv) i ((2 * π)⁻¹ • q) =
        coefficients (angular d) x q i
      rw [hf]
      have hqi : b.val i ((2 * π)⁻¹ • q) = Cycles.raw x i ((2 * π)⁻¹ • q) := hq i
      rw [hqi,Cycles.raw, smul_smul, mul_inv_cancel₀ (by positivity : 2 * π ≠ 0),one_smul]
    change Real.sqrt (‖q‖ ^ (d - 1)) • (WithLp.toLp 2 (Euclidean.angularFourier v hv q) :
      Fiber d) = _
    rw [hraw,coefficients,smul_smul,ratio,div_eq_mul_inv] <;> rfl
  refine ⟨hv,?_,?_,?_,hc⟩
  · have eq : Euclidean.fieldCharge v = ENNReal.ofReal (‖bridge (angular d) x‖ ^ 2) := by
      rw [← Angular.mass v hv, (angular d).mass]
      apply lintegral_congr_ae
      filter_upwards [hc, bridge_ae (angular d) x] with q hq hb
      rw [hq,hb] <;> rfl
    exact eq.trans_lt ENNReal.ofReal_lt_top
  · rw [he]
    exact hs.2
  · unfold Angular.first
    rw [hf]
    exact coordinate_mem b.val b.orders

end MMSMPhysical.LocalNative.Deterministic.PW
end
