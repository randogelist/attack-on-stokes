import MMSMPhysical.LocalNative.Deterministic.PW.Spine.Initial
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.Constraints
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.TimeRate
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.WholeScale

/-!
P14. Construct one bounded operator for both the velocity and the
normalized force. The physical inputs below concern only individual
spatial fields. They do not assume any continuity or equation in time.
-/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal Interval ContDiff Topology FourierTransform ComplexConjugate Real
open scoped SchwartzMap LineDeriv TemperedDistribution
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.LocalNative.Deterministic.PW
open AttackOnStokes.Bridges.EuclideanSobolev Band
variable {d : ℕ} {ν : MMSM.RealViscosity}

namespace Competitors

open SchwartzEntry

/-- Distributional divergence follows by integration by parts. The
first derivative in L² is supplied by the single-snapshot bound. -/
theorem weak_div {v : Euclidean.Field d} (hv : RegularSlice v) (hj : EnergyJets v) :
    divergence (Angular.input v hv.finite) = 0 := by
  let F (i : Fin d) (x : Space d) := Euclidean.vectorComponent v i x
  let G (i : Fin d) (x : Space d) := (Euclidean.spatialDerivative v i x i : ℂ)
  have hc (i : Fin d) : Differentiable ℝ (F i) :=
    (component i).differentiable.comp (hv.smooth.differentiable (by simp))
  have hg (i : Fin d) : MemLp (G i) 2 volume :=
    (hj.first i).continuousLinearMap_comp (component i)
  have he (i : Fin d) (x : Space d) :
      fderiv ℝ (F i) x (Euclidean.basis i) = G i x := by
    have H := (component i).hasFDerivAt.comp x
      ((hv.smooth.differentiable (by simp) x).hasFDerivAt)
    exact congrArg (fun A : Space d →L[ℝ] ℂ => A (Euclidean.basis i)) H.fderiv
  let c (i : Fin d) := (hg i).toLp (G i)
  have hi (i : Fin d) :
      ∂_{Euclidean.basis i} (AttackOnStokes.Bridges.EuclideanSobolev.dist (Angular.input v hv.finite i)) =
        Lp.toTemperedDistribution (c i) := by
    ext1 φ
    have hφ : MemLp (fun x => fderiv ℝ (φ : Space d → ℂ) x (Euclidean.basis i)) 2 volume := by
      apply ((∂_{Euclidean.basis i} φ).memLp 2 volume).ae_eq
      exact .of_forall fun x => SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ x
    have hG : Integrable (fun x => fderiv ℝ (F i) x (Euclidean.basis i) * φ x) := by
      simp only [he]
      exact (hg i).integrable_mul (φ.memLp 2 volume)
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := F i) (g := fun x => φ x) (v := Euclidean.basis i)
      hG ((hv.finite i).integrable_mul hφ) ((hv.finite i).integrable_mul (φ.memLp 2 volume))
      (fun x _ => hc i x) (fun x _ => (φ.hasFDerivAt x).differentiableAt)
    simp only [he] at h
    rw [TemperedDistribution.lineDerivOp_apply_apply, AttackOnStokes.Bridges.EuclideanSobolev.dist,
      Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    calc
      _ = -(∫ x, F i x * fderiv ℝ (φ : Space d → ℂ) x (Euclidean.basis i)) := by
        rw [← integral_neg]
        apply integral_congr_ae
        filter_upwards [(hv.finite i).coeFn_toLp] with x hx
        change (-(∂_{Euclidean.basis i} φ) x) •
          ((hv.finite i).toLp (Euclidean.vectorComponent v i) x) = _
        rw [hx, SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul, neg_mul, mul_comm] <;> rfl
      _ = ∫ x, G i x * φ x := by rw [h, neg_neg]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [(hg i).coeFn_toLp] with x hx
        change _ = φ x • (hg i).toLp (G i) x
        rw [hx, smul_eq_mul, mul_comm]
  have hz : (∑ i, c i) = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    have hall : ∀ᵐ x ∂volume, ∀ i, c i x = G i x :=
      ae_all_iff.mpr fun i => (hg i).coeFn_toLp
    filter_upwards [Lp.coeFn_finsetSum Finset.univ c, hall] with x hx hk
    change (↑↑(∑ i, c i) : Space d → ℂ) x = 0
    rw [hx, Finset.sum_apply]
    simp only [hk, G, ← Complex.ofReal_sum, show (∑ i, Euclidean.spatialDerivative v i x i) = 0
      from hv.div x, Complex.ofReal_zero]
  unfold divergence
  simp only [Euclidean.basis] at hi
  simp_rw [hi]
  change (∑ i, (Lp.toTemperedDistributionCLM ℂ volume 2) (c i)) = _
  rw [← map_sum, hz, map_zero]

def weightedRaw (v : Euclidean.Field d) (hv : Euclidean.FiniteSlice v)
    (m : ℕ) (k : Space d) : Fiber d :=
  Real.sqrt ((angular d).bessel k ^ m) • AngularMoment.raw v hv k

/-- Integer upper envelope, valid also in odd dimensions. -/
theorem weighted_le (v : Euclidean.Field d) (hv : Euclidean.FiniteSlice v) (m : ℕ) :
    (∫⁻ k, ENNReal.ofReal (‖weightedRaw v hv m k‖ ^ 2) ∂(angular d).μ) ≤
    ENNReal.ofReal (2 ^ m) * (Euclidean.fieldMoment 0 v + Euclidean.fieldMoment (2*m) v) := by
  apply le_trans _ (besselMoment_le _ hv m)
  apply lintegral_mono
  intro k
  apply ENNReal.ofReal_le_ofReal
  rw [weightedRaw, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (pow_nonneg ((angular d).bessel_pos k).le _)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hb : (angular d).bessel k ^ 2 = 1 + ‖k‖ ^ 2 := Real.sq_sqrt (by positivity)
  rw [← hb, ← pow_mul]
  exact pow_le_pow_right₀ ((angular d).one_le_bessel k) (by omega)

theorem weighted_mem {v : Euclidean.Field d} (hv : RegularSlice v) (m : ℕ) :
    MemLp (weightedRaw v hv.finite m) 2 (angular d).μ := by
  have hw : Measurable (fun k => Real.sqrt ((angular d).bessel k ^ m)) := by
    have hm := (angular d).meas
    unfold Chart.bessel
    fun_prop
  have hm : Measurable (weightedRaw v hv.finite m) := hw.smul (angular_raw_meas hv.finite)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  apply (lintegral_ofReal_ne_top_iff_integrable (hm.norm.pow_const 2).aestronglyMeasurable
    (.of_forall fun _ => sq_nonneg _)).mp
  exact ne_of_lt ((weighted_le v hv.finite m).trans_lt (lt_top_iff_ne_top.mpr
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨(hv.moments 0).ne,(hv.moments (2*m)).ne⟩))))

theorem first {v : Euclidean.Field d} (hv : RegularSlice v) : Angular.first v hv.finite := by
  intro i
  have h := (weighted_mem hv 4).comp_measurePreserving (Cycles.toAngular d)
  let F := fourierField (Angular.input v hv.finite) i
  have hm : AEStronglyMeasurable (fun k : Space d => (k i : ℂ) * F k) volume :=
    (Complex.continuous_ofReal.comp (EuclideanSpace.proj i).continuous).aestronglyMeasurable.mul
      (Lp.memLp F).1
  apply h.norm.mono' hm
  apply Filter.Eventually.of_forall
  intro k
  change ‖(k i : ℂ) * F k‖ ≤ ‖weightedRaw v hv.finite 4 ((2 * π) • k)‖
  let q := (2 * π) • k
  have he : AngularMoment.raw v hv.finite q i = F k := by
    change F ((2 * π)⁻¹ • ((2 * π) • k)) = _
    rw [inv_smul_smul₀ (by positivity : 2 * π ≠ 0)]
  have hs : Real.sqrt ((angular d).bessel q ^ 4) = AttackOnStokes.Bridges.EuclideanSobolev.weight k := by
    rw [show (4 : ℕ) = 2*2 from rfl, pow_mul, Real.sqrt_sq (sq_nonneg _)]
    exact Cycles.bessel_sq k
  rw [norm_mul, Complex.norm_real, weightedRaw, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), hs]
  apply mul_le_mul ((PiLp.norm_apply_le k i).trans (norm_le_weight k)) _ (norm_nonneg _)
    ((norm_nonneg k).trans (norm_le_weight k))
  rw [← he]
  exact PiLp.norm_apply_le (AngularMoment.raw v hv.finite q) i

theorem weighted_good (hd : 2 ≤ d) {v : Euclidean.Field d} (hv : RegularSlice v)
    (hj : EnergyJets v) (m : ℕ) :
    (angular d).good ((weighted_mem hv m).toLp (weightedRaw v hv.finite m)) := by
  let : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hn : ∀ᵐ q ∂(angular d).μ, q ≠ 0 :=
    Measure.ae_smul_measure ((volume : Measure (Space d)).ae_ne 0)
      (ENNReal.ofReal (Euclidean.inverseVolumeFactor d))
  have he := (weighted_mem hv m).coeFn_toLp
  have hc := Angular.compatible hd v hv.finite (weak_div hv hj) (first hv)
  filter_upwards [he, (angular d).reflect he, hn, hc] with q h h' hnq hq
  let a := Real.sqrt (‖q‖ ^ (d-1))
  let b := Real.sqrt ((angular d).bessel q ^ m)
  have ha : a ≠ 0 := (Real.sqrt_pos.mpr (pow_pos (norm_pos_iff.mpr hnq) _)).ne'
  have eq (k : Space d) (hk : k = q ∨ k = -q) :
      weightedRaw v hv.finite m k = (b / a) • angularCoeff v hv.finite k := by
    have en : ‖k‖ = ‖q‖ := by rcases hk with rfl | rfl <;> simp
    have eb : (angular d).bessel k = (angular d).bessel q := by
      change Real.sqrt (1 + ‖k‖ ^ 2) = Real.sqrt (1 + ‖q‖ ^ 2)
      rw [en]
    change Real.sqrt ((angular d).bessel k ^ m) • AngularMoment.raw v hv.finite k =
      (b / a) • (Real.sqrt (‖k‖ ^ (d-1)) • AngularMoment.raw v hv.finite k)
    rw [eb, en, smul_smul, div_mul_cancel₀ _ ha]
  rw [h, h', eq q (.inl rfl), eq (-q) (.inr rfl)]
  refine ⟨fun i => ?_, ?_, fun h₀ => False.elim (hnq (norm_eq_zero.mp h₀))⟩
  · simp [hq.1 i, Complex.real_smul]
  · change (∑ i, (q i : ℂ) * ((b/a) • angularCoeff v hv.finite q) i) = _
    simp only [PiLp.smul_apply, Complex.real_smul]
    simp_rw [mul_left_comm (↑(q _) : ℂ) (↑(b/a) : ℂ), ← Finset.mul_sum, hq.2.1, mul_zero]

def lift (hd : 2 ≤ d) {v : Euclidean.Field d} (hv : RegularSlice v)
    (hj : EnergyJets v) (m : ℕ) : (angular d).X :=
  ⟨(weighted_mem hv m).toLp _, weighted_good hd hv hj m⟩

theorem lift_ae (hd : 2 ≤ d) {v : Euclidean.Field d} (hv : RegularSlice v)
    (hj : EnergyJets v) (m : ℕ) :
    (lift hd hv hj m).val =ᵐ[(angular d).μ] weightedRaw v hv.finite m :=
  (weighted_mem hv m).coeFn_toLp

theorem lift_core (hd : 2 ≤ d) {v : Euclidean.Field d} (hv : RegularSlice v)
    (hj : EnergyJets v) : lift hd hv hj d ∈ (angular d).smoothCore := by
  intro m
  refine ⟨lift hd hv hj (d+m*2), ?_⟩
  filter_upwards [lift_ae hd hv hj (d+m*2), lift_ae hd hv hj d] with k hk he
  rw [hk, Chart.higherRaw, he, weightedRaw, weightedRaw, pow_add, pow_mul,
    Real.sqrt_mul (pow_nonneg ((angular d).bessel_pos k).le _),
    Real.sqrt_sq (pow_nonneg ((angular d).bessel_pos k).le _), smul_smul, mul_comm]

theorem lift_decode (hd : 2 ≤ d) {v : Euclidean.Field d} (hv : RegularSlice v)
    (hj : EnergyJets v) : wholeVelocity (lift hd hv hj d) = v := by
  let x := lift hd hv hj d
  have hx : x ∈ (angular d).smoothCore := lift_core hd hv hj
  obtain ⟨hw, _, _, _, hc⟩ := wholeTransform d hd x hx
  have hraw : AngularMoment.raw (wholeVelocity x) hw =ᵐ[(angular d).μ]
      AngularMoment.raw v hv.finite := by
    apply (AngularMoment.recover hd x hw hc).trans
    filter_upwards [lift_ae hd hv hj d] with k hk
    change (Real.sqrt ((angular d).bessel k ^ d))⁻¹ • (lift hd hv hj d).val k = _
    rw [hk, weightedRaw, inv_smul_smul₀ (Real.sqrt_pos.mpr (pow_pos ((angular d).bessel_pos k) d)).ne']
  have he (i : Fin d) : Angular.input (wholeVelocity x) hw i = Angular.input v hv.finite i := by
    apply (Lp.fourierTransformₗᵢ (Space d) ℂ).injective
    apply Lp.ext
    filter_upwards [(Cycles.toAngular d).quasiMeasurePreserving.ae hraw] with k hk
    have hi := congrArg (fun w : Fiber d => w i) hk
    change fourierField (Angular.input (wholeVelocity x) hw) i ((2 * π)⁻¹ • ((2 * π) • k)) =
      fourierField (Angular.input v hv.finite) i ((2 * π)⁻¹ • ((2 * π) • k)) at hi
    rw [inv_smul_smul₀ (by positivity : 2 * π ≠ 0)] at hi
    exact hi
  have hae : wholeVelocity x =ᵐ[volume] v := by
    have hh : ∀ᵐ y ∂volume, ∀ i, Euclidean.vectorComponent (wholeVelocity x) i y =
        Euclidean.vectorComponent v i y := by
      apply ae_all_iff.mpr
      intro i
      have hh : Angular.input (wholeVelocity x) hw i =ᵐ[volume]
          Euclidean.vectorComponent (wholeVelocity x) i := (hw i).coeFn_toLp
      rw [he i] at hh
      exact hh.symm.trans (hv.finite i).coeFn_toLp
    filter_upwards [hh] with y hy
    exact PiLp.ext fun i => Complex.ofReal_injective (hy i)
  exact Measure.eq_of_ae_eq hae (Solenoidal.smooth hd hx).continuous hv.smooth.continuous

/-- Complexify each physical coordinate, take its L² Fourier transform
and change from cycles to angular frequency. -/
def entryFourier (i : Fin d) : PhysicalL2 d →L[ℝ] Scalar d :=
  (((Lp.fourierTransformₗᵢ (Space d) ℂ).toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ).comp
    ((component i).compLpL 2 volume)

def cycleVector (d : ℕ) :
    PhysicalL2 d →L[ℝ] Lp (Fiber d) 2 (volume : Measure (Space d)) :=
  ∑ i : Fin d, ((slot i).compLpL 2 volume).comp (entryFourier i)

def fullTransform (d : ℕ) : PhysicalL2 d →L[ℝ] (angular d).Full :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ (Cycles.fromAngular d)).toContinuousLinearMap.comp
    (cycleVector d)

theorem fullTransform_ae {v : Euclidean.Field d} (hv : Euclidean.FiniteSlice v)
    {w : PhysicalL2 d} (hw : w =ᵐ[volume] v) :
    fullTransform d w =ᵐ[(angular d).μ] AngularMoment.raw v hv := by
  have he (i : Fin d) : entryFourier i w = fourierField (Angular.input v hv) i := by
    have e : (component i).compLpL 2 volume w = (hv i).toLp (Euclidean.vectorComponent v i) := by
      apply Lp.ext
      filter_upwards [(component i).coeFn_compLpL w, hw, (hv i).coeFn_toLp] with x hx h₁ h₂
      rw [hx, h₂]
      exact congrArg (component i) h₁
    exact congrArg (Lp.fourierTransformₗᵢ (Space d) ℂ) e
  let c (i : Fin d) := (slot i).compLpL 2 volume (entryFourier i w)
  have hc : ∀ᵐ k ∂volume, ∀ i, c i k = slot i (entryFourier i w k) :=
    ae_all_iff.mpr fun i => (slot i).coeFn_compLpL _
  have hvec : ∀ᵐ k ∂volume, ∀ i, cycleVector d w k i = fourierField (Angular.input v hv) i k := by
    have hsum : cycleVector d w = ∑ i, c i := by
      rw [cycleVector, ContinuousLinearMap.sum_apply] <;> rfl
    filter_upwards [Lp.coeFn_finsetSum Finset.univ c, hc] with k hk h
    intro i
    rw [hsum, hk, Finset.sum_apply]
    change (EuclideanSpace.proj i : Fiber d →L[ℂ] ℂ) (∑ j, c j k) = _
    rw [map_sum]
    have eq (j : Fin d) : (EuclideanSpace.proj i : Fiber d →L[ℂ] ℂ) (c j k) =
        if i = j then entryFourier j w k else 0 := by
      rw [h j]
      change (entryFourier j w k • (EuclideanSpace.single j (1 : ℂ) : Fiber d)) i = _
      simp [PiLp.single_apply]
    simp_rw [eq]
    simp [he]
  filter_upwards [Lp.coeFn_compMeasurePreserving (cycleVector d w) (Cycles.fromAngular d),
    (Cycles.fromAngular d).quasiMeasurePreserving.ae hvec] with q hq h
  change fullTransform d w q = cycleVector d w ((2*π)⁻¹ • q) at hq
  rw [hq]
  exact PiLp.ext (fun i => h i)

/-- The cutoff keeps the spectral weight bounded even for arbitrary
physical L² arguments. Orthogonal projection is performed after cutoff. -/
def factor (d n : ℕ) (k : Space d) :=
  if (angular d).bessel k ≤ n then
    (angular d).bessel k * Real.sqrt ((angular d).bessel k ^ d) else 0

theorem factor_mem (d n : ℕ) : MemLp (factor d n) ∞ (angular d).μ := by
  have hm : Measurable (angular d).bessel := by
    have h := (angular d).meas
    unfold Chart.bessel
    fun_prop
  have hb : Measurable (fun k => (angular d).bessel k * Real.sqrt ((angular d).bessel k ^ d)) :=
    by fun_prop
  have hc : Measurable (factor d n) :=
    Measurable.ite (measurableSet_le hm measurable_const) hb measurable_const
  apply memLp_top_of_bound hc.aestronglyMeasurable ((n : ℝ) * Real.sqrt ((n : ℝ) ^ d))
  apply Filter.Eventually.of_forall
  intro k
  unfold factor
  split
  · rename_i h
    have hp := ((angular d).bessel_pos k).le
    rw [Real.norm_of_nonneg (mul_nonneg hp (Real.sqrt_nonneg _))]
    exact mul_le_mul h (Real.sqrt_le_sqrt (pow_le_pow_left₀ hp h d))
      (Real.sqrt_nonneg _) (by positivity)
  · rw [norm_zero]
    positivity

def multiply (d n : ℕ) : (angular d).Full →L[ℝ] (angular d).Full :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := Fiber d)).holderL (angular d).μ ∞ 2 2
    ((factor_mem d n).toLp (factor d n))

theorem multiply_ae (n : ℕ) (x : (angular d).Full) :
    ∀ᵐ k ∂(angular d).μ, multiply d n x k = factor d n k • x k := by
  have he := (ContinuousLinearMap.lsmul ℝ ℝ (E := Fiber d)).coeFn_holder
    (r := 2) ((factor_mem d n).toLp _) x
  filter_upwards [he, (factor_mem d n).coeFn_toLp] with k h hk
  exact h.trans (by rw [hk]; rfl)

def bandMap (d n : ℕ) : PhysicalL2 d →L[ℝ] (angular d).X :=
  (angular d).carrier.orthogonalProjectionOnto.comp
    ((multiply d n).comp (fullTransform d))

theorem bandMap_eq (hd : 2 ≤ d) (n : ℕ) {x : (angular d).X}
    (hx : x ∈ (angular d).smoothCore) {w : PhysicalL2 d}
    (hw : w =ᵐ[volume] wholeVelocity x) :
    bandMap d n w = B (angular d) n x := by
  obtain ⟨hv, _, _, _, hc⟩ := wholeTransform d hd x hx
  have hraw := (fullTransform_ae hv hw).trans (AngularMoment.recover hd x hv hc)
  have e : multiply d n (fullTransform d w) = (B (angular d) n x).val := by
    apply Lp.ext
    filter_upwards [multiply_ae n (fullTransform d w), hraw, b_ae (angular d) n x] with k h₁ h₂ h₃
    rw [h₁, h₂, h₃, coefficients, smul_smul]
    by_cases h : (angular d).bessel k ≤ n
    · simp only [factor, Band.weight, if_pos h, mul_assoc,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (pow_pos ((angular d).bessel_pos k) d)).ne', mul_one]
    · simp [factor, Band.weight, h]
  change (angular d).carrier.orthogonalProjectionOnto (multiply d n (fullTransform d w)) = _
  rw [e]
  simp

/-- Uniform bound for the actual lift. The envelope uses moment 2(d+2m)
to avoid fractional orders when the spatial dimension is odd. -/
theorem prefix_order (hd : 2 ≤ d) {H R : ℝ} {a : Euclidean.Datum d}
    {u : Euclidean.Velocity d} {p : Euclidean.Pressure d}
    (sol : Euclidean.Evolution ν.val a u p (ENNReal.ofReal H)) (hR : R ∈ Ioo (0 : ℝ) H)
    {z : ℝ → (angular d).X}
    (hz : ∀ t ∈ Icc (0 : ℝ) R, z t ∈ (angular d).smoothCore ∧ wholeVelocity (z t) = u t) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) R, ‖(angular d).higher m (z t)‖ ≤ C := by
  have hH := hR.1.trans hR.2
  have he := (ENNReal.ofReal_lt_ofReal_iff hH).mpr hR.2
  obtain ⟨A,hA,h₀⟩ := sol.sobolev_windows 0 R hR.1.le he
  obtain ⟨D,hD,h₂⟩ := sol.sobolev_windows (2*(d+m*2)) R hR.1.le he
  let C := ENNReal.ofReal (2 ^ (d+m*2)) * (A+D)
  have hc : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨hA.ne,hD.ne⟩)
  refine ⟨Real.sqrt C.toReal, Real.sqrt_nonneg _, ?_⟩
  intro t ht
  obtain ⟨h, e⟩ := hz t ht
  obtain ⟨hv, _, _, _, hq⟩ := wholeTransform d hd (z t) h
  have eq : ENNReal.ofReal (‖(angular d).higher m (z t)‖ ^ 2) =
      ∫⁻ k, ENNReal.ofReal (‖weightedRaw (wholeVelocity (z t)) hv (d+m*2) k‖ ^ 2) ∂(angular d).μ := by
    rw [(angular d).mass]
    apply lintegral_congr_ae
    filter_upwards [AngularMoment.recover hd (z t) hv hq, higher_spec (angular d) h m] with k hk hh
    have hp := (angular d).bessel_pos k
    rw [hh, Chart.higherRaw, weightedRaw, hk, coefficients, smul_smul, pow_add, pow_mul,
      Real.sqrt_mul (pow_nonneg hp.le _), Real.sqrt_sq (pow_nonneg hp.le m),
      mul_comm (Real.sqrt ((angular d).bessel k ^ d)), mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (pow_pos hp d)).ne', mul_one]
  have hle : ENNReal.ofReal (‖(angular d).higher m (z t)‖ ^ 2) ≤ C := by
    rw [eq]
    apply le_trans (weighted_le _ hv (d+m*2))
    rw [e]
    exact mul_le_mul_right (add_le_add (h₀ t ht) (h₂ t ht)) _
  have hx := ENNReal.toReal_mono hc hle
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hx
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hx

theorem static_rate (hd : 2 ≤ d) (ν : MMSM.RealViscosity)
    {x : (angular d).X} (hx : x ∈ (angular d).smoothCore) :
    ∃ w ∈ (angular d).smoothCore, twice (angular d) w = timeRHS (WP d hd) ν x := by
  obtain ⟨v, h, e, _⟩ := spatialRate (WP d hd) ν hd (Translation.whole_wave d)
    (s := 0) (T := 0) (z := fun _ => x) (fun _ _ => hx)
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 0 := ⟨le_rfl, le_rfl⟩
  exact ⟨v 0, h 0 h₀, band_ext (e 0 h₀)⟩

end Competitors
end MMSMPhysical.LocalNative.Deterministic.PW
end
