import MMSMPhysical.LocalNative.Deterministic.PW.Spine.InitialTransform

/-! P01–P04. Each weighted entry is a continuous linear image of the
actual solenoidal Schwartz space. No inverse is applied off its range. -/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal ContDiff Topology FourierTransform ComplexConjugate Real SchwartzMap LineDeriv
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 100000

namespace MMSMPhysical.LocalNative.Deterministic.PW
open AttackOnStokes.Bridges.EuclideanSobolev
variable {d : ℕ}

namespace SchwartzEntry

def component (i : Fin d) : Space d →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj i)

def physical (i : Fin d) : WholeCore d →L[ℝ] 𝓢(Space d, ℂ) :=
  (SchwartzMap.postcompCLM (component i)).comp
    (AttackOnStokes.Bridges.DomainFrechetIsomorphism.solenoidalSchwartz d).subtypeL

def mode (i : Fin d) : WholeCore d →L[ℝ] 𝓢(Space d, ℂ) :=
  (SchwartzMap.fourierTransformCLM ℝ).comp (physical i)

theorem hermitian (a : WholeCore d) (i : Fin d) :
    ∀ᵐ k : Space d ∂volume, mode i a (-k) = conj (mode i a k) := by
  let f := physical i a
  have hr : ∀ᵐ x ∂volume, conj (f.toLp 2 volume x) = f.toLp 2 volume x := by
    filter_upwards [f.coeFn_toLp 2 volume] with x hx
    rw [hx]
    change conj ((a.val x i : ℝ) : ℂ) = _
    exact Complex.conj_ofReal _
  have hs := (real_iff_hermitian (f.toLp 2 volume)).mp hr
  rw [SchwartzMap.toLp_fourier_eq] at hs
  have he := (𝓕 f).coeFn_toLp 2 volume
  filter_upwards [hs,he,(Measure.measurePreserving_neg
    (volume : Measure (Space d))).quasiMeasurePreserving.ae he] with k hk h hp
  change (𝓕 f).toLp 2 volume (-k) = (𝓕 f) (-k) at hp
  rw [h,hp] at hk
  change (𝓕 f) (-k) = conj ((𝓕 f) k)
  simpa using congrArg (fun z : ℂ => conj z) hk

theorem transverse (a : WholeCore d) (k : Space d) :
    (∑ i, (k i : ℂ) * mode i a k) = 0 := by
  have hz : (∑ i, ∂_{Euclidean.basis i} (physical i a)) = 0 := by
    apply SchwartzMap.ext
    intro x
    rw [sum_apply]
    have h := congrArg Complex.ofReal ((wholeInput a).divergence_free x)
    change ((∑ i, fderiv ℝ (a.val : Space d → Space d) x (Euclidean.basis i) i : ℝ) : ℂ) =
      ((0 : ℝ) : ℂ) at h
    rw [Complex.ofReal_sum, Complex.ofReal_zero] at h
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro i _
    have hd := (component i).hasFDerivAt.comp x (a.val.hasFDerivAt x)
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change fderiv ℝ ((component i) ∘ (a.val : Space d → Space d)) x (Euclidean.basis i) = _
    rw [hd.fderiv] <;> rfl
  have ht := congrArg (SchwartzMap.fourierTransformCLM ℂ) hz
  rw [map_sum, map_zero] at ht
  have hh := DFunLike.congr_fun ht k
  rw [sum_apply] at hh
  have hp : (2 * (π : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  refine (mul_eq_zero.mp (show (2 * (π : ℂ) * Complex.I) *
      (∑ i, (k i : ℂ) * mode i a k) = 0 from ?_)).resolve_left hp
  rw [Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl ?_) hh
  intro i _
  have hg : (fun y : Space d => inner ℝ y (Euclidean.basis i)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (Euclidean.basis i)).hasTemperateGrowth
  rw [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_lineDerivOp_eq,
    smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg]
  change _ = (2 * (π : ℂ) * Complex.I) * (inner ℝ k (Euclidean.basis i) • mode i a k)
  simp [Complex.real_smul, Euclidean.basis, EuclideanSpace.inner_single_right]

def slot (i : Fin d) : ℂ →L[ℝ] Fiber d :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single i (1 : ℂ))).restrictScalars ℝ

def vector (d : ℕ) : WholeCore d →L[ℝ] 𝓢(Space d, Fiber d) :=
  ∑ i : Fin d, (SchwartzMap.postcompCLM (slot i)).comp (mode i)

theorem vector_apply (a : WholeCore d) (k : Space d) (j : Fin d) :
    vector d a k j = mode j a k := by
  rw [vector, sum_apply, sum_apply]
  change (EuclideanSpace.proj j : Fiber d →L[ℂ] ℂ)
    (∑ i, slot i (mode i a k)) = _
  rw [map_sum]
  have e (i : Fin d) : (EuclideanSpace.proj j : Fiber d →L[ℂ] ℂ)
      (slot i (mode i a k)) = if j = i then mode i a k else 0 := by
    change (mode i a k • (EuclideanSpace.single i (1 : ℂ) : Fiber d)) j = _
    by_cases hj : j = i <;> simp [EuclideanSpace.single, hj]
  simp [e]

/-- Use an integer polynomial on Schwartz space. The remaining factor
is a contraction on the full angular L² space for every order r. -/
def multiplier (d r : ℕ) (k : Space d) := (1 + ‖(2 * π) • k‖ ^ 2) ^ r

theorem tame (d r : ℕ) : (multiplier d r).HasTemperateGrowth := by
  have hs : (fun k : Space d => ‖(2 * π) • k‖ ^ 2).HasTemperateGrowth := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    apply Function.HasTemperateGrowth.sum
    intro i _
    let L : Space d →L[ℝ] ℝ := (2 * π : ℝ) • EuclideanSpace.proj i
    change (fun k => (L k) ^ 2).HasTemperateGrowth
    simp only [pow_two]
    fun_prop
  have hb : (fun k : Space d => 1 + ‖(2 * π) • k‖ ^ 2).HasTemperateGrowth := by fun_prop
  unfold multiplier
  induction r with
  | zero => simp only [pow_zero]; fun_prop
  | succ r ih => simp only [pow_succ _ r]; fun_prop

def weightedMode (d r : ℕ) : WholeCore d →L[ℝ] 𝓢(Space d, Fiber d) :=
  (SchwartzMap.smulLeftCLM (Fiber d) (multiplier d r)).comp (vector d)

private def polyFull (d r : ℕ) : WholeCore d →L[ℝ] (angular d).Full :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ (Cycles.fromAngular d)).toContinuousLinearMap.comp
    ((SchwartzMap.toLpCLM ℝ (Fiber d) 2 volume).comp (weightedMode d r))

private def trim (d r : ℕ) (q : Space d) : ℝ :=
  Real.sqrt ((angular d).bessel q ^ r) / (1 + ‖q‖ ^ 2) ^ r

private theorem trim_mem (d r : ℕ) : MemLp (trim d r) ∞ (angular d).μ := by
  have hm : Measurable (trim d r) := by
    change Measurable (fun q : Space d =>
      Real.sqrt (Real.sqrt (1 + ‖q‖ ^ 2) ^ r) / (1 + ‖q‖ ^ 2) ^ r)
    fun_prop
  apply memLp_top_of_bound hm.aestronglyMeasurable 1
  filter_upwards with q
  have hb : (angular d).bessel q ^ 2 = 1 + ‖q‖ ^ 2 := Real.sq_sqrt (by positivity)
  rw [trim,Real.norm_of_nonneg (by positivity),div_le_one (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (pow_nonneg ((angular d).bessel_pos q).le _),← hb,← pow_mul,← pow_mul]
  exact pow_le_pow_right₀ ((angular d).one_le_bessel q) (by omega)

def full (d r : ℕ) : WholeCore d →L[ℝ] (angular d).Full :=
  ((ContinuousLinearMap.lsmul ℝ ℝ (E := Fiber d)).holderL (angular d).μ ∞ 2 2
    ((trim_mem d r).toLp (trim d r))).comp (polyFull d r)

theorem full_ae (r : ℕ) (a : WholeCore d) :
    ∀ᵐ q ∂(angular d).μ, full d r a q = Real.sqrt ((angular d).bessel q ^ r) •
      vector d a ((2 * π)⁻¹ • q) := by
  let f := weightedMode d r a
  have he := Lp.coeFn_compMeasurePreserving (f.toLp 2 volume) (Cycles.fromAngular d)
  have hp := (ContinuousLinearMap.lsmul ℝ ℝ (E := Fiber d)).coeFn_holder
    (r := 2) ((trim_mem d r).toLp _) (polyFull d r a)
  filter_upwards [he,(Cycles.fromAngular d).quasiMeasurePreserving.ae
    (f.coeFn_toLp 2 volume), hp, (trim_mem d r).coeFn_toLp] with q hq h hp ht
  change full d r a q = (trim_mem d r).toLp (trim d r) q • polyFull d r a q at hp
  change polyFull d r a q = f.toLp 2 volume ((2 * π)⁻¹ • q) at hq
  change f.toLp 2 volume ((2 * π)⁻¹ • q) = f ((2 * π)⁻¹ • q) at h
  rw [hp,ht,hq,h]
  change trim d r q • SchwartzMap.smulLeftCLM (Fiber d) (multiplier d r)
    (vector d a) ((2 * π)⁻¹ • q) = _
  rw [SchwartzMap.smulLeftCLM_apply_apply (tame d r), multiplier,
    smul_smul (2 * π : ℝ) ((2 * π : ℝ)⁻¹),mul_inv_cancel₀ (by positivity : 2 * π ≠ 0),
    one_smul,smul_smul,trim,
    div_mul_cancel₀ _ (by positivity : (1 + ‖q‖ ^ 2) ^ r ≠ 0)]

theorem good (hd : 2 ≤ d) (r : ℕ) (a : WholeCore d) : (angular d).good (full d r a) := by
  let : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  have hn : ∀ᵐ q ∂(angular d).μ, q ≠ 0 :=
    Measure.ae_smul_measure ((volume : Measure (Space d)).ae_ne 0) _
  have hr : ∀ᵐ k : Space d ∂volume, ∀ i, mode i a (-k) = conj (mode i a k) :=
    ae_all_iff.mpr (hermitian a)
  have he := full_ae r a
  filter_upwards [he,(angular d).reflect he,hn,(Cycles.fromAngular d).quasiMeasurePreserving.ae hr]
    with q hq hm hne hh
  rw [hq,hm]
  refine ⟨fun i => ?_,?_,fun h => False.elim (hne (norm_eq_zero.mp h))⟩
  · have hh' : mode i a (-((2 * π)⁻¹ • q)) = conj (mode i a ((2 * π)⁻¹ • q)) := hh i
    simp only [Chart.bessel, (angular d).even, smul_neg, PiLp.smul_apply, vector_apply,
      hh', Complex.real_smul, map_mul, Complex.conj_ofReal]
  · have ht : (∑ i, (q i : ℂ) * mode i a ((2 * π)⁻¹ • q)) = 0 := by
      have hp : (((2 * π)⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (2 * π)⁻¹ ≠ 0 by positivity)
      refine (mul_eq_zero.mp (show (((2 * π)⁻¹ : ℝ) : ℂ) *
        (∑ i, (q i : ℂ) * mode i a ((2 * π)⁻¹ • q)) = 0 from ?_)).resolve_left hp
      simpa only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc,
        Finset.mul_sum] using transverse a ((2 * π)⁻¹ • q)
    let w := Real.sqrt ((angular d).bessel q ^ r)
    change (∑ i, (q i : ℂ) * (w • vector d a ((2 * π)⁻¹ • q)) i) = 0
    simp only [PiLp.smul_apply, vector_apply, Complex.real_smul]
    simp_rw [mul_left_comm (↑(q _) : ℂ) (↑w : ℂ), ← Finset.mul_sum, ht, mul_zero]

def entry (hd : 2 ≤ d) (r : ℕ) : WholeCore d →L[ℝ] (angular d).X :=
  (full d r).codRestrict (angular d).carrier (good hd r)

theorem entry_ae (hd : 2 ≤ d) (r : ℕ) (a : WholeCore d) :
    ∀ᵐ q ∂(angular d).μ, (entry hd r a).val q = Real.sqrt ((angular d).bessel q ^ r) •
      vector d a ((2 * π)⁻¹ • q) := full_ae r a

theorem smooth (hd : 2 ≤ d) (a : WholeCore d) : entry hd d a ∈ (angular d).smoothCore := by
  intro m
  refine ⟨entry hd (d + m*2) a, ?_⟩
  filter_upwards [entry_ae hd (d + m*2) a,entry_ae hd d a] with q hq h
  rw [Chart.higherRaw,hq,h,pow_add,pow_mul,Real.sqrt_mul (pow_nonneg ((angular d).bessel_pos q).le _),
    Real.sqrt_sq (pow_nonneg ((angular d).bessel_pos q).le _),smul_smul,mul_comm]

theorem decode (hd : 2 ≤ d) (a : WholeCore d) : wholeVelocity (entry hd d a) = a.val := by
  funext x
  apply PiLp.ext
  intro i
  have he : Cycles.raw (entry hd d a) i =ᵐ[volume] (mode i a : Space d → ℂ) := by
    filter_upwards [(Cycles.toAngular d).quasiMeasurePreserving.ae (entry_ae hd d a)] with k hk
    let q := (2 * π) • k
    change (entry hd d a).val q = Real.sqrt ((angular d).bessel q ^ d) •
      vector d a ((2 * π)⁻¹ • ((2 * π) • k)) at hk
    rw [inv_smul_smul₀ (by positivity : 2 * π ≠ 0)] at hk
    change ((Real.sqrt ((angular d).bessel q ^ d))⁻¹ • (entry hd d a).val q) i = mode i a k
    rw [hk,inv_smul_smul₀ (Real.sqrt_pos.mpr (pow_pos ((angular d).bessel_pos q) d)).ne',
      vector_apply]
  have hi := Real.fourierInv_congr_ae he x
  rw [← SchwartzMap.fourierInv_coe] at hi
  change 𝓕⁻ (Cycles.raw (entry hd d a) i) x = 𝓕⁻ (𝓕 (physical i a)) x at hi
  rw [fourierInv_fourier_eq] at hi
  change (𝓕⁻ (Cycles.raw (entry hd d a) i) x).re = _
  rw [hi]
  exact Complex.ofReal_re _

theorem lift_eq (hd : 2 ≤ d) (a : WholeCore d) :
    angularLift a.val = bridge (angular d) (entry hd d a) := by
  have h := (whole_core hd (wholeTransform d hd) _ (smooth hd a)).1
  change angularLift (wholeVelocity (entry hd d a)) = _ at h
  rwa [decode] at h

theorem high_eq (hd : 2 ≤ d) (a : WholeCore d) :
    (wholeModel d hd).high (a.val : Euclidean.Field d) = entry hd d a := by
  change (angular d).raise (angularLift a.val) = _
  rw [lift_eq hd,raise_bridge]

end SchwartzEntry

open SchwartzEntry

theorem wholeInitial (d : ℕ) (hd : 2 ≤ d) : InitialFacts (wholeModel d hd) where
  represented := by
    change ∀ a : WholeCore d, (wholeModel d hd).Represented (a.val : Euclidean.Field d)
    exact fun a => ⟨entry hd d a,smooth hd a,decode hd a⟩
  add := by
    change ∀ a b : WholeCore d, angularLift (a+b).val = angularLift a.val + angularLift b.val
    intro a b
    rw [lift_eq hd, lift_eq hd a, lift_eq hd b, map_add, map_add]
  smul := by
    change ∀ (c : ℝ) (a : WholeCore d), angularLift (c • a).val = c • angularLift a.val
    intro c a
    rw [lift_eq hd, lift_eq hd a, map_smul, map_smul]
  trace := by
    change Continuous (fun a : WholeCore d =>
      (angular d).lower ((wholeModel d hd).high (a.val : Euclidean.Field d)))
    simp only [high_eq hd]
    exact (angular d).lower.continuous.comp (entry hd d).continuous

end MMSMPhysical.LocalNative.Deterministic.PW
end
