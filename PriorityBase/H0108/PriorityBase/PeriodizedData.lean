import ModifiedNSE.AllDimensions
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Fourier samples of compactly supported Euclidean data in a fundamental
cell. The Euclidean transform is the ordinary Fourier integral, so its
pointwise values at lattice frequencies are well defined for smooth data. -/

namespace PriorityBase.PeriodizedData
open Set MeasureTheory ModifiedNSE
open scoped FourierTransform RealInnerProductSpace
noncomputable section

variable {d : ℕ}

/-- The chosen half-open lift, component by component. -/
def representative (b : Fin d → ℝ) (x : Periodic.Torus d) : Euclidean.Space d :=
  WithLp.toLp 2 ((UnitAddTorus.measurableEquivPiIoc b x).val)

def cell (b : Fin d → ℝ) : Set (Euclidean.Space d) :=
  {x | ∀ i, x i ∈ Ioc (b i) (b i + 1)}

def periodize {E : Type*} (b : Fin d → ℝ) (f : Euclidean.Space d → E) :
    Periodic.Torus d → E := fun x => f (representative b x)

/-- A lattice frequency in the cycles-per-unit-length Fourier convention. -/
def frequency (k : Mode d) : Euclidean.Space d := WithLp.toLp 2 (fun i => (k i : ℝ))

theorem representative_coe (b : Fin d → ℝ) {x : Fin d → ℝ}
    (hx : ∀ i, x i ∈ Ioc (b i) (b i + 1)) :
    representative b (fun i => (x i : UnitAddCircle)) = WithLp.toLp 2 x := by
  ext i
  exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq (hx i))

private theorem kernel (k : Mode d) (x : Fin d → ℝ) :
    UnitAddTorus.mFourier (-k) (fun i => (x i : UnitAddCircle)) =
    Complex.exp ((↑(-2 * Real.pi * ⟪WithLp.toLp 2 x, frequency k⟫) : ℂ) * Complex.I) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply, Pi.neg_apply,
    Int.cast_neg, Complex.ofReal_one, div_one, ← Complex.exp_sum]
  congr 1
  simp only [PiLp.inner_apply, Real.inner_apply, frequency, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_intCast]
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Fundamental-cell Haar coefficients are exact samples of the Euclidean Fourier
integral at every lattice frequency, with no truncation of the Fourier modes. -/
theorem fourierCoeff_periodize (b : Fin d → ℝ) (f : Euclidean.Space d → ℂ)
    (support : ∀ x, x ∉ cell b → f x = 0) (k : Mode d) :
    UnitAddTorus.mFourierCoeff (periodize b f) k = 𝓕 f (frequency k) := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ b, Real.fourier_eq',
    ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).measurableEmbedding]
  let S := {x : Fin d → ℝ | ∀ i, x i ∈ Ioc (b i) (b i + 1)}
  let F := fun x : Fin d → ℝ =>
    Complex.exp ((↑(-2 * Real.pi * ⟪WithLp.toLp 2 x, frequency k⟫) : ℂ) * Complex.I) •
      f (WithLp.toLp 2 x)
  change _ = ∫ x, F x
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (f := F)
    (fun x hx => by simp [F, support _ (show WithLp.toLp 2 x ∉ cell b from hx)])]
  apply setIntegral_congr_fun (MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc))
  intro x hx
  simp only [periodize, representative_coe b hx, kernel, F]

/-- Fourier sampling for a cell of side L, including the Jacobian and the
rescaled lattice. The scalar A also covers Navier–Stokes velocity scaling. -/
theorem fourierCoeff_scaled (b : Fin d → ℝ) (f : Euclidean.Space d → ℂ)
    {L : ℝ} (hL : 0 < L) (A : ℂ) (support : ∀ x, x ∉ cell b → f (L • x) = 0)
    (k : Mode d) :
    UnitAddTorus.mFourierCoeff (periodize b (fun x => A * f (L • x))) k =
      A * ((L ^ d : ℝ)⁻¹ : ℝ) * 𝓕 f (L⁻¹ • frequency k) := by
  rw [fourierCoeff_periodize b _ (fun x hx => by simp [support x hx]),
    Real.fourier_eq', Real.fourier_eq']
  let F := fun x : Euclidean.Space d =>
    Complex.exp ((↑(-2 * Real.pi * ⟪x, L⁻¹ • frequency k⟫) : ℂ) * Complex.I) * f x
  have he (x : Euclidean.Space d) :
      ⟪L • x, L⁻¹ • frequency k⟫ = ⟪x, frequency k⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
  have trans : (fun x : Euclidean.Space d =>
      Complex.exp ((↑(-2 * Real.pi * ⟪x, frequency k⟫) : ℂ) * Complex.I) • (A * f (L • x))) =
      fun x => A * F (L • x) := by
    funext x
    simp only [smul_eq_mul, F, he]
    ring
  rw [trans, integral_const_mul, Measure.integral_comp_smul_of_nonneg volume F L (hR := hL.le)]
  simp [F, smul_eq_mul, mul_assoc]

/-- Pull a field back to the unit torus using the viscosity-preserving scaling
u(t,x) ↦ L u(L²t,Lx) at time zero. -/
def scaledField (b : Fin d → ℝ) (L : ℝ) (v : Euclidean.Field d) : Physical.Field d :=
  periodize b (fun x => L • v (L • x))

theorem coeff_scaledField (b : Fin d → ℝ) (v : Euclidean.Field d) {L : ℝ} (hL : 0 < L)
    (support : ∀ x, x ∉ cell b → v (L • x) = 0) (k : Mode d) (i : Fin d) :
    Physical.coeff (scaledField b L v) k i =
      (L : ℂ) * ((L ^ d : ℝ)⁻¹ : ℝ) * 𝓕 (Euclidean.vectorComponent v i) (L⁻¹ • frequency k) := by
  convert fourierCoeff_scaled b (Euclidean.vectorComponent v i) hL (L : ℂ)
    (fun x hx => by simp [Euclidean.vectorComponent, support x hx]) k using 1
  unfold Physical.coeff
  congr 1
  funext x
  simp [scaledField, periodize, Euclidean.vectorComponent]

/-- The spatial quadratic stress is sampled from the original Euclidean
product. This uses the same location for both velocity factors. -/
theorem stress_scaledField (b : Fin d → ℝ) (v : Euclidean.Field d) {L : ℝ} (hL : 0 < L)
    (support : ∀ x, x ∉ cell b → v (L • x) = 0) (k : Mode d) (i j : Fin d) :
    UnitAddTorus.mFourierCoeff
      (fun x => ((scaledField b L v x i : ℝ) : ℂ) * ((scaledField b L v x j : ℝ) : ℂ)) k =
      (L : ℂ)^2 * ((L ^ d : ℝ)⁻¹ : ℝ) *
        𝓕 (fun x => Euclidean.vectorComponent v i x * Euclidean.vectorComponent v j x)
          (L⁻¹ • frequency k) := by
  convert fourierCoeff_scaled b (fun x => Euclidean.vectorComponent v i x * Euclidean.vectorComponent v j x)
    hL ((L : ℂ)^2) (fun x hx => by simp [Euclidean.vectorComponent, support x hx]) k using 1
  congr 1
  funext x
  simp [scaledField, periodize, Euclidean.vectorComponent]
  ring

/-- At every truncation, the initial state of the native projected ODE is
the scaled Euclidean transform sampled on the retained reciprocal lattice. -/
theorem galerkin_initial_samples (b : Fin d → ℝ) (v : Euclidean.Field d)
    {ν L : ℝ} (hL : 0 < L) (support : ∀ x, x ∉ cell b → v (L • x) = 0)
    (g : PeriodicGalerkinTower ν (Physical.coeff (scaledField b L v))) (N : ℕ) (k : Mode d) (i : Fin d) :
    g.coeff N 0 k i = if k ∈ unitModes d N then
      (L : ℂ) * ((L ^ d : ℝ)⁻¹ : ℝ) * 𝓕 (Euclidean.vectorComponent v i) (L⁻¹ • frequency k) else 0 := by
  rw [g.initial, coeff_scaledField b v hL support]

open Filter
open scoped Topology ContDiff

private theorem quotient_representative (b : Fin d → ℝ) (x : Periodic.Torus d) :
    Periodic.quotientPoint (representative b x) = x := by
  exact (UnitAddTorus.measurableEquivPiIoc b).symm_apply_apply x

private theorem quotient_continuous : Continuous (@Periodic.quotientPoint d) := by
  apply continuous_pi
  intro i
  exact (continuous_quotient_mk' : Continuous (fun t : ℝ => (t : UnitAddCircle))).comp
    (PiLp.continuous_apply 2 _ i)

private theorem local_lift {E : Type*} [Zero E] (b : Fin d → ℝ) (f : Euclidean.Space d → E)
    (hc : HasCompactSupport f)
    (inside : ∀ x ∈ tsupport f, ∀ i, x i ∈ Ioo (b i) (b i + 1))
    (x : Euclidean.Space d) :
    (∃ h : Euclidean.Space d, (fun z => periodize b f (Periodic.quotientPoint z)) =ᶠ[𝓝 x]
        fun z => f (z+h)) ∨
      (fun z => periodize b f (Periodic.quotientPoint z)) =ᶠ[𝓝 x] fun _ => 0 := by
  let S := Periodic.quotientPoint '' tsupport f
  by_cases hx : Periodic.quotientPoint x ∈ S
  · obtain ⟨y, hy, he⟩ := hx
    let h := y-x
    have qh : Periodic.quotientPoint h = 0 := by
      funext i
      simpa [h, Periodic.quotientPoint, sub_eq_zero] using congrFun he i
    have openCell : IsOpen {z : Euclidean.Space d | ∀ i, z i ∈ Ioo (b i) (b i + 1)} :=
      by
        simp only [ofPred_forall]
        exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
    have inn : ∀ᶠ z in 𝓝 x, ∀ i, (z+h) i ∈ Ioo (b i) (b i + 1) :=
      (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
        (openCell.mem_nhds (show ∀ i, (x+h) i ∈ _ from by simpa [h] using inside y hy))
    left
    refine ⟨h, inn.mono ?_⟩
    intro z hz
    have q : Periodic.quotientPoint (z+h) = Periodic.quotientPoint z := by
      funext i
      change ((z i + h i : ℝ) : UnitAddCircle) = (z i : UnitAddCircle)
      rw [AddCircle.coe_add, show (h i : UnitAddCircle) = 0 from congrFun qh i, add_zero]
    change periodize b f (Periodic.quotientPoint z) = f (z+h)
    rw [← q]
    exact congrArg f (representative_coe b (x := fun i => (z+h) i) (fun i => ⟨(hz i).1, (hz i).2.le⟩))
  · right
    have hs : IsClosed S := (hc.image quotient_continuous).isClosed
    filter_upwards [quotient_continuous.continuousAt.preimage_mem_nhds (hs.isOpen_compl.mem_nhds hx)]
      with z hz
    change f (representative b (Periodic.quotientPoint z)) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro mem
    exact hz ⟨_, mem, quotient_representative b _⟩

theorem smooth_periodize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Fin d → ℝ) (f : Euclidean.Space d → E) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (inside : ∀ x ∈ tsupport f, ∀ i, x i ∈ Ioo (b i) (b i + 1)) :
    ContDiff ℝ ∞ (fun x => periodize b f (Periodic.quotientPoint x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases local_lift b f hc inside x with ⟨h, he⟩ | he
  · exact (hf.comp (contDiff_id.add contDiff_const)).contDiffAt.congr_of_eventuallyEq he
  · exact contDiffAt_const.congr_of_eventuallyEq he

/-- Periodizing a supported field preserves its spatial integral exactly. -/
theorem integral_periodize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Fin d → ℝ) (f : Euclidean.Space d → E) (support : ∀ x, x ∉ cell b → f x = 0) :
    (∫ x, periodize b f x) = ∫ y, f y := by
  have circ : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa only [ENNReal.ofReal_one, one_smul] using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  have vol : (volume : Measure (Periodic.Torus d)) = Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle) := by
    change Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle)) = _
    rw [circ]
  have formula := UnitAddTorus.integral_preimage (periodize b f) b
  change (∫ x, periodize b f x ∂Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle)) = _ at formula
  rw [vol, formula,
    ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).measurableEmbedding f]
  let S := {x : Fin d → ℝ | ∀ i, x i ∈ Ioc (b i) (b i + 1)}
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
    (f := fun x => f (WithLp.toLp 2 x)) (fun x hx => support _ hx)]
  exact setIntegral_congr_fun (MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc))
    (fun x hx => congrArg f (representative_coe b hx))

private theorem component_derivative (v : Physical.Field d) (x : Euclidean.Space d) (j : Fin d)
    (hv : Differentiable ℝ (fun y => v (Periodic.quotientPoint y))) :
    Periodic.coordinateDerivative (fun z => v z j) j (Periodic.quotientPoint x) =
    (fderiv ℝ (fun y => v (Periodic.quotientPoint y)) x (Euclidean.basis j)) j := by
  have line : HasDerivAt (fun r : ℝ => x + r • Euclidean.basis j) (Euclidean.basis j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Euclidean.basis j)).const_add x
  have lifted (r : ℝ) : Periodic.quotientPoint (x+r • Euclidean.basis j) =
      Function.update (Periodic.quotientPoint x) j (Periodic.quotientPoint x j + (r : UnitAddCircle)) := by
    funext i
    by_cases h : i = j <;> simp [Periodic.quotientPoint, Euclidean.basis, h]
  unfold Periodic.coordinateDerivative
  simp_rw [← lifted]
  let pr := EuclideanSpace.proj (𝕜 := ℝ) j
  exact ((pr.hasFDerivAt.comp x (hv x).hasFDerivAt).comp_hasDerivAt_of_eq 0 line (by simp)).deriv

theorem divergence_periodize (b : Fin d → ℝ) (f : Euclidean.Field d)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (inside : ∀ x ∈ tsupport f, ∀ i, x i ∈ Ioo (b i) (b i + 1))
    (divfree : ∀ x, Euclidean.divergence f x = 0) :
    ∀ x, Periodic.divergence (periodize b f) x = 0 := by
  intro z
  let x := representative b z
  have qx : Periodic.quotientPoint x = z := quotient_representative b z
  rw [← qx]
  unfold Periodic.divergence
  have hd := (smooth_periodize b f hf hc inside).differentiable (by simp)
  simp_rw [component_derivative _ _ _ hd]
  rcases local_lift b f hc inside x with ⟨h, he⟩ | he
  · rw [he.fderiv_eq, fderiv_comp_add_right]
    exact divfree (x+h)
  · rw [he.fderiv_eq]
    simp

private theorem component_integral_zero (f : Euclidean.Field d)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hdiv : ∀ x, Euclidean.divergence f x = 0)
    (i : Fin d) : (∫ x, f x i) = 0 := by
  let pr (j : Fin d) := EuclideanSpace.proj (𝕜 := ℝ) j
  have HD := hf.differentiable (by simp)
  let grad (j : Fin d) (x : Euclidean.Space d) := (fderiv ℝ f x (Euclidean.basis j)) j
  have hgrad (j : Fin d) : Integrable (fun x : Euclidean.Space d => x i * grad j x) := by
    have sc : HasCompactSupport (grad j) :=
      (hc.fderiv ℝ).comp_left (g := fun D : Euclidean.Space d →L[ℝ] Euclidean.Space d =>
        (D (Euclidean.basis j)) j) rfl
    have cc : Continuous (grad j) := (pr j).continuous.comp
      ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact ((pr i).continuous.mul cc).integrable_of_hasCompactSupport sc.mul_left
  have hproj (j : Fin d) : Integrable (fun x => f x j) :=
    ((pr j).continuous.comp hf.continuous).integrable_of_hasCompactSupport
      (hc.comp_left (g := pr j) (map_zero _))
  have parts (j : Fin d) : (∫ x : Euclidean.Space d, x i * grad j x) =
      -∫ x, (Euclidean.basis j i) * f x j := by
    have der (x : Euclidean.Space d) : fderiv ℝ (fun y => f y j) x =
        (pr j).comp (fderiv ℝ f x) := ((pr j).hasFDerivAt.comp x (HD x).hasFDerivAt).fderiv
    have ibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := pr i) (g := fun x => f x j) (v := Euclidean.basis j)
    simp only [ContinuousLinearMap.fderiv, der, ContinuousLinearMap.comp_apply] at ibp
    apply ibp
    · exact (hproj j).const_mul _
    · exact hgrad j
    · exact ((pr i).continuous.mul ((pr j).continuous.comp hf.continuous)).integrable_of_hasCompactSupport
        ((hc.comp_left (g := pr j) (map_zero _)).mul_left)
    · exact fun _ _ => (pr i).differentiableAt
    · exact fun x _ => ((pr j).differentiableAt.comp x (HD x))
  have total : (∑ j, ∫ x : Euclidean.Space d, x i * grad j x) = 0 := by
    rw [← integral_finsetSum _ (fun j _ => hgrad j)]
    simp_rw [← Finset.mul_sum]
    change (∫ x : Euclidean.Space d, x i * Euclidean.divergence f x) = 0
    simp [hdiv]
  simp_rw [parts, integral_const_mul] at total
  simpa [Euclidean.basis, PiLp.single_apply] using total

/-- Smooth compactly supported solenoidal Euclidean data placed strictly inside
one cell give native admissible data, including the zero-mean condition. -/
theorem admissible_periodize (b : Fin d → ℝ) (f : Euclidean.Field d)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (inside : ∀ x ∈ tsupport f, ∀ i, x i ∈ Ioo (b i) (b i + 1))
    (divfree : ∀ x, Euclidean.divergence f x = 0) :
    Periodic.Admissible (periodize b f) := by
  refine ⟨smooth_periodize b f hf hc inside, divergence_periodize b f hf hc inside divfree, ?_⟩
  rw [integral_periodize b f (fun x hx => image_eq_zero_of_notMem_tsupport
    (fun mem => hx (fun i => ⟨(inside x mem i).1, (inside x mem i).2.le⟩)))]
  ext i
  have pr := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    (hf.continuous.integrable_of_hasCompactSupport (μ := volume) hc)
  simpa using pr.symm.trans (component_integral_zero f hf hc divfree i)

/-- The projectors in the native periodic and Euclidean equations agree at
the respective reciprocal lattice frequencies, including the zero-mode convention. -/
theorem leray_sample {α : ℝ} (hα : 0 < α) (k : Mode d) (z : Fin d → ℂ) (i : Fin d) :
    Euclidean.leray (α • frequency k) z i = lerayMode k z i := by
  classical
  by_cases hk : k = 0
  · subst k
    have zero : frequency (0 : Mode d) = 0 := by ext j; simp [frequency]
    simp [zero, Euclidean.leray, lerayMode]
  have hw : frequency k ≠ 0 := by
    intro eq
    apply hk
    funext j
    exact_mod_cast (show (k j : ℝ) = 0 from congrArg (fun x : Euclidean.Space d => x j) eq)
  have hnorm : ‖frequency k‖ ^ 2 = (latticeSq k : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [frequency, latticeSq]
  have hn : (latticeSq k : ℂ) ≠ 0 := by
    have pos := sq_pos_of_pos (norm_pos_iff.mpr hw)
    rw [hnorm] at pos
    exact_mod_cast (show latticeSq k ≠ 0 from by exact_mod_cast pos.ne')
  have ha : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  simp only [Euclidean.leray, smul_ne_zero hα.ne' hw, if_false, lerayMode, hk,
    norm_smul, Real.norm_eq_abs, abs_of_pos hα, mul_pow, hnorm, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_intCast]
  change _ - (↑(α * (k i : ℝ)) : ℂ) * (∑ j, (↑(α * (k j : ℝ)) : ℂ) * z j) / _ = _
  push_cast
  simp_rw [mul_assoc (α : ℂ), ← Finset.mul_sum]
  field_simp

/-- After truncation the actual Galerkin solution starts with the RHS
computed entirely from Euclidean Fourier samples, at the same viscosity. -/
theorem galerkin_initial_derivative (b : Fin d → ℝ) (v : Euclidean.Field d)
    {ν L : ℝ} (hL : 0 < L) (support : ∀ x, x ∉ cell b → v (L • x) = 0)
    (g : PeriodicGalerkinTower ν (Physical.coeff (scaledField b L v)))
    (N : ℕ) {k : Mode d} (hk : k ∈ unitModes d N) (i : Fin d) :
    HasDerivWithinAt (fun t => g.coeff N t k i)
      (periodicGalerkinRhs ν N (fun q j => if q ∈ unitModes d N then
        (L : ℂ) * ((L ^ d : ℝ)⁻¹ : ℝ) * 𝓕 (Euclidean.vectorComponent v j) (L⁻¹ • frequency q)
        else 0) k i) (Ici 0) 0 := by
  have eq := g.equation N 0 le_rfl k hk i
  have init := funext (fun q => funext (galerkin_initial_samples b v hL support g N q))
  rwa [init] at eq

theorem admissible_scaledField (b : Fin d → ℝ) (v : Euclidean.Datum d) {L : ℝ} (hL : 0 < L)
    (hc : HasCompactSupport ((v.value : Euclidean.Space d → Euclidean.Space d)))
    (inside : ∀ x ∈ tsupport (fun y : Euclidean.Space d => L • v.value (L • y)),
      ∀ i, x i ∈ Ioo (b i) (b i + 1)) :
    Periodic.Admissible (scaledField b L v.value) := by
  let D : Euclidean.Space d →L[ℝ] Euclidean.Space d := L • ContinuousLinearMap.id ℝ _
  have compact : HasCompactSupport (fun x : Euclidean.Space d => v.value (L • x)) :=
    hc.comp_homeomorph (Homeomorph.smul (isUnit_iff_ne_zero.mpr hL.ne').unit)
  let scaled := fun y : Euclidean.Space d => L • v.value (D y)
  have smooth : ContDiff ℝ ∞ scaled := by
    change ContDiff ℝ ∞ (fun y : Euclidean.Space d => L • v.value (D y))
    exact (contDiff_const (c := L)).smul ((v.value.smooth ⊤).comp D.contDiff)
  have cpt : HasCompactSupport scaled := compact.comp_left (g := fun w : Euclidean.Space d => L • w) (smul_zero _)
  change Periodic.Admissible (periodize b scaled)
  apply admissible_periodize b scaled smooth cpt inside
  intro x
  have derv := ((((v.value.smooth ⊤).differentiable (by simp) (D x)).hasFDerivAt.comp x D.hasFDerivAt).const_smul L).fderiv
  unfold Euclidean.divergence Euclidean.spatialDerivative
  change (∑ j, fderiv ℝ (fun y => L • v.value (D y)) x (Euclidean.basis j) j) = 0
  change fderiv ℝ (fun y => L • v.value (D y)) x = _ at derv
  rw [derv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, D, ContinuousLinearMap.id_apply,
    map_smul, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  change L * (L * Euclidean.divergence v.value (D x)) = 0
  simp [v.divergence_free]

/-- Every compactly supported Euclidean datum yields an admissible periodic
datum on all boxes wider than twice a support radius, rescaled to period one. -/
theorem admissible_on_large_boxes (v : Euclidean.Datum d)
    (hc : HasCompactSupport (v.value : Euclidean.Space d → Euclidean.Space d))
    {R L : ℝ} (hR : tsupport v.value ⊆ Metric.closedBall 0 R) (hL : 0 < L)
    (wide : 2*R < L) :
    Periodic.Admissible (scaledField (fun _ => -(1/2 : ℝ)) L v.value) := by
  apply admissible_scaledField _ v hL hc
  have bound : tsupport (fun y : Euclidean.Space d => L • v.value (L • y)) ⊆
      {x : Euclidean.Space d | L * ‖x‖ ≤ R} := by
    apply closure_minimal _ (isClosed_le (continuous_const.mul continuous_norm) continuous_const)
    intro x hx
    have mem : v.value (L • x) ≠ 0 := fun eq => hx (by simp [eq])
    have b := hR (subset_tsupport _ mem)
    simpa [Metric.mem_closedBall, dist_zero_right, norm_smul, abs_of_pos hL] using b
  intro x hx i
  have small : ‖x‖ < 1 / 2 := by
    have cut := bound hx
    change L * ‖x‖ ≤ R at cut
    nlinarith
  have hi := (PiLp.norm_apply_le (p := 2) x i).trans_lt small
  rw [Real.norm_eq_abs, abs_lt] at hi
  exact ⟨hi.1, by linarith [hi.2]⟩

/-- The full periodic drift symbol uses the Fourier coefficient of the
pointwise quadratic stress. It includes all input modes. -/
def periodicDrift (ν : ℝ) (u : Physical.Field d) (k : Mode d) (i : Fin d) : ℂ :=
  -((ν * (2 * Real.pi)^2 * (latticeSq k : ℝ) : ℝ) : ℂ) * Physical.coeff u k i -
    lerayMode k (fun m => ∑ j, ((2 * Real.pi : ℝ) : ℂ) * Complex.I * (k j : ℂ) *
      UnitAddTorus.mFourierCoeff (fun x => (u x j : ℂ) * (u x m : ℂ)) k) i

/-- The Euclidean viscous and projected transport multipliers acting on the
ordinary Fourier integrals of velocity and quadratic stress at cyclic frequency ξ. -/
def euclideanDrift (ν : ℝ) (v : Euclidean.Field d) (ξ : Euclidean.Space d) (i : Fin d) : ℂ :=
  -((ν * (2 * Real.pi)^2 * ‖ξ‖^2 : ℝ) : ℂ) * 𝓕 (Euclidean.vectorComponent v i) ξ -
    Euclidean.leray ξ (fun m => ∑ j, ((2 * Real.pi : ℝ) : ℂ) * Complex.I * (ξ j : ℂ) *
      𝓕 (fun x => Euclidean.vectorComponent v j x * Euclidean.vectorComponent v m x) ξ) i

private theorem leray_factor (k : Mode d) (c : ℂ) (z : Fin d → ℂ) (i : Fin d) :
    lerayMode k (fun j => c * z j) i = c * lerayMode k z i := by
  classical
  by_cases hk : k = 0
  · simp [lerayMode, hk]
  · simp only [lerayMode, if_neg hk]
    have sums : (∑ j, (k j : ℂ) * (c * z j)) = c * ∑ j, (k j : ℂ) * z j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [sums]
    ring

/-- On a box containing the support, the full projected physical drift
has the scaling L³/L^d at k/L. This compares the two stress Fourier
integrals directly, before any Galerkin or Friedrichs truncation. -/
theorem drift_scaledField (b : Fin d → ℝ) (v : Euclidean.Field d) (ν : ℝ)
    {L : ℝ} (hL : 0 < L) (support : ∀ x, x ∉ cell b → v (L • x) = 0) (k : Mode d) (i : Fin d) :
    periodicDrift ν (scaledField b L v) k i =
      ((L : ℂ)^3 * ((L ^ d : ℝ)⁻¹ : ℝ)) * euclideanDrift ν v (L⁻¹ • frequency k) i := by
  let ξ := L⁻¹ • frequency k
  let c : ℂ := (L : ℂ)^3 * ((L ^ d : ℝ)⁻¹ : ℝ)
  let flux := fun m : Fin d => ∑ j, ((2 * Real.pi : ℝ) : ℂ) * Complex.I * (ξ j : ℂ) *
    𝓕 (fun x => Euclidean.vectorComponent v j x * Euclidean.vectorComponent v m x) ξ
  have hn : ‖ξ‖ ^ 2 = L⁻¹ ^ 2 * (latticeSq k : ℝ) := by
    simp [ξ, norm_smul, Real.norm_eq_abs, mul_pow,
      EuclideanSpace.real_norm_sq_eq, latticeSq, frequency]
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have stress (m : Fin d) :
      (∑ j, ((2 * Real.pi : ℝ) : ℂ) * Complex.I * (k j : ℂ) * UnitAddTorus.mFourierCoeff
        (fun x => (scaledField b L v x j : ℂ) * (scaledField b L v x m : ℂ)) k) = c * flux m := by
    unfold flux
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [stress_scaledField b v hL support]
    change _ = c * (_ * (↑(L⁻¹ * (k j : ℝ)) : ℂ) * _)
    dsimp only [c, ξ]
    push_cast
    field_simp
  unfold periodicDrift euclideanDrift
  rw [coeff_scaledField b v hL support, funext stress, leray_factor, leray_sample (inv_pos.mpr hL)]
  change -_ * _ - c * lerayMode k flux i = c * (-((ν * (2*Real.pi)^2 * ‖ξ‖^2 : ℝ) : ℂ) * _ - lerayMode k flux i)
  rw [hn]
  dsimp only [c, ξ]
  push_cast
  field_simp

end
end PriorityBase.PeriodizedData
