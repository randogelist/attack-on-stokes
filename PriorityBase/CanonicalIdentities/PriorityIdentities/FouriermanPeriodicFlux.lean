import PriorityIdentities.FouriermanRestart
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
namespace Mejor.Fourierman
open UnitAddTorus MeasureTheory
open scoped InnerProductSpace Topology
variable {d : ℕ}
local notation "T" => UnitAddTorus (Fin d)
local notation "K" => Fin d → ℤ
local notation "V" => EuclideanSpace ℂ (Fin d)
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem restart_character_norm (k : K) (x : T) : ‖mFourier k x‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply, Circle.norm_coe, Finset.prod_const_one]

private theorem restart_coeff_component (u : C(T, V)) (j : Fin d) (k : K) :
    mFourierCoeff (fun x => u x j) k = mFourierCoeff (u : T → V) k j := by
  let e : V →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin d => ℂ) j
  have hi : Integrable (fun x : T => mFourier (-k) x • u x) :=
    ((mFourier (-k)).continuous.smul u.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact e.integral_comp_comm hi

private theorem restart_periodic_flux_row (u v : C(T, V)) (hu : Summable (fun k : K => ‖mFourierCoeff (u : T → V) k‖))
    (j : Fin d) (k : K) :
    HasSum (fun l : K => (mFourierCoeff (u : T → V) l j) • mFourierCoeff (v : T → V) (k - l))
      (mFourierCoeff (fun x : T => (u x j) • v x) k) := by
  let e : V →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin d => ℂ) j
  let U : C(T, ℂ) := ⟨fun x => u x j, e.continuous.comp u.continuous⟩
  let a (l : K) := mFourierCoeff (u : T → V) l j
  have ha : Summable (fun l => ‖a l‖) := (hu.mul_left ‖e‖).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun l => e.le_opNorm _)
  have he (l : K) : mFourierCoeff (U : T → ℂ) l = a l := restart_coeff_component u j l
  have hU : Summable (mFourierCoeff (U : T → ℂ)) := by
    apply Summable.of_norm
    simpa only [he] using ha
  let F (l : K) (x : T) := a l • (mFourier (-(k - l)) x • v x)
  have hc (l : K) : Continuous (F l) := (continuous_const (y := a l)).smul ((mFourier (-(k-l))).continuous.smul v.continuous)
  have hs (x : T) : HasSum (fun l => F l x) (mFourier (-k) x • ((u x j) • v x)) := by
    have h := (hasSum_mFourier_series_apply_of_summable hU x).smul_const (mFourier (-k) x • v x)
    rw [smul_comm (mFourier (-k) x) (u x j)]
    apply h.congr_fun
    intro l
    dsimp only [F]
    rw [he, show -(k - l) = l + (-k) by abel, mFourier_add]
    simp only [smul_eq_mul, smul_smul, mul_assoc]
  have hi := hasSum_integral_of_dominated_convergence (μ := (volume : Measure T))
    (fun l _ => ‖a l‖ * ‖v‖) (fun l => (hc l).aestronglyMeasurable)
    (fun l => Filter.Eventually.of_forall fun x => (by
      dsimp only [F]
      rw [norm_smul, norm_smul, restart_character_norm, one_mul]
      exact mul_le_mul_of_nonneg_left (v.norm_coe_le_norm x) (norm_nonneg _)))
    (Filter.Eventually.of_forall fun _ => ha.mul_right ‖v‖) (integrable_const _) (Filter.Eventually.of_forall hs)
  simpa only [F, integral_smul, mFourierCoeff, a] using hi

/-- The measured lattice amplitude of a continuous periodic velocity with
absolutely summable Fourier coefficients. -/
def fouriermanPeriodicAmplitude (u : C(T, V))
    (hu : Summable (fun k : K => ‖mFourierCoeff (u : T → V) k‖)) : Lp V 1 (Measure.count : Measure K) :=
  (integrable_count_iff.mpr hu).toL1 _

private theorem restart_periodic_amplitude_apply (u : C(T, V))
    (hu : Summable (fun k : K => ‖mFourierCoeff (u : T → V) k‖)) (k : K) :
    fouriermanPeriodicAmplitude u hu k = mFourierCoeff (u : T → V) k :=
  Measure.ae_count_iff.mp (integrable_count_iff.mpr hu).coeFn_toL1 k

/-- At every lattice mode the restart convolution is the heat-filtered
projection of the contracted Fourier coefficients of the physical flux. -/
theorem fourierman_periodic_physical_flux (u v : C(T, V))
    (hu : Summable (fun k : K => ‖mFourierCoeff (u : T → V) k‖))
    (hv : Summable (fun k : K => ‖mFourierCoeff (v : T → V) k‖)) {b : ℝ} (hb : 0 < b) (k : K) :
    let wave := fun l : K => fouriermanWave (fun j => (l j : ℝ))
    fouriermanHeatL1Bilinear Measure.count wave (measurable_of_countable _) b hb
      (fouriermanPeriodicAmplitude u hu) (fouriermanPeriodicAmplitude v hv) k =
      Real.exp (-b * ‖wave k‖ ^ 2) • (ℂ ∙ wave k)ᗮ.starProjection
        (Complex.I • ∑ j : Fin d, ((2 * Real.pi * k j : ℝ) : ℂ) •
          mFourierCoeff (fun x : T => (u x j) • v x) k) := by
  let wave := fun l : K => fouriermanWave (fun j => (l j : ℝ))
  have hs := Measure.ae_count_iff.mp (fourierman_heat_flux_rows Measure.count wave
    (measurable_of_countable _) (fouriermanPeriodicAmplitude u hu) (fouriermanPeriodicAmplitude v hv) hb) k
  have he (j : Fin d) : starRingEnd ℂ (wave k j) = ((2 * Real.pi * k j : ℝ) : ℂ) := by
    change starRingEnd ℂ ((2 * Real.pi : ℝ) • ((k j : ℝ) : ℂ)) = _
    rw [Complex.real_smul, ← Complex.ofReal_mul, Complex.conj_ofReal]
  have hr (j : Fin d) : (∫ l : K, (mFourierCoeff (u : T → V) l j) •
      mFourierCoeff (v : T → V) (k-l) ∂Measure.count) = mFourierCoeff (fun x : T => (u x j) • v x) k := by
    have H := restart_periodic_flux_row u v hu j k
    rw [integral_countable (integrable_count_iff.mpr H.summable.norm)]
    simpa only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul] using H.tsum_eq
  simpa only [restart_periodic_amplitude_apply, he, hr] using hs

/-- The j-th real coordinate flow on the unit torus. -/
def fouriermanTorusShift (j : Fin d) (t : ℝ) : T := Pi.single j (t : UnitAddCircle)


/-- D is the physical j-th coordinate derivative on the periodic lift of R. -/
def FouriermanTorusPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R D : C(T, E)) (j : Fin d) : Prop :=
  ∀ (x : T) (t : ℝ), HasDerivAt (fun s : ℝ => R (x + fouriermanTorusShift j s))
    (D (x + fouriermanTorusShift j t)) t

private theorem restart_character_shift (k : K) (j : Fin d) (t : ℝ) (x : T) :
    mFourier k (x + fouriermanTorusShift j t) = mFourier k x * fourier (k j) (t : UnitAddCircle) := by
  have hadd (n : ℤ) (a b : UnitAddCircle) : fourier n (a + b) = fourier n a * fourier n b := by
    simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fouriermanTorusShift, hadd, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single j]
  · rw [Pi.single_eq_same]
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl]
  · simp

private theorem restart_periodic_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (R D : C(T, E)) (j : Fin d) (k : K)
    (hd : FouriermanTorusPartial R D j) :
    mFourierCoeff (D : T → E) k = (2 * Real.pi * Complex.I * k j : ℂ) • mFourierCoeff (R : T → E) k := by
  let F (t : ℝ) (x : T) := mFourier (-k) x • R (x + fouriermanTorusShift j t)
  let F' (t : ℝ) (x : T) := mFourier (-k) x • D (x + fouriermanTorusShift j t)
  have hc (t : ℝ) : Continuous (F t) := (mFourier (-k)).continuous.smul
    (R.continuous.comp (continuous_id.add continuous_const))
  have hc' (t : ℝ) : Continuous (F' t) := (mFourier (-k)).continuous.smul
    (D.continuous.comp (continuous_id.add continuous_const))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure T))
    (x₀ := (0 : ℝ)) (F := F) (F' := F') (bound := fun _ => ‖D‖) (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (hc t).aestronglyMeasurable)
    ((hc 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hc' 0).aestronglyMeasurable (Filter.Eventually.of_forall fun x t _ => (by
      dsimp only [F']; rw [norm_smul, restart_character_norm, one_mul]; exact D.norm_coe_le_norm _))
    (integrable_const _) (Filter.Eventually.of_forall fun x t _ => (hd x t).const_smul (mFourier (-k) x))
  have transF (t : ℝ) : (∫ x, F t x) = fourier (k j) (t : UnitAddCircle) • mFourierCoeff (R : T → E) k := by
    unfold mFourierCoeff
    rw [← integral_add_right_eq_self (fun x : T => mFourier (-k) x • R x) (fouriermanTorusShift j t),
      ← integral_smul]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [F]
    rw [restart_character_shift, smul_smul]
    congr 1
    rw [Pi.neg_apply, mul_left_comm, ← fourier_add, add_neg_cancel, fourier_zero, mul_one]
  have hright := (hasDerivAt_fourier (1 : ℝ) (k j) 0).smul_const (mFourierCoeff (R : T → E) k)
  have he := (show HasDerivAt (fun t : ℝ => fourier (k j) (t : UnitAddCircle) • mFourierCoeff (R : T → E) k)
      (∫ x, F' 0 x) 0 by simpa only [transF] using h.2).unique hright
  simpa [F', fouriermanTorusShift, mFourierCoeff, fourier_eval_zero] using he

private theorem restart_coeff_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : Fin d → C(T, E)) (k : K) :
    mFourierCoeff (fun x : T => ∑ j, F j x) k = ∑ j, mFourierCoeff (F j : T → E) k := by
  simp only [mFourierCoeff, Finset.smul_sum]
  apply integral_finsetSum
  intro j _
  exact ((mFourier (-k)).continuous.smul (F j).continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The periodic restart operator computes the heat-filtered Leray projection
of the actual advection of v by a divergence-free u. -/
theorem fourierman_periodic_physical_advection (u v : C(T, V)) (Du Dv : Fin d → C(T, V))
    (hu : Summable (fun k : K => ‖mFourierCoeff (u : T → V) k‖))
    (hv : Summable (fun k : K => ‖mFourierCoeff (v : T → V) k‖))
    (hDu : ∀ j, FouriermanTorusPartial u (Du j) j) (hDv : ∀ j, FouriermanTorusPartial v (Dv j) j)
    (hsol : ∀ x : T, ∑ j, Du j x j = 0) {b : ℝ} (hb : 0 < b) (k : K) :
    let wave := fun l : K => fouriermanWave (fun j => (l j : ℝ))
    fouriermanHeatL1Bilinear Measure.count wave (measurable_of_countable _) b hb
      (fouriermanPeriodicAmplitude u hu) (fouriermanPeriodicAmplitude v hv) k =
      Real.exp (-b * ‖wave k‖ ^ 2) • (ℂ ∙ wave k)ᗮ.starProjection
        (mFourierCoeff (fun x : T => ∑ j, (u x j) • Dv j x) k) := by
  let e (j : Fin d) : V →L[ℝ] ℂ := (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin d => ℂ) j).restrictScalars ℝ
  let R (j : Fin d) : C(T, V) := ⟨fun x => (u x j) • v x,
    ((e j).continuous.comp u.continuous).smul v.continuous⟩
  let D (j : Fin d) : C(T, V) := ⟨fun x => (u x j) • Dv j x + (Du j x j) • v x,
    (((e j).continuous.comp u.continuous).smul (Dv j).continuous).add
      (((e j).continuous.comp (Du j).continuous).smul v.continuous)⟩
  have hd (j : Fin d) : FouriermanTorusPartial (R j) (D j) j := by
    intro x t
    exact (((e j).hasFDerivAt.comp_hasDerivAt t (hDu j x t)).smul (hDv j x t))
  have hs : (fun x : T => ∑ j, (u x j) • Dv j x) = fun x : T => ∑ j, D j x := by
    funext x
    change _ = ∑ j, ((u x j) • Dv j x + (Du j x j) • v x)
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, hsol, zero_smul, add_zero]
  have h := fourierman_periodic_physical_flux u v hu hv hb k
  have hm (j : Fin d) : mFourierCoeff (D j : T → V) k = Complex.I •
      ((2 * Real.pi * k j : ℝ) : ℂ) • mFourierCoeff (fun x : T => (u x j) • v x) k := by
    rw [restart_periodic_derivative (R j) (D j) j k (hd j), smul_smul]
    congr 1
    push_cast
    ring
  rw [hs, restart_coeff_sum]
  simpa only [hm, Finset.smul_sum] using h

private theorem restart_wave_entry (k : K) (j : Fin d) :
    fouriermanWave (fun i => (k i : ℝ)) j = ((2 * Real.pi * k j : ℝ) : ℂ) := by
  change (2 * Real.pi : ℝ) • ((k j : ℝ) : ℂ) = _
  rw [Complex.real_smul, ← Complex.ofReal_mul]

/-- At every mode the Fourier coefficient of a periodic pressure gradient is
parallel to the physical wavevector. -/
theorem fourierman_periodic_pressure_gradient (p : C(T, ℂ)) (g : C(T, V))
    (hg : ∀ j : Fin d, FouriermanTorusPartial p
      ⟨fun x => g x j, (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin d => ℂ) j).continuous.comp g.continuous⟩ j) (k : K) :
    mFourierCoeff (g : T → V) k = (Complex.I * mFourierCoeff (p : T → ℂ) k) •
      fouriermanWave (fun j => (k j : ℝ)) := by
  apply PiLp.ext
  intro j
  rw [← restart_coeff_component g j k]
  have h := restart_periodic_derivative p _ j k (hg j)
  change mFourierCoeff (fun x : T => g x j) k = _ at h
  rw [h]
  change _ = (Complex.I * mFourierCoeff (p : T → ℂ) k) * fouriermanWave (fun i => (k i : ℝ)) j
  rw [restart_wave_entry, smul_eq_mul]
  push_cast
  ring

private theorem restart_wave_sq (k : K) :
    ‖fouriermanWave (fun j => (k j : ℝ))‖ ^ 2 = ∑ j, (2 * Real.pi * k j) ^ 2 := by
  rw [fourierman_wave_norm, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (mul_pow _ _ _).symm

/-- Two physical differentiations along each coordinate give the exact
periodic Laplacian multiplier, including the zero mode. -/
theorem fourierman_periodic_laplacian (u : C(T, V)) (Du DDu : Fin d → C(T, V))
    (hDu : ∀ j, FouriermanTorusPartial u (Du j) j)
    (hDDu : ∀ j, FouriermanTorusPartial (Du j) (DDu j) j) (k : K) :
    mFourierCoeff (fun x : T => ∑ j, DDu j x) k =
      (-‖fouriermanWave (fun j => (k j : ℝ))‖ ^ 2 : ℝ) • mFourierCoeff (u : T → V) k := by
  rw [restart_coeff_sum]
  simp_rw [fun j => restart_periodic_derivative (Du j) (DDu j) j k (hDDu j),
    fun j => restart_periodic_derivative u (Du j) j k (hDu j), smul_smul]
  rw [← Finset.sum_smul, restart_wave_sq]
  have hs : ∀ j : Fin d, (2 * (Real.pi : ℂ) * Complex.I * k j) * (2 * (Real.pi : ℂ) * Complex.I * k j) =
      -((2 * Real.pi * k j : ℝ) ^ 2 : ℝ) := by
    intro j
    push_cast
    linear_combination (2 * (Real.pi : ℂ) * k j) ^ 2 * Complex.I_sq
  simp_rw [hs]
  rw [← Complex.coe_smul]
  norm_cast
  rw [Finset.sum_neg_distrib]

/-- Divergence-free physical periodic velocities are fixed by the Fourier
Leray projection at every mode. -/
theorem fourierman_periodic_solenoidal (u : C(T, V)) (Du : Fin d → C(T, V))
    (hDu : ∀ j, FouriermanTorusPartial u (Du j) j) (hsol : ∀ x : T, ∑ j, Du j x j = 0) (k : K) :
    (ℂ ∙ fouriermanWave (fun j => (k j : ℝ)))ᗮ.starProjection (mFourierCoeff (u : T → V) k) =
      mFourierCoeff (u : T → V) k := by
  let w := fouriermanWave (fun j => (k j : ℝ))
  let a := mFourierCoeff (u : T → V) k
  let e (j : Fin d) : V →L[ℝ] ℂ := (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin d => ℂ) j).restrictScalars ℝ
  let D (j : Fin d) : C(T, ℂ) := ⟨fun x => Du j x j, (e j).continuous.comp (Du j).continuous⟩
  have hc (j : Fin d) : mFourierCoeff (D j : T → ℂ) k = Complex.I * (a j * starRingEnd ℂ (w j)) := by
    let U : C(T, ℂ) := ⟨fun x => u x j, (e j).continuous.comp u.continuous⟩
    have hd : FouriermanTorusPartial U (D j) j :=
      fun x t => (e j).hasFDerivAt.comp_hasDerivAt t (hDu j x t)
    rw [restart_periodic_derivative U (D j) j k hd]
    change _ • mFourierCoeff (fun x : T => u x j) k = _
    rw [restart_coeff_component, smul_eq_mul]
    dsimp only [w, a]
    rw [restart_wave_entry, Complex.conj_ofReal]
    push_cast
    ring
  have hz : mFourierCoeff (fun x : T => ∑ j, D j x) k = 0 := by
    change mFourierCoeff (fun x : T => ∑ j, Du j x j) k = 0
    simp [hsol, mFourierCoeff]
  rw [restart_coeff_sum] at hz
  simp only [hc, ← Finset.mul_sum, mul_eq_zero, Complex.I_ne_zero, false_or] at hz
  apply Submodule.starProjection_eq_self_iff.mpr
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply]
  simpa only [RCLike.inner_apply] using hz

private def restartTorusCoeff (k : K) : C(T, V) →L[ℝ] V := by
  let W := mFourier (-k)
  have hi (u : C(T, V)) : Integrable (fun x => W x • u x) :=
    (W.continuous.smul u.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L : C(T, V) →ₗ[ℝ] V :=
    { toFun := fun u => mFourierCoeff (u : T → V) k
      map_add' := fun u v => by
        change (∫ x, W x • (u x + v x)) = _
        simp only [smul_add, integral_add (hi u) (hi v)]; rfl
      map_smul' := fun c u => by
        change (∫ x, W x • (c • u x)) = _
        simp_rw [smul_comm (W _) c, integral_smul]; rfl }
  apply L.mkContinuous 1
  intro u
  change ‖∫ x, W x • u x‖ ≤ 1 * ‖u‖
  calc
    _ ≤ ∫ x, ‖W x • u x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : T, ‖u‖ := integral_mono (hi u).norm (integrable_const _) fun x => by
      rw [norm_smul, show ‖W x‖ = 1 from restart_character_norm _ _, one_mul]
      exact u.norm_coe_le_norm _
    _ = _ := by simp

private theorem restart_pressure_killed (p : C(T, ℂ)) (g : C(T, V))
    (hg : ∀ j : Fin d, FouriermanTorusPartial p
      ⟨fun x => g x j, (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin d => ℂ) j).continuous.comp g.continuous⟩ j) (k : K) :
    (ℂ ∙ fouriermanWave (fun j => (k j : ℝ)))ᗮ.starProjection (mFourierCoeff (g : T → V) k) = 0 := by
  rw [fourierman_periodic_pressure_gradient p g hg k, map_smul]
  have h : (ℂ ∙ fouriermanWave (fun j => (k j : ℝ)))ᗮ.starProjection (fouriermanWave (fun j => (k j : ℝ))) = 0 := by
    apply (Submodule.starProjection_apply_eq_zero_iff _).2
    simp
  rw [h, smul_zero]

/-- Physical directional advection on the unit torus. -/
def fouriermanTorusAdvection (u : C(T, V)) (Du : Fin d → C(T, V)) : C(T, V) :=
  ⟨fun x => ∑ j, (u x j) • Du j x, continuous_finsetSum _ fun j _ =>
    ((PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin d => ℂ) j).continuous.comp u.continuous).smul (Du j).continuous⟩

private theorem restart_periodic_momentum (u ut : C(T, V)) (p : C(T, ℂ)) (g : C(T, V))
    (Du DDu : Fin d → C(T, V)) (ν : ℝ)
    (hDu : ∀ j, FouriermanTorusPartial u (Du j) j)
    (hDDu : ∀ j, FouriermanTorusPartial (Du j) (DDu j) j)
    (hsol : ∀ x : T, ∑ j, Du j x j = 0)
    (hg : ∀ j : Fin d, FouriermanTorusPartial p
      ⟨fun x => g x j, (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin d => ℂ) j).continuous.comp g.continuous⟩ j)
    (hm : ∀ x, ut x + (∑ j, (u x j) • Du j x) + g x = ν • ∑ j, DDu j x) (k : K) :
    let w := fouriermanWave (fun j => (k j : ℝ))
    let P := (ℂ ∙ w)ᗮ.starProjection
    P (restartTorusCoeff k ut) = (-(ν * ‖w‖ ^ 2)) • (restartTorusCoeff k u) -
      P (restartTorusCoeff k (fouriermanTorusAdvection u Du)) := by
  let w := fouriermanWave (fun j => (k j : ℝ))
  let P := (ℂ ∙ w)ᗮ.starProjection
  let Δ : C(T, V) := ⟨fun x => ∑ j, DDu j x, continuous_finsetSum _ fun j _ => (DDu j).continuous⟩
  have he : ut + fouriermanTorusAdvection u Du + g = ν • Δ := ContinuousMap.ext hm
  have h := congrArg (fun v => P (restartTorusCoeff k v)) he
  simp only [map_add, map_smul, ContinuousLinearMap.map_smul_of_tower] at h
  have hG : P (restartTorusCoeff k g) = 0 := restart_pressure_killed p g hg k
  have hΔ : restartTorusCoeff k Δ = (-‖w‖ ^ 2 : ℝ) • restartTorusCoeff k u :=
    fourierman_periodic_laplacian u Du DDu hDu hDDu k
  have hU : P (restartTorusCoeff k u) = restartTorusCoeff k u := fourierman_periodic_solenoidal u Du hDu hsol k
  rw [hG, add_zero, hΔ, ContinuousLinearMap.map_smul_of_tower, hU, smul_smul, mul_neg] at h
  exact eq_sub_of_add_eq h

private theorem restart_mode_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a t c : ℝ} (z N : ℝ → E) (hd : ∀ r ∈ Set.uIcc a t, HasDerivAt z ((-c) • z r - N r) r)
    (hc : ContinuousOn N (Set.uIcc a t)) :
    z t = Real.exp (-(c * (t-a))) • z a - ∫ r in a..t, Real.exp (-(c * (t-r))) • N r := by
  let H (r : ℝ) := Real.exp (-(c * (t-r)))
  have he (r : ℝ) : HasDerivAt H (H r * c) r := by
    have := ((((hasDerivAt_const r t).sub (hasDerivAt_id r)).const_mul c).neg).exp
    simpa [H] using this
  have hh : Continuous H := by unfold H; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r => H r • z r) (f' := fun r => -(H r • N r)) (fun r hr => (by
      have hp := (he r).smul (hd r hr)
      have e : H r • ((-c) • z r - N r) + (H r * c) • z r = -(H r • N r) := by
        rw [smul_sub, smul_smul, mul_neg, neg_smul]
        abel
      rw [e] at hp
      exact hp)) (hh.continuousOn.smul hc).neg.intervalIntegrable
  rw [intervalIntegral.integral_neg, show H t = 1 by simp [H], one_smul] at h
  change z t = H a • z a - ∫ r in a..t, H r • N r
  simpa only [sub_eq_add_neg, add_comm] using (eq_sub_iff_add_eq.mp h).symm

/-- Integrating the classical periodic momentum equation on a compact front
interval gives the restart Duhamel formula mode by mode. The hypotheses are
on the original velocity, pressure and their physical derivatives. -/
theorem fourierman_periodic_front_duhamel {a t ν : ℝ} (hat : a ≤ t) (hν : 0 < ν)
    (u ut : ℝ → C(T, V)) (p : ℝ → C(T, ℂ)) (g : ℝ → C(T, V))
    (Du DDu : ℝ → Fin d → C(T, V))
    (hcoeff : ∀ r ∈ Set.Ioo a t, Summable (fun k : K => ‖mFourierCoeff (u r : T → V) k‖))
    (htime : ∀ r ∈ Set.Icc a t, HasDerivAt u (ut r) r)
    (hN : ContinuousOn (fun r => fouriermanTorusAdvection (u r) (Du r)) (Set.Icc a t))
    (hDu : ∀ r ∈ Set.Icc a t, ∀ j, FouriermanTorusPartial (u r) (Du r j) j)
    (hDDu : ∀ r ∈ Set.Icc a t, ∀ j, FouriermanTorusPartial (Du r j) (DDu r j) j)
    (hsol : ∀ r ∈ Set.Icc a t, ∀ x : T, ∑ j, Du r j x j = 0)
    (hg : ∀ r ∈ Set.Icc a t, ∀ j : Fin d, FouriermanTorusPartial (p r)
      ⟨fun x => g r x j, (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin d => ℂ) j).continuous.comp (g r).continuous⟩ j)
    (hm : ∀ r ∈ Set.Icc a t, ∀ x, ut r x + (∑ j, (u r x j) • Du r j x) + g r x = ν • ∑ j, DDu r j x)
    (k : K) :
    let wave := fun l : K => fouriermanWave (fun j => (l j : ℝ))
    mFourierCoeff (u t : T → V) k = Real.exp (-(ν * (t-a) * ‖wave k‖ ^ 2)) • mFourierCoeff (u a : T → V) k -
      ∫ r in a..t, if hr : r ∈ Set.Ioo a t then
        let f := fouriermanPeriodicAmplitude (u r) (hcoeff r hr)
        fouriermanHeatL1Bilinear Measure.count wave (measurable_of_countable _)
          (ν * (t-r)) (mul_pos hν (sub_pos.mpr hr.2)) f f k else 0 := by
  let wave := fun l : K => fouriermanWave (fun j => (l j : ℝ))
  let P := (ℂ ∙ wave k)ᗮ.starProjection.restrictScalars ℝ
  let L := P.comp (restartTorusCoeff k)
  let N (r : ℝ) := L (fouriermanTorusAdvection (u r) (Du r))
  let z (r : ℝ) := L (u r)
  have he (r : ℝ) (hr : r ∈ Set.Icc a t) : z r = mFourierCoeff (u r : T → V) k :=
    fourierman_periodic_solenoidal (u r) (Du r) (hDu r hr) (hsol r hr) k
  have hd (r : ℝ) (hr : r ∈ Set.uIcc a t) :
      HasDerivAt z ((-(ν * ‖wave k‖ ^ 2)) • z r - N r) r := by
    rw [Set.uIcc_of_le hat] at hr
    apply (L.hasFDerivAt.comp_hasDerivAt r (htime r hr)).congr_deriv
    rw [he r hr]
    exact restart_periodic_momentum (u r) (ut r) (p r) (g r) (Du r) (DDu r) ν
      (hDu r hr) (hDDu r hr) (hsol r hr) (hg r hr) (hm r hr) k
  have hc : ContinuousOn N (Set.uIcc a t) := by
    rw [Set.uIcc_of_le hat]
    exact L.continuous.comp_continuousOn hN
  have eqn := restart_mode_integral z N hd hc
  rw [he t ⟨hat, le_rfl⟩, he a ⟨le_rfl, hat⟩] at eqn
  dsimp only
  rw [eqn]
  congr 1
  · congr 2
    dsimp only [wave]
    ring
  · apply intervalIntegral.integral_congr_Ioo_of_le hat
    intro r hr
    dsimp only
    simp only [dif_pos hr]
    have h := fourierman_periodic_physical_advection (u r) (u r) (Du r) (Du r)
      (hcoeff r hr) (hcoeff r hr) (hDu r (Set.Ioo_subset_Icc_self hr)) (hDu r (Set.Ioo_subset_Icc_self hr))
      (hsol r (Set.Ioo_subset_Icc_self hr)) (mul_pos hν (sub_pos.mpr hr.2)) k
    rw [h]
    change Real.exp (-(ν * ‖wave k‖ ^ 2 * (t - r))) • N r = Real.exp (-(ν * (t-r)) * ‖wave k‖ ^ 2) • N r
    congr 2
    ring

end Mejor.Fourierman
end

#print axioms Mejor.Fourierman.fourierman_periodic_physical_advection
#print axioms Mejor.Fourierman.fourierman_periodic_front_duhamel
