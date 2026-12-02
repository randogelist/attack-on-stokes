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


local notation "Freq" => Lp V 1 (Measure.count : Measure K)

private theorem restart_lattice_norm (f : Freq) : ‖f‖ = ∑' k : K, ‖f k‖ := by
  rw [L1.norm_eq_integral_norm, integral_countable (L1.integrable_coeFn f).norm]
  simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]

private def restartLatticeEval (k : K) : Freq →L[ℝ] V := by
  let L : Freq →ₗ[ℝ] V :=
    { toFun := fun f => f k
      map_add' := fun f g => Measure.ae_count_iff.mp (Lp.coeFn_add f g) k
      map_smul' := fun c f => Measure.ae_count_iff.mp (Lp.coeFn_smul c f) k }
  apply L.mkContinuous 1
  intro f
  rw [one_mul, restart_lattice_norm]
  exact (integrable_count_iff.mp (L1.integrable_coeFn f)).le_tsum k (fun j _ => norm_nonneg _)

/-- Continuity of individual lattice modes and a common summable bound give
continuity in the measured Fourier L¹ norm. -/
private theorem restart_lattice_continuous {S : Type*} [TopologicalSpace S] (f : S → Freq)
    {c : K → ℝ} (hc : Summable c) (hb : ∀ t k, ‖f t k‖ ≤ c k)
    (ht : ∀ k, Continuous (fun t => f t k)) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have H : Continuous (fun r : S => ∑' k : K, ‖f r k - f t k‖) := continuous_tsum (fun k : K => ((ht k).sub continuous_const).norm :
    ∀ k, Continuous (fun r : S => ‖f r k - f t k‖)) (hc.add hc) (fun k r => (by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add (hb r k) (hb t k))))
  have he (r : S) : ‖f r - f t‖ = ∑' k : K, ‖f r k - f t k‖ := by
    rw [restart_lattice_norm]
    exact tsum_congr fun k => congrArg norm (Measure.ae_count_iff.mp (Lp.coeFn_sub (f r) (f t)) k)
  simp_rw [he]
  simpa only [sub_self, norm_zero, tsum_zero] using (H.continuousAt (x := t)).tendsto

/-- Weighted Fourier trajectory of an ordinary periodic velocity on a compact
window with a summable envelope for its coefficients. -/
theorem fourierman_periodic_front_path {b : ℝ} (hb : 0 ≤ b) (u : ℝ → C(T, V))
    (hu : ContinuousOn u (Set.Ioc 0 b)) {c : K → ℝ} (hc : Summable c) (hc₀ : ∀ k, 0 ≤ c k)
    (hbound : ∀ r ∈ Set.Ioc 0 b, ∀ k : K, ‖mFourierCoeff (u r : T → V) k‖ ≤ c k) :
    ∃ W : FouriermanPath b Freq, ‖W‖ ≤ b ^ (1 / 4 : ℝ) * ∑' k, c k ∧
      ∀ r : Set.Ioc (0 : ℝ) b, fouriermanUnweight W r.val =
        fouriermanPeriodicAmplitude (u r) (hc.of_nonneg_of_le (fun _ => norm_nonneg _) (hbound r r.property)) := by
  let S := Set.Ioc (0 : ℝ) b
  let F (r : S) := fouriermanPeriodicAmplitude (u r) (hc.of_nonneg_of_le (fun _ => norm_nonneg _) (hbound r r.property))
  have he (r : S) (k : K) : F r k = mFourierCoeff (u r : T → V) k :=
    Measure.ae_count_iff.mp (integrable_count_iff.mpr (hc.of_nonneg_of_le (fun _ => norm_nonneg _) (hbound r r.property))).coeFn_toL1 k
  have H (r : S) (k : K) : ‖F r k‖ ≤ c k := by rw [he]; exact hbound r r.property k
  have hF : Continuous F := by
    apply restart_lattice_continuous F hc H
    intro k
    simp_rw [he]
    exact (restartTorusCoeff k).continuous.comp (continuousOn_iff_continuous_domRestrict.mp hu)
  have hcSum : 0 ≤ ∑' k, c k := tsum_nonneg hc₀
  let C := b ^ (1 / 4 : ℝ) * ∑' k, c k
  let G (r : S) := r.val ^ (1 / 4 : ℝ) • F r
  have hG : Continuous G := (continuous_subtype_val.rpow_const (fun _ => Or.inr (by norm_num))).smul hF
  have hn (r : S) : ‖G r‖ ≤ C := by
    dsimp only [G, C]
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg r.property.1.le _), restart_lattice_norm]
    exact mul_le_mul (Real.rpow_le_rpow r.property.1.le r.property.2 (by norm_num))
      ((integrable_count_iff.mp (L1.integrable_coeFn (F r))).tsum_le_tsum (H r) hc)
      (tsum_nonneg (fun _ => norm_nonneg _)) (Real.rpow_nonneg hb _)
  let W := BoundedContinuousFunction.ofNormedAddCommGroup G hG C hn
  refine ⟨W, (BoundedContinuousFunction.norm_le (mul_nonneg (Real.rpow_nonneg hb _) hcSum)).2 hn, ?_⟩
  intro r
  rw [fouriermanUnweight, dif_pos r.property]
  change r.val ^ (-(1 / 4 : ℝ)) • r.val ^ (1 / 4 : ℝ) • F r = F r
  rw [smul_smul, ← Real.rpow_add r.property.1, neg_add_cancel, Real.rpow_zero, one_smul]

/-- A periodic classical solution agrees, mode by mode, with the weighted
restart throughout their common compact interval. Time is measured
from the chosen restart slice. -/
theorem fourierman_periodic_front_overlap {b h ν M : ℝ} (hb : 0 ≤ b) (hbh : b ≤ h) (hν : 0 < ν)
    (u ut : ℝ → C(T, V)) (p : ℝ → C(T, ℂ)) (g : ℝ → C(T, V)) (Du DDu : ℝ → Fin d → C(T, V))
    {c : K → ℝ} (hc : Summable c) (hc₀ : ∀ k, 0 ≤ c k)
    (hbound : ∀ r ∈ Set.Icc 0 b, ∀ k : K, ‖mFourierCoeff (u r : T → V) k‖ ≤ c k)
    (htime : ∀ r ∈ Set.Icc 0 b, HasDerivAt u (ut r) r)
    (hN : ContinuousOn (fun r => fouriermanTorusAdvection (u r) (Du r)) (Set.Icc 0 b))
    (hDu : ∀ r ∈ Set.Icc 0 b, ∀ j, FouriermanTorusPartial (u r) (Du r j) j)
    (hDDu : ∀ r ∈ Set.Icc 0 b, ∀ j, FouriermanTorusPartial (Du r j) (DDu r j) j)
    (hsol : ∀ r ∈ Set.Icc 0 b, ∀ x : T, ∑ j, Du r j x j = 0)
    (hg : ∀ r ∈ Set.Icc 0 b, ∀ j : Fin d, FouriermanTorusPartial (p r)
      ⟨fun x => g r x j, (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin d => ℂ) j).continuous.comp (g r).continuous⟩ j)
    (hm : ∀ r ∈ Set.Icc 0 b, ∀ x, ut r x + (∑ j, (u r x j) • Du r j x) + g r x = ν • ∑ j, DDu r j x)
    (A U : FouriermanPath h Freq) (hA : ‖A‖ ≤ M) (hU : ‖U‖ ≤ 2*M)
    (hsmall : (b ^ (1 / 4 : ℝ) / Real.sqrt ν * Real.pi) * M ≤ 1 / 8)
    (hfree : ∀ t : Set.Ioc (0 : ℝ) h, ∀ k : K, A t k = t.val ^ (1 / 4 : ℝ) •
      (Real.exp (-(ν * t * ‖fouriermanWave (fun j => (k j : ℝ))‖ ^ 2)) • mFourierCoeff (u 0 : T → V) k))
    (hfix : U = A - fouriermanPathDuhamel Measure.count (fun k : K => fouriermanWave (fun j => (k j : ℝ)))
      (measurable_of_countable _) hν (hb.trans hbh) U U) :
    ∀ t ∈ Set.Ioc (0 : ℝ) b, ∀ k : K, fouriermanUnweight U t k = mFourierCoeff (u t : T → V) k := by
  let wave := fun k : K => fouriermanWave (fun j => (k j : ℝ))
  have hs (r : ℝ) (hr : r ∈ Set.Ioc 0 b) := hc.of_nonneg_of_le (fun _ => norm_nonneg _) (hbound r ⟨hr.1.le, hr.2⟩)
  have huc : ContinuousOn u (Set.Ioc 0 b) := fun r hr => (htime r ⟨hr.1.le, hr.2⟩).continuousAt.continuousWithinAt
  obtain ⟨W, _, hWv⟩ := fourierman_periodic_front_path hb u huc hc hc₀ (fun r hr => hbound r ⟨hr.1.le, hr.2⟩)
  have he (r : ℝ) (hr : r ∈ Set.Ioc 0 b) : fouriermanUnweight W r = fouriermanPeriodicAmplitude (u r) (hs r hr) :=
    hWv ⟨r, hr⟩
  have hmode (r : ℝ) (hr : r ∈ Set.Ioc 0 b) (k : K) :
      fouriermanUnweight W r k = mFourierCoeff (u r : T → V) k := by
    rw [he r hr]
    exact Measure.ae_count_iff.mp (integrable_count_iff.mpr (hs r hr)).coeFn_toL1 k
  have wfix : W = fouriermanPathRestrict hbh A - fouriermanPathDuhamel Measure.count wave
      (measurable_of_countable _) hν hb W W := by
    apply (fourierman_mild_iff_elapsed Measure.count wave (measurable_of_countable _) hν hb _ _).2
    intro t
    let J := fouriermanLaggedConvection Measure.count wave (measurable_of_countable _) hν t.val
      (fouriermanUnweight W) (fouriermanUnweight W)
    have hJ : IntervalIntegrable J volume 0 t.val :=
      (fourierman_elapsed_duhamel Measure.count wave (measurable_of_countable _) hν hb W W t).1
    apply Lp.ext
    apply Measure.ae_count_iff.mpr
    intro k
    let E := restartLatticeEval (d := d) k
    change E (fouriermanUnweight W t.val) = E (fouriermanUnweight (fouriermanPathRestrict hbh A) t.val - ∫ r in (0 : ℝ)..t.val, J r)
    rw [map_sub, ← E.intervalIntegral_comp_comm hJ]
    have ht' : t.val ∈ Set.Ioc (0 : ℝ) h := ⟨t.property.1, t.property.2.trans hbh⟩
    have heat : E (fouriermanUnweight (fouriermanPathRestrict hbh A) t.val) =
        Real.exp (-(ν*t.val*‖wave k‖^2)) • mFourierCoeff (u 0 : T → V) k := by
      rw [fouriermanUnweight, dif_pos t.property, map_smul]
      change _ • A ⟨t.val, ht'⟩ k = _
      rw [hfree, smul_smul, ← Real.rpow_add t.property.1, neg_add_cancel, Real.rpow_zero, one_smul]
    rw [heat, show E (fouriermanUnweight W t.val) = _ from hmode t t.property k]
    have sub : Set.Icc 0 t.val ⊆ Set.Icc 0 b := Set.Icc_subset_Icc_right t.property.2
    have htI (r : ℝ) (hr : r ∈ Set.Ioo 0 t.val) : r ∈ Set.Ioc 0 b := ⟨hr.1, hr.2.le.trans t.property.2⟩
    have hphys := fourierman_periodic_front_duhamel t.property.1.le hν u ut p g Du DDu
      (fun r hr => hs r (htI r hr)) (fun r hr => htime r (sub hr)) (hN.mono sub)
      (fun r hr => hDu r (sub hr)) (fun r hr => hDDu r (sub hr))
      (fun r hr => hsol r (sub hr)) (fun r hr => hg r (sub hr)) (fun r hr => hm r (sub hr)) k
    dsimp only at hphys
    rw [sub_zero] at hphys
    rw [hphys]
    congr 1
    apply intervalIntegral.integral_congr_Ioo_of_le t.property.1.le
    intro r hr
    dsimp only
    rw [dif_pos hr]
    dsimp only [J]
    rw [fouriermanLaggedConvection, dif_pos hr.2, he r (htI r hr)]
    rfl
  let q (r : ℝ) := r ^ (1 / 4 : ℝ) * ∑' k : K, ‖mFourierCoeff (u r : T → V) k‖
  have hcq : ContinuousOn q (Set.Icc 0 b) := by
    have hu : ContinuousOn u (Set.Icc 0 b) := fun r hr => (htime r hr).continuousAt.continuousWithinAt
    apply (Real.continuous_rpow_const (by norm_num : 0 ≤ (1/4:ℝ))).continuousOn.mul
    apply continuousOn_tsum (u := c) _ hc
    · intro k r hr
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hbound r hr k
    · intro k
      exact ((restartTorusCoeff k).continuous.comp_continuousOn hu).norm
  have hq (t : Set.Ioc (0 : ℝ) b) : q t.val = ‖W t‖ := by
    have ht : W t = t.val ^ (1/4:ℝ) • fouriermanUnweight W t.val := by
      rw [fouriermanUnweight, dif_pos t.property, smul_smul, ← Real.rpow_add t.property.1,
        add_neg_cancel, Real.rpow_zero, one_smul]
    rw [ht, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg t.property.1.le _), restart_lattice_norm]
    dsimp only [q]
    simp_rw [hmode t t.property]
  have eqW : W = fouriermanPathRestrict hbh U :=
    fourierman_mild_unique_of_zero_trace Measure.count wave (measurable_of_countable _) hν hb
      (fouriermanPathRestrict hbh A) (fouriermanPathRestrict hbh U) W
      ((fourierman_restrict_norm hbh A).trans hA) ((fourierman_restrict_norm hbh U).trans hU)
      hsmall (congrArg (fouriermanPathRestrict hbh) hfix) wfix q hcq (by simp [q]) hq
  intro t ht k
  have hh : t ∈ Set.Ioc 0 h := ⟨ht.1, ht.2.trans hbh⟩
  have eq : fouriermanUnweight W t = fouriermanUnweight U t := by
    rw [eqW, fouriermanUnweight, dif_pos ht, fouriermanUnweight, dif_pos hh]
    rfl
  rw [← eq, hmode t ht]


private theorem restart_periodic_synthesis (u : C(T, V)) (f : Freq)
    (hf : ∀ k : K, f k = mFourierCoeff (u : T → V) k) (x : T) :
    HasSum (fun k : K => mFourier k x • f k) (u x) := by
  let F (k : K) := mFourier k x • f k
  have hn := integrable_count_iff.mp (L1.integrable_coeFn f)
  have hs : Summable F := hn.of_norm_bounded (fun k => by
    dsimp only [F]; rw [norm_smul, restart_character_norm, one_mul])
  suffices he : ∑' k, F k = u x by exact he ▸ hs.hasSum
  apply PiLp.ext
  intro j
  let e : V →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin d => ℂ) j
  let U : C(T, ℂ) := ⟨fun y => u y j, e.continuous.comp u.continuous⟩
  have ha (k : K) : mFourierCoeff (U : T → ℂ) k = f k j := by rw [hf]; exact restart_coeff_component u j k
  have hU : Summable (mFourierCoeff (U : T → ℂ)) := (hn.mul_left ‖e‖).of_norm_bounded (fun k => by rw [ha]; exact e.le_opNorm _)
  have hx := hasSum_mFourier_series_apply_of_summable hU x
  apply (e.hasSum hs.hasSum).unique
  exact hx.congr_fun (fun k => by
    change mFourier k x * f k j = mFourierCoeff (U : T → ℂ) k * mFourier k x
    rw [ha, mul_comm])

/-- The budget-controlled periodic restart reconstructs the original physical
velocity throughout the intersection of its lifespan and the classical front
window. The coefficients on the compact front have a summable envelope. -/
theorem fourierman_periodic_restart_on_front {b ν : ℝ} (hb : 0 ≤ b) (hν : 0 < ν)
    (u ut : ℝ → C(T, V)) (p : ℝ → C(T, ℂ)) (g : ℝ → C(T, V)) (Du DDu : ℝ → Fin d → C(T, V))
    {c : K → ℝ} (hc : Summable c) (hc₀ : ∀ k, 0 ≤ c k)
    (hbound : ∀ r ∈ Set.Icc 0 b, ∀ k : K, ‖mFourierCoeff (u r : T → V) k‖ ≤ c k)
    (htime : ∀ r ∈ Set.Icc 0 b, HasDerivAt u (ut r) r)
    (hN : ContinuousOn (fun r => fouriermanTorusAdvection (u r) (Du r)) (Set.Icc 0 b))
    (hDu : ∀ r ∈ Set.Icc 0 b, ∀ j, FouriermanTorusPartial (u r) (Du r j) j)
    (hDDu : ∀ r ∈ Set.Icc 0 b, ∀ j, FouriermanTorusPartial (Du r j) (DDu r j) j)
    (hsol : ∀ r ∈ Set.Icc 0 b, ∀ x : T, ∑ j, Du r j x j = 0)
    (hg : ∀ r ∈ Set.Icc 0 b, ∀ j : Fin d, FouriermanTorusPartial (p r)
      ⟨fun x => g r x j, (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin d => ℂ) j).continuous.comp (g r).continuous⟩ j)
    (hm : ∀ r ∈ Set.Icc 0 b, ∀ x, ut r x + (∑ j, (u r x j) • Du r j x) + g r x = ν • ∑ j, DDu r j x)
    (hzero : mFourierCoeff (u 0 : T → V) 0 = 0)
    (hQ : Summable (fun k : K => fouriermanLatticeLength k ^ (d-1) * ‖mFourierCoeff (u 0 : T → V) k‖ ^ 2)) :
    let f := mFourierCoeff (u 0 : T → V)
    let Q := ∑' k : K, fouriermanLatticeLength k ^ (d-1) * ‖f k‖ ^ 2
    let M := fouriermanSliceSize (2*d*(3:ℝ)^(d-1)) ν Q
    let h := fouriermanRestartTime ν M
    let wave := fun k : K => fouriermanWave (fun j => (k j : ℝ))
    ∃ A U : FouriermanPath h Freq, ‖A‖ ≤ M ∧ ‖U‖ ≤ 2*M ∧
      (∀ t : Set.Ioc (0 : ℝ) h, ∀ k : K, A t k = t.val^(1/4:ℝ) • (Real.exp (-(ν*t*‖wave k‖^2)) • f k)) ∧
      U = A - fouriermanPathDuhamel (h := h) Measure.count wave (measurable_of_countable _) hν
        (fourierman_restart_time_pos hν (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).le U U ∧
      ∀ t ∈ Set.Ioc 0 (min b h), ∀ x : T,
        HasSum (fun k : K => mFourier k x • fouriermanUnweight U t k) (u t x) := by
  let f := mFourierCoeff (u 0 : T → V)
  let Q := ∑' k : K, fouriermanLatticeLength k ^ (d-1) * ‖f k‖ ^ 2
  let M := fouriermanSliceSize (2*d*(3:ℝ)^(d-1)) ν Q
  let h := fouriermanRestartTime ν M
  have hM : 0 ≤ M := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hh : 0 ≤ h := (fourierman_restart_time_pos hν hM).le
  obtain ⟨A, hA, heat, U, ⟨hU, hfix⟩, _⟩ := fourierman_periodic_restart hν f hzero hQ
  have heat' := fun t => Measure.ae_count_iff.mp (heat t)
  refine ⟨A, U, hA, hU, heat', hfix, ?_⟩
  let z := min b h
  have hz : 0 ≤ z := le_min hb hh
  have sub : Set.Icc 0 z ⊆ Set.Icc 0 b := Set.Icc_subset_Icc_right (min_le_left _ _)
  have hsmall : (z ^ (1 / 4 : ℝ) / Real.sqrt ν * Real.pi) * M ≤ 1 / 8 := by
    refine le_trans ?_ (fourierman_restart_time_small hν hM)
    change _ ≤ (h ^ (1/4:ℝ) / Real.sqrt ν * Real.pi) * M
    gcongr <;> first | exact hz | exact min_le_right _ _
  have he := fourierman_periodic_front_overlap hz (min_le_right b h) hν u ut p g Du DDu hc hc₀
    (fun r hr => hbound r (sub hr)) (fun r hr => htime r (sub hr)) (hN.mono sub)
    (fun r hr => hDu r (sub hr)) (fun r hr => hDDu r (sub hr))
    (fun r hr => hsol r (sub hr)) (fun r hr => hg r (sub hr)) (fun r hr => hm r (sub hr))
    A U hA hU hsmall heat' hfix
  intro t ht x
  exact restart_periodic_synthesis (u t) (fouriermanUnweight U t) (he t ht) x


/-- One step of the spatial operator 1-Δ on continuous periodic fields.
The witnesses are physical first and second coordinate derivatives. -/
def FouriermanTorusResolventStep (v w : C(T, V)) : Prop :=
  ∃ D DD : Fin d → C(T, V), (∀ j, FouriermanTorusPartial v (D j) j) ∧
    (∀ j, FouriermanTorusPartial (D j) (DD j) j) ∧ ∀ x, w x = v x - ∑ j, DD j x

private theorem restart_resolvent_step_coeff {v w : C(T, V)} (H : FouriermanTorusResolventStep v w) (k : K) :
    mFourierCoeff (w : T → V) k = (1 + (2 * Real.pi * fouriermanLatticeLength k)^2) •
      mFourierCoeff (v : T → V) k := by
  obtain ⟨D, DD, hd, hdd, hw⟩ := H
  let L : C(T, V) := ⟨fun x => ∑ j, DD j x, continuous_finsetSum _ fun j _ => (DD j).continuous⟩
  have he : w = v - L := ContinuousMap.ext hw
  change restartTorusCoeff k w = _ • restartTorusCoeff k v
  rw [he, map_sub]
  have hL : restartTorusCoeff k L = _ := fourierman_periodic_laplacian v D DD hd hdd k
  rw [hL, neg_smul, sub_neg_eq_add, add_smul, one_smul, fourierman_wave_norm]
  rfl

/-- Bounded physical iterates of 1-Δ on a compact window supply a common
summable envelope for every Fourier coefficient, including the zero mode. -/
theorem fourierman_periodic_envelope_of_derivatives {b : ℝ} (hb : 0 ≤ b) (R : ℕ → ℝ → C(T, V))
    (hstep : ∀ n < (d-1)+2, ∀ t ∈ Set.Icc 0 b, FouriermanTorusResolventStep (R n t) (R (n+1) t))
    (htop : ContinuousOn (R ((d-1)+2)) (Set.Icc 0 b)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc 0 b, ∀ k : K,
      ‖mFourierCoeff (R 0 t : T → V) k‖ ≤ B * fouriermanLatticeResolvent k := by
  let N := (d-1)+2
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hb) htop.norm
  let B := ‖R N s‖
  refine ⟨B, norm_nonneg _, ?_⟩
  intro t ht k
  let P := 1 + (2 * Real.pi * fouriermanLatticeLength k)^2
  have hP : 0 < P := by dsimp [P]; positivity
  have H (n : ℕ) (hn : n ≤ N) : mFourierCoeff (R n t : T → V) k =
      P^n • mFourierCoeff (R 0 t : T → V) k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [restart_resolvent_step_coeff (hstep n (Nat.lt_of_succ_le hn) t ht) k]
      rw [ih (Nat.le_of_succ_le hn), smul_smul, pow_succ' P n]
  have htN : ‖mFourierCoeff (R N t : T → V) k‖ ≤ B := by
    calc
      _ = ‖∫ x, mFourier (-k) x • R N t x‖ := rfl
      _ ≤ ∫ x, ‖mFourier (-k) x • R N t x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : T, ‖R N t‖ := integral_mono
        (((mFourier (-k)).continuous.smul (R N t).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).norm (integrable_const _) (fun x => by
            rw [norm_smul, restart_character_norm, one_mul]; exact (R N t).norm_coe_le_norm _)
      _ = ‖R N t‖ := by simp
      _ ≤ _ := hmax ht
  rw [H N le_rfl, norm_smul, Real.norm_of_nonneg (pow_nonneg hP.le _)] at htN
  change _ ≤ B * (P ^ N)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hP _), mul_comm]
  exact htN

/-- The same spatial decay also implies finiteness of the native slice
budget with its dimensional Fourier weight. -/
theorem fourierman_periodic_slice_of_envelope (f : K → V) {B : ℝ}
    (hf : ∀ k, ‖f k‖ ≤ B * fouriermanLatticeResolvent k) :
    Summable (fun k => fouriermanLatticeLength k ^ (d-1) * ‖f k‖ ^ 2) := by
  apply ((fourierman_lattice_resolvent_summable d).mul_left (B ^ 2)).of_nonneg_of_le
  · intro k
    exact mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (sq_nonneg _)
  · intro k
    let x := fouriermanLatticeLength k
    let H := 1 + (2 * Real.pi * x)^2
    have hx : 0 ≤ x := Real.sqrt_nonneg _
    have h₁ : 1 ≤ H := by unfold H; nlinarith [sq_nonneg (2 * Real.pi * x)]
    have hpos : 0 < H := zero_lt_one.trans_le h₁
    have hxH : x ≤ H := by
      have ha : x ≤ 2 * Real.pi * x := by nlinarith [mul_nonneg (show 0 ≤ 2*Real.pi-1 by linarith [Real.pi_gt_three]) hx]
      dsimp [H]
      nlinarith [sq_nonneg (2 * Real.pi * x - 1/2)]
    have hp : x^(d-1) ≤ H^((d-1)+2) := (pow_le_pow_left₀ hx hxH _).trans (pow_le_pow_right₀ h₁ (by omega))
    let W := fouriermanLatticeResolvent k
    have hw : 0 ≤ W := by dsimp [W, fouriermanLatticeResolvent]; positivity
    have hz : x^(d-1)*W ≤ 1 := by
      change x^(d-1)*(H^((d-1)+2))⁻¹ ≤ 1
      rwa [← div_eq_mul_inv, div_le_one (pow_pos hpos _)]
    calc
      _ ≤ x^(d-1) * (B*W)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hf k) _) (pow_nonneg hx _)
      _ = (B^2 * W) * (x^(d-1)*W) := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) hw) hz


/-- Pointwise Fourier synthesis is bounded by the lattice L¹ norm. -/
private theorem restart_periodic_velocity_bound {h M : ℝ} (U : FouriermanPath h Freq) (hu : ‖U‖ ≤ 2*M)
    (t : Set.Ioc (0 : ℝ) h) (v : C(T, V))
    (hv : ∀ x : T, HasSum (fun k : K => mFourier k x • fouriermanUnweight U t.val k) (v x)) :
    ‖v‖ ≤ t.val ^ (-(1/4:ℝ)) * (2*M) := by
  have hM : 0 ≤ 2*M := (norm_nonneg U).trans hu
  let f := fouriermanUnweight U t.val
  have hF : ‖f‖ ≤ t.val ^ (-(1/4:ℝ)) * (2*M) := by
    dsimp only [f, fouriermanUnweight]
    rw [dif_pos t.property, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg t.property.1.le _)]
    exact mul_le_mul_of_nonneg_left ((U.norm_coe_le_norm t).trans hu) (Real.rpow_nonneg t.property.1.le _)
  apply (ContinuousMap.norm_le _ (mul_nonneg (Real.rpow_nonneg t.property.1.le _) hM)).2
  intro x
  have hn : Summable (fun k : K => ‖mFourier k x • f k‖) := by
    simpa only [norm_smul, restart_character_norm, one_mul] using integrable_count_iff.mp (L1.integrable_coeFn f)
  rw [← (hv x).tsum_eq]
  refine (norm_tsum_le_tsum_norm hn).trans (le_trans ?_ hF)
  rw [restart_lattice_norm]
  exact le_of_eq (tsum_congr fun k => by rw [norm_smul, restart_character_norm, one_mul])

/-- Local existence and agreement with the physical periodic velocity using
only the physical front and its compact-window spatial derivatives. Both
the slice budget and the summable Fourier envelope follow from those jets. -/
theorem fourierman_periodic_restart_of_derivatives {b ν : ℝ} (hb : 0 ≤ b) (hν : 0 < ν)
    (u ut : ℝ → C(T, V)) (p : ℝ → C(T, ℂ)) (g : ℝ → C(T, V)) (Du DDu : ℝ → Fin d → C(T, V))
    (R : ℕ → ℝ → C(T, V)) (hR : R 0 = u)
    (hstep : ∀ n < (d-1)+2, ∀ t ∈ Set.Icc 0 b, FouriermanTorusResolventStep (R n t) (R (n+1) t))
    (htop : ContinuousOn (R ((d-1)+2)) (Set.Icc 0 b))
    (htime : ∀ r ∈ Set.Icc 0 b, HasDerivAt u (ut r) r)
    (hN : ContinuousOn (fun r => fouriermanTorusAdvection (u r) (Du r)) (Set.Icc 0 b))
    (hDu : ∀ r ∈ Set.Icc 0 b, ∀ j, FouriermanTorusPartial (u r) (Du r j) j)
    (hDDu : ∀ r ∈ Set.Icc 0 b, ∀ j, FouriermanTorusPartial (Du r j) (DDu r j) j)
    (hsol : ∀ r ∈ Set.Icc 0 b, ∀ x : T, ∑ j, Du r j x j = 0)
    (hg : ∀ r ∈ Set.Icc 0 b, ∀ j : Fin d, FouriermanTorusPartial (p r)
      ⟨fun x => g r x j, (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin d => ℂ) j).continuous.comp (g r).continuous⟩ j)
    (hm : ∀ r ∈ Set.Icc 0 b, ∀ x, ut r x + (∑ j, (u r x j) • Du r j x) + g r x = ν • ∑ j, DDu r j x)
    (hzero : mFourierCoeff (u 0 : T → V) 0 = 0) :
    let f := mFourierCoeff (u 0 : T → V)
    let Q := ∑' k : K, fouriermanLatticeLength k ^ (d-1) * ‖f k‖ ^ 2
    let M := fouriermanSliceSize (2*d*(3:ℝ)^(d-1)) ν Q
    let h := fouriermanRestartTime ν M
    let wave := fun k : K => fouriermanWave (fun j => (k j : ℝ))
    ∃ A U : FouriermanPath h Freq, ‖A‖ ≤ M ∧ ‖U‖ ≤ 2*M ∧
      (∀ t : Set.Ioc (0 : ℝ) h, ∀ k : K, A t k = t.val^(1/4:ℝ) • (Real.exp (-(ν*t*‖wave k‖^2)) • f k)) ∧
      U = A - fouriermanPathDuhamel (h := h) Measure.count wave (measurable_of_countable _) hν
        (fourierman_restart_time_pos hν (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).le U U ∧
      ∀ t ∈ Set.Ioc 0 (min b h),
        (∀ x : T, HasSum (fun k : K => mFourier k x • fouriermanUnweight U t k) (u t x)) ∧
          ‖u t‖ ≤ t ^ (-(1/4:ℝ)) * (2*M) := by
  obtain ⟨B,hB,H⟩ := fourierman_periodic_envelope_of_derivatives hb R hstep htop
  rw [hR] at H
  obtain ⟨A,U,hA,hU,hfree,hfix,he⟩ := fourierman_periodic_restart_on_front hb hν u ut p g Du DDu
    ((fourierman_lattice_resolvent_summable d).mul_left B)
    (fun k => mul_nonneg hB (by unfold fouriermanLatticeResolvent; positivity))
    H htime hN hDu hDDu hsol hg hm hzero
    (fourierman_periodic_slice_of_envelope _ (H 0 ⟨le_rfl, hb⟩))
  refine ⟨A,U,hA,hU,hfree,hfix,?_⟩
  intro t ht
  exact ⟨he t ht, restart_periodic_velocity_bound U hU ⟨t, ht.1, le_trans ht.2 (min_le_right _ _)⟩ (u t) (he t ht)⟩

end Mejor.Fourierman
end

#print axioms Mejor.Fourierman.fourierman_periodic_physical_advection
#print axioms Mejor.Fourierman.fourierman_periodic_front_duhamel

#print axioms Mejor.Fourierman.fourierman_periodic_front_overlap

#print axioms Mejor.Fourierman.fourierman_periodic_restart_on_front

#print axioms Mejor.Fourierman.fourierman_periodic_restart_of_derivatives
