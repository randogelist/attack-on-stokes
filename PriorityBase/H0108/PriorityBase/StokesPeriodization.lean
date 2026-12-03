import PriorityBase.PeriodizedData
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Positive-time Stokes propagation on expanding periodic boxes. Physical
space is measured in the original Euclidean coordinates and time. -/
namespace PriorityBase.StokesPeriodization
open Set MeasureTheory ModifiedNSE PeriodizedData
open scoped FourierTransform
noncomputable section
variable {d : ℕ}

private def mass (d : ℕ) (c : ℝ) : ℝ := (Real.pi / c) ^ ((d : ℝ) / 2)

/-- Normalized Euclidean Gaussian with inverse length squared c; for heat at
viscosity ν and positive time t take c=(4νt)⁻¹. -/
def gaussian (c : ℝ) (x : Euclidean.Space d) : ℝ := (mass d c)⁻¹ * Real.exp (-c * ‖x‖^2)

private theorem mass_pos {c : ℝ} (hc : 0 < c) : 0 < mass d c :=
  Real.rpow_pos_of_pos (div_pos Real.pi_pos hc) _

private theorem raw_integral {c : ℝ} (hc : 0 < c) :
    (∫ x : Euclidean.Space d, Real.exp (-c * ‖x‖^2)) = mass d c := by
  simpa [mass] using GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Euclidean.Space d) hc

private theorem raw_integrable {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : Euclidean.Space d => Real.exp (-c * ‖x‖^2)) := by
  by_contra h
  have z := integral_undef h
  rw [raw_integral hc] at z
  exact (mass_pos (d := d) hc).ne' z

theorem gaussian_integrable {c : ℝ} (hc : 0 < c) : Integrable (@gaussian d c) :=
  (raw_integrable hc).const_mul _

theorem gaussian_integral {c : ℝ} (hc : 0 < c) : (∫ x : Euclidean.Space d, gaussian c x) = 1 := by
  simp only [gaussian, integral_const_mul, raw_integral hc, inv_mul_cancel₀ (mass_pos (d := d) hc).ne']

private theorem mass_half {c : ℝ} (hc : 0 < c) :
    mass d (c/2) = 2 ^ ((d:ℝ)/2) * mass d c := by
  unfold mass
  rw [show Real.pi / (c/2) = 2 * (Real.pi / c) by ring, Real.mul_rpow (by norm_num) (by positivity)]

/-- Physical convolution with the Gaussian, valid also for bounded periodic
lifts on Euclidean space. -/
def heat (s : ℝ) (a : Euclidean.Field d) (x : Euclidean.Space d) : Euclidean.Space d :=
  ∫ z : Euclidean.Space d, gaussian ((4*s)⁻¹) z • a (x-z)

private theorem integrable_data {c : ℝ} (hc : 0 < c) {a : Euclidean.Field d}
    (ha : Measurable a) {M : ℝ} (hb : ∀ x, ‖a x‖ ≤ M) (x : Euclidean.Space d) :
    Integrable (fun z : Euclidean.Space d => gaussian c z • a (x-z)) := by
  have hk : Measurable (@gaussian d c) := by unfold gaussian; fun_prop
  apply ((gaussian_integrable (d := d) hc).mul_const M).mono'
    ((hk.smul (ha.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
  filter_upwards with z
  change ‖gaussian c z • a (x-z)‖ ≤ gaussian c z * M
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ gaussian c z by
    exact mul_nonneg (inv_nonneg.mpr (mass_pos hc).le) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left (hb _) (mul_nonneg (inv_nonneg.mpr (mass_pos hc).le) (Real.exp_pos _).le)

/-- Heat flows from two data bounded by M and equal on the closed ball of radius
2R differ by an explicit Gaussian tail on the concentric ball of radius R. -/
theorem heat_core_error {s M R : ℝ} (hs : 0 < s) (hR : 0 < R)
    {a b : Euclidean.Field d} (ha : Measurable a) (hb : Measurable b)
    (boundA : ∀ y, ‖a y‖ ≤ M) (boundB : ∀ y, ‖b y‖ ≤ M)
    (equal : ∀ y, ‖y‖ ≤ 2*R → a y = b y) {x : Euclidean.Space d} (hx : ‖x‖ ≤ R) :
    ‖heat s a x - heat s b x‖ ≤ 2*M * 2^((d:ℝ)/2) * Real.exp (-(R^2)/(8*s)) := by
  let c : ℝ := (4*s)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hM : 0 ≤ M := (norm_nonneg _).trans (boundA 0)
  let A := 2*M * (mass d c)⁻¹ * Real.exp (-(R^2)/(8*s))
  have hmc := mass_pos (d := d) hc
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have integrableMajor := (raw_integrable (d := d) (half_pos hc)).const_mul A
  unfold heat
  rw [← integral_sub (integrable_data hc ha boundA x) (integrable_data hc hb boundB x)]
  have maj (z : Euclidean.Space d) :
      ‖gaussian c z • a (x-z) - gaussian c z • b (x-z)‖ ≤ A * Real.exp (-(c/2) * ‖z‖^2) := by
    by_cases hz : ‖z‖ ≤ R
    · have eq := equal (x-z) ((norm_sub_le _ _).trans (by linarith))
      simp only [eq, sub_self, norm_zero]
      positivity
    · have zsq : R^2 ≤ ‖z‖^2 := by gcongr; exact (le_of_not_ge hz)
      have ex : -c*‖z‖^2 ≤ -(R^2)/(8*s) - (c/2)*‖z‖^2 := by
        have hcs : -(R^2)/(8*s) = -(c/2)*R^2 := by dsimp [c]; ring
        rw [hcs]
        nlinarith [mul_le_mul_of_nonneg_left zsq hc.le]
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, gaussian, abs_of_pos (mul_pos (inv_pos.mpr (mass_pos hc)) (Real.exp_pos _))]
      have e := Real.exp_le_exp.mpr ex
      rw [sub_eq_add_neg, Real.exp_add, ← neg_mul] at e
      calc
        _ ≤ ((mass d c)⁻¹ * (Real.exp (-(R^2)/(8*s)) * Real.exp (-(c/2)*‖z‖^2))) * (2*M) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left e (inv_nonneg.mpr (mass_pos hc).le))
            ((norm_sub_le _ _).trans (by linarith [boundA (x-z), boundB (x-z)])) (norm_nonneg _)
            (by positivity)
        _ = _ := by dsimp [A]; ring
  apply (norm_integral_le_of_norm_le integrableMajor (.of_forall maj)).trans_eq
  rw [integral_const_mul, raw_integral (half_pos hc), mass_half hc]
  dsimp only [A]
  field_simp [(mass_pos (d := d) hc).ne']

/-- Lift the centered box periodization back to physical space in its original
velocity units. It is defined for all Euclidean inputs, including outside the box. -/
def boxLift (L : ℝ) (a : Euclidean.Field d) (x : Euclidean.Space d) : Euclidean.Space d :=
  a (L • representative (fun _ => -(1/2 : ℝ)) (Periodic.quotientPoint (L⁻¹ • x)))

theorem boxLift_eq_scaledField {L : ℝ} (hL : 0 < L) (a : Euclidean.Field d) (x : Euclidean.Space d) :
    boxLift L a x =
      L⁻¹ • scaledField (fun _ => -(1/2 : ℝ)) L a (Periodic.quotientPoint (L⁻¹ • x)) := by
  simp [boxLift, scaledField, periodize, smul_smul, hL.ne']

theorem measurable_boxLift (L : ℝ) {a : Euclidean.Field d} (ha : Measurable a) :
    Measurable (boxLift L a) := by
  have rep (b : Fin d → ℝ) : Measurable (representative b) :=
    (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc b).measurable)
  have cq : Continuous (@Periodic.quotientPoint d) := by
    exact continuous_pi fun i =>
      (continuous_quotient_mk' : Continuous (fun t : ℝ => (t : UnitAddCircle))).comp
        (PiLp.continuous_apply 2 _ i)
  apply ha.comp
  exact ((rep _).comp (cq.measurable.comp ((measurable_id' (α := Euclidean.Space d)).const_smul L⁻¹))).const_smul L

theorem boxLift_eq_on_cell {L : ℝ} (hL : 0 < L) (a : Euclidean.Field d) {x : Euclidean.Space d}
    (inside : ∀ i, (L⁻¹ • x) i ∈ Ioc (-(1/2:ℝ)) (-(1/2:ℝ)+1)) : boxLift L a x = a x := by
  have hr := representative_coe (fun _ => -(1/2:ℝ)) inside
  change a (L • representative _ (fun i => (((L⁻¹ • x) i : ℝ) : UnitAddCircle))) = a x
  rw [hr]
  change a (L • L⁻¹ • x) = a x
  simp [smul_smul, hL.ne']

theorem boxLift_eq_interior {L : ℝ} (hL : 0 < L) (a : Euclidean.Field d) {x : Euclidean.Space d}
    (hx : ‖x‖ < L/2) : boxLift L a x = a x := by
  have small : ‖L⁻¹ • x‖ < 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL), inv_mul_eq_div]
    exact (div_lt_iff₀ hL).mpr (by linarith)
  have inside (i : Fin d) : (L⁻¹ • x) i ∈ Ioc (-(1/2:ℝ)) (-(1/2:ℝ)+1) := by
    have hi := (PiLp.norm_apply_le (p := 2) (L⁻¹ • x) i).trans_lt small
    rw [Real.norm_eq_abs, abs_lt] at hi
    exact ⟨hi.1, by linarith [hi.2]⟩
  exact boxLift_eq_on_cell hL a inside

/-- The box heat flow in physical units and the whole-space heat flow agree
up to a Gaussian tail throughout an interior ball. This compares their actual
convolution values. No compact-support assumption is needed. -/
theorem heat_box_error {L s R M : ℝ} (hL : 0 < L) (hs : 0 < s) (hR : 0 < R) (wide : 4*R < L)
    {a : Euclidean.Field d} (ha : Measurable a) (bound : ∀ y, ‖a y‖ ≤ M)
    {x : Euclidean.Space d} (hx : ‖x‖ ≤ R) :
    ‖heat s (boxLift L a) x - heat s a x‖ ≤
      2*M * 2^((d:ℝ)/2) * Real.exp (-(R^2)/(8*s)) := by
  exact heat_core_error hs hR (measurable_boxLift L ha) ha (fun _ => bound _) bound
    (fun y hy => boxLift_eq_interior hL a (by linarith)) hx

/-- Exact frequency sample identity for the linear Stokes multipliers. The
time in the unit torus is the physical time divided by the square of the box side. -/
theorem stokes_scaledField (b : Fin d → ℝ) (a : Euclidean.Field d) (s : ℝ)
    {L : ℝ} (hL : 0 < L) (support : ∀ x, x ∉ cell b → a (L • x) = 0)
    (k : Mode d) (i : Fin d) :
    (Real.exp (-(2*Real.pi)^2 * (s/L^2) * (latticeSq k : ℝ)) : ℂ) *
        Physical.coeff (scaledField b L a) k i =
      ((L : ℂ) * ((L^d : ℝ)⁻¹ : ℝ)) *
        ((Real.exp (-(2*Real.pi)^2 * s * ‖L⁻¹ • frequency k‖^2) : ℂ) *
          𝓕 (Euclidean.vectorComponent a i) (L⁻¹ • frequency k)) := by
  have hn : ‖L⁻¹ • frequency k‖^2 = L⁻¹ ^2 * (latticeSq k : ℝ) := by
    simp [norm_smul, Real.norm_eq_abs, mul_pow, EuclideanSpace.real_norm_sq_eq, latticeSq, frequency]
  rw [hn, coeff_scaledField b a hL support]
  rw [show -(2*Real.pi)^2 * (s/L^2) * (latticeSq k : ℝ) =
    -(2*Real.pi)^2 * s * (L⁻¹^2 * (latticeSq k : ℝ)) by ring]
  ring

/-- The spatial Gaussian used in heat convolution has the Fourier multiplier
used by the periodic and Euclidean Stokes semigroups. -/
theorem fourier_heatKernel {s : ℝ} (hs : 0 < s) (ξ : Euclidean.Space d) :
    𝓕 (fun z : Euclidean.Space d => (gaussian ((4*s)⁻¹) z : ℂ)) ξ =
      (Real.exp (-(2*Real.pi)^2*s*‖ξ‖^2) : ℂ) := by
  let c : ℝ := (4*s)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  let f := fun z : Euclidean.Space d => Complex.exp (-(c:ℂ) * (‖z‖ : ℂ)^2)
  have he : (fun z : Euclidean.Space d => (gaussian c z : ℂ)) = ((mass d c)⁻¹ : ℂ) • f := by
    funext z
    simp [gaussian, f, Complex.ofReal_exp]
  change 𝓕 (fun z : Euclidean.Space d => (gaussian c z : ℂ)) ξ = _
  rw [he]
  change VectorFourier.fourierIntegral _ _ _ _ ξ = _
  rw [VectorFourier.fourierIntegral_const_smul]
  change ((mass d c)⁻¹ : ℂ) * 𝓕 f ξ = _
  have fm := fourier_gaussian_innerProductSpace (show 0 < (c:ℂ).re from hc) ξ
  rw [show 𝓕 f ξ = _ from fm]
  have mc : (mass d c : ℂ) = ((Real.pi:ℂ) / c)^((Module.finrank ℝ (Euclidean.Space d) : ℂ) / 2) := by
    simp [mass, Complex.ofReal_cpow (show 0 ≤ Real.pi / c by positivity)]
  rw [← mc, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast (mass_pos (d := d) hc).ne'), one_mul,
    Complex.ofReal_exp]
  congr 1
  dsimp [c]
  push_cast
  simp only [div_eq_mul_inv, inv_inv]
  ring

/-- Uniform physical-space estimate on an expanding ball for every diffusion
time 0<s≤S, with s=νt. -/
theorem heat_box_window {L s S M : ℝ} (hL : 0 < L) (hs : 0 < s) (hsS : s ≤ S)
    {a : Euclidean.Field d} (ha : Measurable a) (bound : ∀ y, ‖a y‖ ≤ M)
    {x : Euclidean.Space d} (hx : ‖x‖ ≤ L/5) :
    ‖heat s (boxLift L a) x - heat s a x‖ ≤
      2*M * 2^((d:ℝ)/2) * Real.exp (-(L^2/(200*S))) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (bound 0)
  apply (heat_box_error hL hs (show 0 < L/5 by positivity) (by linarith) ha bound hx).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  rw [show -((L/5)^2)/(8*s) = -(L^2/(200*s)) by ring, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg L) (by positivity) (by linarith)

open Filter
open scoped Topology

/-- On any fixed spatial ball and bounded time window, every sufficiently large
centered box approximates the whole-space Stokes evolution uniformly. -/
theorem heat_boxes_converge {a : Euclidean.Field d} (ha : Measurable a)
    {M S ε : ℝ} (bound : ∀ y, ‖a y‖ ≤ M) (hS : 0 < S) (hε : 0 < ε) (K : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ s ∈ Ioc 0 S, ∀ x : Euclidean.Space d, ‖x‖ ≤ K →
      ‖heat s (boxLift L a) x - heat s a x‖ < ε := by
  have large : Tendsto (fun L : ℝ => L^2/(200*S)) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).atTop_div_const (by positivity)
  have small : Tendsto (fun L : ℝ => 2*M * 2^((d:ℝ)/2) * Real.exp (-(L^2/(200*S)))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp large).const_mul (2*M * 2^((d:ℝ)/2))
  filter_upwards [small.eventually_lt_const hε, eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (5*K)] with L hsmall hL hK
  intro s hs x hx
  exact (heat_box_window hL hs.1 hs.2 ha bound (by linarith)).trans_lt hsmall

end
end PriorityBase.StokesPeriodization
