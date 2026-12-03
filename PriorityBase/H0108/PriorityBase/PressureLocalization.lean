import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! Far-field localization of a pressure-gradient component. The kernel is
the ordinary third derivative of the Newtonian potential away from zero.
For stress differences vanishing near the observation point its convolution
is absolutely integrable, without any principal value. -/
namespace PriorityBase.PressureLocalization
open Set MeasureTheory Metric
noncomputable section

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def surfaceArea (d : ℕ) : ℝ :=
  (d : ℝ) * volume.real (ball (0 : Space d) 1)

/-- Exterior radial majorant in dimension n+1. -/
def exteriorProfile (n : ℕ) (R t : ℝ) : ℝ :=
  if R < t then (t ^ (n + 2))⁻¹ else 0

private theorem radial {n : ℕ} {R : ℝ} (hR : 0 < R) :
    (fun t : ℝ => t ^ n • exteriorProfile n R t) = (Ioi R).indicator (fun t : ℝ => t ^ (-2 : ℝ)) := by
  funext t
  by_cases ht : R < t
  · have h := (hR.trans ht).ne'
    simp only [exteriorProfile, if_pos ht, smul_eq_mul, indicator_of_mem (show t ∈ Ioi R from ht)]
    rw [Real.rpow_neg (hR.trans ht).le, Real.rpow_two, pow_add]
    field_simp
  · simp [exteriorProfile, ht]

/-- The dimensional power in the exterior radial integral leaves exactly
one inverse power of the distance to the source. -/
theorem exterior_integral (n : ℕ) {R : ℝ} (hR : 0 < R) :
    Integrable (fun z : Space (n+1) => exteriorProfile n R ‖z‖) ∧
    (∫ z : Space (n+1), exteriorProfile n R ‖z‖) = surfaceArea (n+1) / R := by
  have fin : Module.finrank ℝ (Space (n+1)) = n+1 := by simp
  have inter : Ioi (0 : ℝ) ∩ Ioi R = Ioi R := inter_eq_right.mpr (Ioi_subset_Ioi hR.le)
  constructor
  · rw [integrable_fun_norm_addHaar volume, fin, Nat.add_sub_cancel, radial hR,
      integrableOn_indicator_iff measurableSet_Ioi, inter_comm, inter]
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) hR
  · rw [integral_fun_norm_addHaar volume (exteriorProfile n R), fin, Nat.add_sub_cancel, radial hR,
      setIntegral_indicator measurableSet_Ioi, inter, integral_Ioi_rpow_of_lt (by norm_num) hR]
    norm_num [surfaceArea, nsmul_eq_mul, smul_eq_mul, Real.rpow_neg hR.le, div_eq_mul_inv]
    ring

def delta {d : ℕ} (i j : Fin d) : ℝ := if i = j then 1 else 0
def direction {d : ℕ} (z : Space d) (i : Fin d) : ℝ := z i / ‖z‖

/-- One component of the third Newtonian derivative on the punctured space,
with the surface-area factor removed. -/
def scaledKernel {n : ℕ} (i j k : Fin (n+1)) (z : Space (n+1)) : ℝ :=
  ((n+1 : ℕ) : ℝ) * (delta i j * direction z k + delta i k * direction z j +
    delta j k * direction z i - ((n+3 : ℕ) : ℝ) * direction z i * direction z j * direction z k)
    * (‖z‖ ^ (n+2))⁻¹

private theorem abs_direction {d : ℕ} (z : Space d) (i : Fin d) : |direction z i| ≤ 1 := by
  by_cases hz : z = 0
  · simp [direction, hz]
  · rw [direction, abs_div, abs_of_nonneg (norm_nonneg _), div_le_iff₀ (norm_pos_iff.mpr hz), one_mul]
    exact PiLp.norm_apply_le z i

theorem kernel_bound {n : ℕ} (i j k : Fin (n+1)) (z : Space (n+1)) :
    |scaledKernel i j k z| ≤ (n+1 : ℝ)*(n+6) * (‖z‖^(n+2))⁻¹ := by
  have term (a b c : Fin (n+1)) : |delta a b * direction z c| ≤ 1 := by
    by_cases h : a = b <;> simp [delta, h, abs_direction]
  have cube : |direction z i * direction z j * direction z k| ≤ 1 := by
    simp only [abs_mul]
    calc
      |direction z i| * |direction z j| * |direction z k| ≤ 1 * 1 * 1 := by gcongr <;> apply abs_direction
      _ = 1 := by norm_num
  have triple := abs_sub (delta i j * direction z k + delta i k * direction z j +
    delta j k * direction z i) (((n+3 : ℕ) : ℝ) * (direction z i * direction z j * direction z k))
  have tri₁ := abs_add_le (delta i j * direction z k) (delta i k * direction z j)
  have tri₂ := abs_add_le (delta i j * direction z k + delta i k * direction z j) (delta j k * direction z i)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((n+3 : ℕ) : ℝ))] at triple
  unfold scaledKernel
  simp only [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)+1),
    abs_of_nonneg (by positivity : 0 ≤ (‖z‖ ^ (n + 2))⁻¹), Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  gcongr
  simp only [Nat.cast_add, Nat.cast_ofNat, ← mul_assoc] at triple
  nlinarith [term i j k, term i k j, term j k i, mul_le_mul_of_nonneg_left cube (show 0 ≤ (n : ℝ)+3 by positivity)]


private theorem area_pos (n : ℕ) : 0 < surfaceArea (n+1) := by
  apply mul_pos (by positivity)
  rw [measureReal_def]
  exact ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

/-- The absolutely integrable pressure-gradient contribution of a single stress
component when its source is zero throughout the inner ball. -/
theorem exterior_component {n : ℕ} (i j k : Fin (n+1)) {R M : ℝ} (hR : 0 < R)
    {F : Space (n+1) → ℝ} (hF : Measurable F) (bound : ∀ y, |F y| ≤ M)
    (core : ∀ y, ‖y‖ ≤ 2*R → F y = 0) {x : Space (n+1)} (hx : ‖x‖ ≤ R) :
    Integrable (fun z => scaledKernel i j k z / surfaceArea (n+1) * F (x-z)) ∧
    |∫ z, scaledKernel i j k z / surfaceArea (n+1) * F (x-z)| ≤
      (n+1 : ℝ) * (n+6) * M / R := by
  let c := (n+1 : ℝ) * (n+6) * M / surfaceArea (n+1)
  have ha := area_pos n
  have int := (exterior_integral n hR).1.const_mul c
  have major (z : Space (n+1)) : ‖scaledKernel i j k z / surfaceArea (n+1) * F (x-z)‖ ≤
      c * exteriorProfile n R ‖z‖ := by
    by_cases hz : R < ‖z‖
    · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos ha]
      calc
        _ ≤ ((n+1 : ℝ) * (n+6) * (‖z‖^(n+2))⁻¹ / surfaceArea (n+1)) * M := by
          exact mul_le_mul (div_le_div_of_nonneg_right (kernel_bound i j k z) ha.le) (bound _)
            (abs_nonneg _) (by positivity)
        _ = _ := by simp only [exteriorProfile, if_pos hz, c]; ring
    · have hsmall : ‖x-z‖ ≤ 2*R := (norm_sub_le _ _).trans (by linarith [le_of_not_gt hz])
      simp [core _ hsmall, exteriorProfile, hz]
  have meas : Measurable (fun z : Space (n+1) => scaledKernel i j k z / surfaceArea (n+1) * F (x-z)) := by
    have hc (l : Fin (n+1)) : Measurable (fun z : Space (n+1) => z l) :=
      (PiLp.continuous_apply 2 _ l).measurable
    unfold scaledKernel direction
    fun_prop
  refine ⟨int.mono' meas.aestronglyMeasurable (.of_forall major), ?_⟩
  have estimate := norm_integral_le_of_norm_le int (.of_forall major)
  rw [Real.norm_eq_abs, integral_const_mul, (exterior_integral n hR).2] at estimate
  convert estimate using 1
  dsimp [c]
  field_simp


/-- Change in the k-th pressure-gradient component, using the exterior
Newtonian integral of the change in quadratic stress. -/
def stressGradientGap {n : ℕ} (u v : Space (n+1) → Space (n+1)) (k : Fin (n+1))
    (x : Space (n+1)) : ℝ :=
  ∑ i, ∑ j, ∫ z : Space (n+1), scaledKernel i j k z / surfaceArea (n+1) *
    (u (x-z) i * u (x-z) j - v (x-z) i * v (x-z) j)

/-- Two bounded continuous fields that agree on a ball of radius 2R have an
O(1/R) exterior pressure-gradient difference throughout the ball of radius R. -/
theorem stressGradientGap_le {n : ℕ} {u v : Space (n+1) → Space (n+1)}
    (hu : Continuous u) (hv : Continuous v) {R U V : ℝ} (hR : 0 < R)
    (uBound : ∀ y i, |u y i| ≤ U) (vBound : ∀ y i, |v y i| ≤ V)
    (same : ∀ y, ‖y‖ ≤ 2*R → u y = v y) (k : Fin (n+1)) {x : Space (n+1)} (hx : ‖x‖ ≤ R) :
    |stressGradientGap u v k x| ≤ ((n+1 : ℝ)^3 * (n+6)) * (U^2+V^2) / R := by
  let L := (n+1 : ℝ) * (n+6) * (U^2+V^2) / R
  let f (i j : Fin (n+1)) (y : Space (n+1)) := u y i * u y j - v y i * v y j
  let g (i j : Fin (n+1)) := ∫ z : Space (n+1), scaledKernel i j k z / surfaceArea (n+1) * f i j (x-z)
  have nonnegU : 0 ≤ U := (abs_nonneg _).trans (uBound 0 0)
  have nonnegV : 0 ≤ V := (abs_nonneg _).trans (vBound 0 0)
  have cg (i j : Fin (n+1)) : |g i j| ≤ L := by
    have comp (w : Space (n+1) → Space (n+1)) (hw : Continuous w) (i : Fin (n+1)) :
        Continuous (fun x => w x i) := (PiLp.continuous_apply 2 _ i).comp hw
    have m : Measurable (f i j) := ((comp u hu i).mul (comp u hu j) |>.sub ((comp v hv i).mul (comp v hv j))).measurable
    apply (exterior_component i j k hR m (M := U^2+V^2) ?_ ?_ hx).2
    · intro y
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_mul, sq, sq]
      exact add_le_add (mul_le_mul (uBound y i) (uBound y j) (abs_nonneg _) nonnegU)
        (mul_le_mul (vBound y i) (vBound y j) (abs_nonneg _) nonnegV)
    · intro y hy
      simp only [f, same y hy, sub_self]
  change |∑ i, ∑ j, g i j| ≤ _
  calc
    _ ≤ ∑ i, |∑ j, g i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (n+1), ∑ j : Fin (n+1), L := Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => cg i j)
    _ = _ := by simp [L]; ring


/-- Exterior transport stress for a convolution kernel with Oseen spatial
decay. Only kinetic energy is used outside the observation ball. -/
theorem exterior_stress_of_energy {n : ℕ} (i j : Fin (n+1)) {R C : ℝ} (hR : 0 < R)
    (hC : 0 ≤ C) (K : Space (n+1) → ℝ) (hK : Measurable K)
    (decay : ∀ z ≠ 0, |K z| ≤ C / ‖z‖^(n+2)) (u : Space (n+1) → Space (n+1))
    (hu : Measurable u) (energy : Integrable fun y => ‖u y‖^2)
    {x : Space (n+1)} (hx : ‖x‖ ≤ R/2) :
    let F := (Metric.closedBall (0 : Space (n+1)) R)ᶜ.indicator
      (fun y => K (x-y) * (u y i * u y j))
    Integrable F ∧ |∫ y, F y| ≤ (C / (R/2)^(n+2)) * ∫ y, ‖u y‖^2 := by
  intro F
  have int := energy.const_mul (C / (R/2)^(n+2))
  have maj (y : Space (n+1)) : ‖F y‖ ≤ (C / (R/2)^(n+2)) * ‖u y‖^2 := by
    by_cases h : y ∈ (Metric.closedBall (0 : Space (n+1)) R)ᶜ
    · have hRy : R < ‖y‖ := by simpa [mem_closedBall, not_le] using h
      have sep : R/2 ≤ ‖x-y‖ := by linarith [norm_sub_norm_le y x, norm_sub_rev y x]
      have hK' := (decay (x-y) (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) sep))).trans
        (div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_left₀ (by positivity) sep _))
      simp only [F, indicator_of_mem h, Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul hK' (mul_le_mul (PiLp.norm_apply_le (u y) i) (PiLp.norm_apply_le (u y) j)
        (abs_nonneg _) (norm_nonneg _)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
    · simp only [F, indicator_of_notMem h, norm_zero]
      positivity
  have comp (l : Fin (n+1)) : Measurable fun y => u y l := (PiLp.continuous_apply 2 _ l).measurable.comp hu
  have hf : Measurable F := ((hK.comp (measurable_const.sub measurable_id)).mul
    ((comp i).mul (comp j))).indicator measurableSet_closedBall.compl
  refine ⟨int.mono' hf.aestronglyMeasurable (.of_forall maj), ?_⟩
  simpa only [Real.norm_eq_abs, integral_const_mul] using norm_integral_le_of_norm_le int (.of_forall maj)

end
end PriorityBase.PressureLocalization
