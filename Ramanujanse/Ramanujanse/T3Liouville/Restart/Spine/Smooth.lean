import Ramanujanse.T3Liouville.WindowApprox.main
import MethbokeAddon.WeakFouriermanB.LocalGalerkinBounds
import SingularClosure.CriticalPositiveTimeHighOrder
import SingularClosure.PeriodicSobolev

/-!
# Local smoothing for a bounded set of projected initial data

The local cubic barrier only needs the enstrophy of the projected array.
The positive-time iteration uses a single finite horizon. At each step
the bound is chosen before the cutoff and the smooth datum, so all of them
can be varied simultaneously.

The scalar estimates are those of WeakFouriermanB.LocalGalerkinBounds and
SingularClosure.CriticalPositiveTimeHighOrder, with these quantifiers.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Set MeasureTheory SingularClosure
open MethbokeAddon.WeakFouriermanB MethbokeAddon.EhrenfestObstruction
open AttackOnStokes.XRegular
open scoped Interval

namespace T3Liouville.R89

/-- Use the actual initial coefficient enstrophy in the short-time barrier. -/
private theorem projected_barrier {ν A : ℝ} (hν : 0 < ν) (hA : 0 ≤ A)
    {a : Field} {N : ℕ} (g : GalerkinSolution ν a N)
    (hinit : coefficientDissipation N (g.coeff 0) ≤ A) :
    ∀ t ∈ Icc (0 : ℝ) (localGalerkinTime ν A),
      coefficientDissipation N (g.coeff t) ≤ 2 * (A + 1) ∧
      coefficientDissipation N (g.coeff t) +
        ν * (∫ s in (0 : ℝ)..t, coefficientLaplacianSquare N (g.coeff s)) ≤
          localGalerkinAccumulationBound ν A := by
  let T := localGalerkinTime ν A
  let κ := galerkinEnstrophyConstant / ν ^ 3
  let y : ℝ → ℝ := fun t => coefficientDissipation N (g.coeff t)
  let z : ℝ → ℝ := fun t => Real.sqrt (coefficientLaplacianSquare N (g.coeff t))
  let d : ℝ → ℝ := fun t => coefficientEnstrophyRate ν N (g.coeff t)
  have hT : 0 ≤ T := (localGalerkinTime_pos hν hA).le
  have hκ : 0 ≤ κ := div_nonneg galerkinEnstrophyConstant_pos.le (pow_nonneg hν.le _)
  have hy : ContinuousOn y (Icc 0 T) :=
    g.coefficientDissipation_continuousOn.mono (fun _ ht => ht.1)
  have hz : ContinuousOn z (Icc 0 T) :=
    (Real.continuous_sqrt.comp_continuousOn
      g.coefficientLaplacianSquare_continuousOn).mono (fun _ ht => ht.1)
  have hd : ContinuousOn d (Icc 0 T) :=
    g.coefficientEnstrophyRate_continuousOn.mono (fun _ ht => ht.1)
  have hy0 : y 0 ≤ A := hinit
  have hnonneg : ∀ t ∈ Icc 0 T, 0 ≤ y t :=
    fun t _ => coefficientDissipation_nonneg N (g.coeff t)
  have hderiv : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (d t) (Ici 0) t :=
    fun _ ht => g.coefficientDissipation_hasDerivWithinAt ht.1
  have hzsq (s : ℝ) : z s ^ 2 = coefficientLaplacianSquare N (g.coeff s) :=
    Real.sq_sqrt (coefficientLaplacianSquare_nonneg _ _)
  have hcubic : ∀ t ∈ Ico 0 T, d t + ν * z t ^ 2 ≤ κ * y t ^ 3 := by
    intro t ht
    rw [hzsq]
    exact galerkin_local_cubic_inequality ν hν a N g t ht.1
  have hupper : ∀ t ∈ Ico 0 T, d t ≤ κ * y t ^ 3 := fun t ht =>
    (le_add_of_nonneg_right (mul_nonneg hν.le (sq_nonneg (z t)))).trans (hcubic t ht)
  have hpoint := cubic_short_time_barrier hκ hA hT le_rfl hy hy0 hderiv hupper
  have hacc := cubic_short_time_accumulation hν hκ hA hT le_rfl hy hz hd hnonneg
    hy0 hderiv hcubic
  intro t ht
  refine ⟨hpoint t ht, ?_⟩
  simpa only [y, κ, T, localGalerkinAccumulationBound, hzsq] using hacc t ht

/-- Uniform integrated order-two energy, up to the end of the slab. -/
private theorem projected_seed {ν A : ℝ} (hν : 0 < ν) (hA : 0 ≤ A)
    {a : Field} {N : ℕ} (g : GalerkinSolution ν a N)
    (hinit : coefficientDissipation N (g.coeff 0) ≤ A) :
    (∫ s in (0 : ℝ)..(localGalerkinTime ν A), highOrderEnergy 2 N (g.coeff s)) ≤
      6 * (A + 1) * localGalerkinTime ν A + localGalerkinAccumulationBound ν A / ν := by
  let T := localGalerkinTime ν A
  have hT : 0 ≤ T := (localGalerkinTime_pos hν hA).le
  have hb := projected_barrier hν hA g hinit
  have hi : IntervalIntegrable (fun t => highOrderEnergy 2 N (g.coeff t)) volume 0 T :=
    ((g.highOrderEnergy_continuousOn 2).mono (fun _ ht => ht.1)).intervalIntegrable_of_Icc hT
  have hiZ : IntervalIntegrable (fun t => coefficientLaplacianSquare N (g.coeff t)) volume 0 T :=
    (g.coefficientLaplacianSquare_continuousOn.mono (fun _ ht => ht.1)).intervalIntegrable_of_Icc hT
  have hZ : (∫ s in (0 : ℝ)..T, coefficientLaplacianSquare N (g.coeff s)) ≤
      localGalerkinAccumulationBound ν A / ν := by
    apply (le_div_iff₀ hν).mpr
    rw [mul_comm _ ν]
    exact (le_add_of_nonneg_left (coefficientDissipation_nonneg N (g.coeff T))).trans
      (hb T ⟨hT, le_rfl⟩).2
  calc
    (∫ s in (0 : ℝ)..T, highOrderEnergy 2 N (g.coeff s)) ≤
        ∫ s in (0 : ℝ)..T, 6 * (A + 1) + coefficientLaplacianSquare N (g.coeff s) := by
      apply intervalIntegral.integral_mono_on hT hi ((intervalIntegrable_const (c := 6 * (A + 1))).add hiZ)
      intro t ht
      rw [highOrderEnergy_eq_sobolev_norm_sq, finiteSobolev_H2_norm_sq]
      linarith only [(hb t ht).1, coefficientEnergy_le_dissipation N (g.coeff t)]
    _ = 6 * (A + 1) * T + ∫ s in (0 : ℝ)..T, coefficientLaplacianSquare N (g.coeff s) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const hiZ,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm T]
    _ ≤ _ := add_le_add le_rfl hZ

/-- A positive-time step. Pick a point of controlled energy in the preceding
half interval, then propagate from there to the common endpoint. -/
private theorem order_step {ν τ T Y S : ℝ} (hν : 0 < ν) (hτ : 0 < τ) (hτT : τ < T)
    (m : ℕ) (hY : 0 ≤ Y) (_hS : 0 ≤ S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (a : Field) (N : ℕ) (g : GalerkinSolution ν a N),
      (∫ s in (τ / 2)..T, highOrderEnergy m N (g.coeff s)) ≤ Y →
      (∫ s in (τ / 2)..T, highOrderEnergy 2 N (g.coeff s)) ≤ S →
      highOrderEnergy m N (g.coeff T) +
        ν * (∫ s in τ..T, highOrderEnergy (m + 1) N (g.coeff s)) ≤ B := by
  obtain ⟨C, hC, hineq⟩ := GALERKIN_HIGH_ORDER_DIFFERENTIAL_INEQUALITY m
  let M := 2 * ν * T + C / ν * S
  have hhalf : 0 < τ / 2 := half_pos hτ
  have hh : τ / 2 < τ := half_lt_self hτ
  refine ⟨Y / (τ - τ / 2) * Real.exp M,
    mul_nonneg (div_nonneg hY (sub_nonneg.mpr hh.le)) (Real.exp_pos _).le, ?_⟩
  intro a N g hybudget h2budget
  have hcont (q : ℕ) : ContinuousOn (fun s => highOrderEnergy q N (g.coeff s))
      (Icc (τ / 2) T) :=
    (g.highOrderEnergy_continuousOn q).mono (fun _ hs => hhalf.le.trans hs.1)
  have hi (q : ℕ) : IntervalIntegrable (fun s => highOrderEnergy q N (g.coeff s))
      volume (τ / 2) T := (hcont q).intervalIntegrable_of_Icc (hh.trans hτT).le
  have havg : (∫ s in (τ / 2)..τ, highOrderEnergy m N (g.coeff s)) ≤ Y := by
    apply le_trans _ hybudget
    exact intervalIntegral.integral_mono_interval le_rfl hh.le hτT.le
      (Filter.Eventually.of_forall (fun s => highOrderEnergy_nonneg m N (g.coeff s))) (hi m)
  obtain ⟨r, hr, hrY⟩ := critical_exists_energy_le_average hh
    ((hcont m).mono (Icc_subset_Icc le_rfl hτT.le)) havg
  have hr0 : 0 < r := hhalf.trans_le hr.1
  have hrT : r ≤ T := hr.2.trans hτT.le
  let y : ℝ → ℝ := fun t => highOrderEnergy m N (g.coeff t)
  let z : ℝ → ℝ := fun t => Real.sqrt (highOrderEnergy (m + 1) N (g.coeff t))
  let A : ℝ → ℝ := fun t => 2 * ν + C / ν * highOrderEnergy 2 N (g.coeff t)
  have hcontR (q : ℕ) : ContinuousOn (fun s => highOrderEnergy q N (g.coeff s))
      (Icc r T) := (hcont q).mono (Icc_subset_Icc hr.1 le_rfl)
  have hy : ContinuousOn y (Icc r T) := hcontR m
  have hz : ContinuousOn z (Icc r T) :=
    Real.continuous_sqrt.comp_continuousOn (hcontR (m + 1))
  have hA : ContinuousOn A (Icc r T) :=
    continuousOn_const.add (continuousOn_const.mul (hcontR 2))
  have hA0 : ∀ t ∈ Icc r T, 0 ≤ A t := fun t _ =>
    add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hν.le)
      (mul_nonneg (div_nonneg hC.le hν.le) (highOrderEnergy_nonneg 2 N (g.coeff t)))
  have hzsq (s : ℝ) : z s ^ 2 = highOrderEnergy (m + 1) N (g.coeff s) :=
    Real.sq_sqrt (highOrderEnergy_nonneg _ _ _)
  have hdiff (t : ℝ) (ht : t ∈ Ioo r T) :
      HasDerivAt y (deriv y t) t ∧ deriv y t + ν * z t ^ 2 ≤ A t * y t := by
    obtain ⟨d, hd, hb⟩ := hineq ν hν a N g t (hr0.trans ht.1).le
    have hdy : HasDerivAt y d t := hd.hasDerivAt (Ici_mem_nhds (hr0.trans ht.1))
    rw [hdy.deriv, hzsq]
    exact ⟨hdy, hb⟩
  have h2r : (∫ s in r..T, highOrderEnergy 2 N (g.coeff s)) ≤ S := by
    apply le_trans _ h2budget
    exact intervalIntegral.integral_mono_interval hr.1 hrT le_rfl
      (Filter.Eventually.of_forall (fun s => highOrderEnergy_nonneg 2 N (g.coeff s))) (hi 2)
  have hAR : (∫ s in r..T, A s) ≤ M := by
    have hiR : IntervalIntegrable (fun s => highOrderEnergy 2 N (g.coeff s)) volume r T :=
      (hcontR 2).intervalIntegrable_of_Icc hrT
    dsimp only [A, M]
    rw [intervalIntegral.integral_add intervalIntegrable_const (hiR.const_mul (C / ν)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
      mul_comm (T - r)]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (sub_le_self T hr0.le) (by positivity : 0 ≤ 2 * ν))
      (mul_le_mul_of_nonneg_left h2r (div_nonneg hC.le hν.le))
  have hb := critical_shifted_linear_energy_budget (d := deriv y) hν.le hrT hy hz hA
    (fun t _ => highOrderEnergy_nonneg m N (g.coeff t)) hA0 hrY
    (fun t ht => (hdiff t ht).1) (fun t ht => (hdiff t ht).2) hAR
  have hval := hb T ⟨hrT, le_rfl⟩
  simp only [hzsq] at hval
  have hmon : (∫ s in τ..T, highOrderEnergy (m + 1) N (g.coeff s)) ≤
      ∫ s in r..T, highOrderEnergy (m + 1) N (g.coeff s) :=
    intervalIntegral.integral_mono_interval hr.2 hτT.le le_rfl
      (Filter.Eventually.of_forall (fun s => highOrderEnergy_nonneg (m + 1) N (g.coeff s)))
      ((hcontR (m + 1)).intervalIntegrable_of_Icc hrT)
  exact (add_le_add (le_refl (y T)) (mul_le_mul_of_nonneg_left hmon hν.le)).trans hval

/-- The starting point of the estimate can move towards zero in the
induction. The terminal time stays fixed, independently of the order. -/
private theorem all_orders {ν A S T : ℝ} (hν : 0 < ν) (hS : 0 ≤ S)
    (hseed : ∀ (a : Field) (N : ℕ) (g : GalerkinSolution ν a N),
      coefficientDissipation N (g.coeff 0) ≤ A →
      (∫ s in (0 : ℝ)..T, highOrderEnergy 2 N (g.coeff s)) ≤ S)
    (m : ℕ) : ∀ τ : ℝ, 0 < τ → τ < T →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (a : Field) (N : ℕ) (g : GalerkinSolution ν a N),
      coefficientDissipation N (g.coeff 0) ≤ A →
      highOrderEnergy m N (g.coeff T) +
        ν * (∫ s in τ..T, highOrderEnergy (m + 1) N (g.coeff s)) ≤ B := by
  have h2 (τ : ℝ) (hτ : 0 < τ) (hτT : τ < T)
      (a : Field) (N : ℕ) (g : GalerkinSolution ν a N)
      (hinit : coefficientDissipation N (g.coeff 0) ≤ A) :
      (∫ s in τ..T, highOrderEnergy 2 N (g.coeff s)) ≤ S := by
    have hT := hτ.trans hτT
    apply le_trans _ (hseed a N g hinit)
    exact intervalIntegral.integral_mono_interval hτ.le hτT.le le_rfl
      (Filter.Eventually.of_forall (fun s => highOrderEnergy_nonneg 2 N (g.coeff s)))
      (((g.highOrderEnergy_continuousOn 2).mono
        (fun _ ht => ht.1)).intervalIntegrable_of_Icc hT.le)
  induction m with
  | zero =>
    intro τ hτ hτT
    have hh := (half_lt_self hτ).trans hτT
    obtain ⟨B, hB, hstep⟩ := order_step hν hτ hτT 0 hS hS
    refine ⟨B, hB, ?_⟩
    intro a N g hinit
    have hb := h2 (τ / 2) (half_pos hτ) hh a N g hinit
    refine hstep a N g (le_trans ?_ hb) hb
    apply intervalIntegral.integral_mono_on hh.le
    · exact ((g.highOrderEnergy_continuousOn 0).mono
        (fun _ hs => (half_pos hτ).le.trans hs.1)).intervalIntegrable_of_Icc hh.le
    · exact ((g.highOrderEnergy_continuousOn 2).mono
        (fun _ hs => (half_pos hτ).le.trans hs.1)).intervalIntegrable_of_Icc hh.le
    · intro s _
      exact (highOrderEnergy_le_succ 0 N (g.coeff s)).trans
        (highOrderEnergy_le_succ 1 N (g.coeff s))
  | succ m ih =>
    intro τ hτ hτT
    have hh := (half_lt_self hτ).trans hτT
    obtain ⟨Y, hY, hprev⟩ := ih (τ / 2) (half_pos hτ) hh
    obtain ⟨B, hB, hstep⟩ := order_step hν hτ hτT (m + 1) (div_nonneg hY hν.le) hS
    refine ⟨B, hB, ?_⟩
    intro a N g hinit
    refine hstep a N g ?_ (h2 (τ / 2) (half_pos hτ) hh a N g hinit)
    apply (le_div_iff₀ hν).mpr
    rw [mul_comm _ ν]
    exact (le_add_of_nonneg_left (highOrderEnergy_nonneg m N (g.coeff T))).trans
      (hprev a N g hinit)

/-- One cutoff-independent time with a uniform enstrophy bound on the slab
and a separate uniform bound at every Sobolev order at its right endpoint. -/
theorem smooth_slab (ν : ℝ) (hν : 0 < ν) (R : ℝ) (hR : 0 < R) :
    ∃ T B : ℝ, 0 < T ∧
      (∀ (n : ℕ) (a : SmoothDatum), canonicalD ν hν a n 0 ≤ R ^ 2 →
        ∀ t ∈ Icc (0 : ℝ) T, canonicalD ν hν a n t ≤ B) ∧
      ∀ m : ℕ, ∃ M : ℝ, ∀ (n : ℕ) (a : SmoothDatum), canonicalD ν hν a n 0 ≤ R ^ 2 →
        ‖(canonicalFamily ν hν a n).sobolevState m T‖ ≤ M := by
  let A := R ^ 2
  have hA : 0 ≤ A := (pow_pos hR 2).le
  let T := localGalerkinTime ν A
  have hT : 0 < T := localGalerkinTime_pos hν hA
  let S := 6 * (A + 1) * T + localGalerkinAccumulationBound ν A / ν
  have hS : 0 ≤ S := by
    have hacc := localGalerkinAccumulationBound_nonneg (ν := ν) hA
    dsimp only [S]
    positivity
  have hseed : ∀ (a : Field) (N : ℕ) (g : GalerkinSolution ν a N),
      coefficientDissipation N (g.coeff 0) ≤ A →
      (∫ s in (0 : ℝ)..T, highOrderEnergy 2 N (g.coeff s)) ≤ S :=
    fun _ _ g hinit => projected_seed hν hA g hinit
  refine ⟨T, 2 * (A + 1), hT, ?_, ?_⟩
  · intro n a hinit t ht
    exact (projected_barrier hν hA (canonicalFamily ν hν a n) hinit t ht).1
  · intro m
    obtain ⟨B, _, hb⟩ := all_orders hν hS hseed m (T / 2) (half_pos hT) (half_lt_self hT)
    refine ⟨Real.sqrt B, ?_⟩
    intro n a hinit
    let g := canonicalFamily ν hν a n
    have hi : 0 ≤ ∫ s in (T / 2)..T, highOrderEnergy (m + 1) (n + 1) (g.coeff s) :=
      intervalIntegral.integral_nonneg_of_forall (half_lt_self hT).le
        (fun s => highOrderEnergy_nonneg (m + 1) (n + 1) (g.coeff s))
    have hn : ‖g.sobolevState m T‖ ^ 2 ≤ B := by
      change ‖finiteSobolev m (n + 1) (g.coeff T)‖ ^ 2 ≤ B
      rw [← highOrderEnergy_eq_sobolev_norm_sq]
      exact (le_add_of_nonneg_right (mul_nonneg hν.le hi)).trans (hb a.val (n + 1) g hinit)
    exact (le_abs_self _).trans (Real.abs_le_sqrt hn)

end T3Liouville.R89
end
