import MMSMPhysical.TotalAction.Realize.Spine.Translated
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
BX35. Rescaled Fourier profiles on fixed frequency balls. Pointwise
convergence and the linear envelope from (75) give the local integrals.
Only the limiting weighted square needs to be integrable on the full
space. No global integrable envelope for the evolving profile is used.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace MMSMPhysical.TotalAction.Realize.Late

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- At the half-strip cutoff the change y = 2π√t ξ gives these balls. -/
def profileBall (d : ℕ) (ν : ℝ) (m : ℕ) : Set X :=
  Metric.closedBall 0 ((2 : ℝ)^m * Real.sqrt (2 * scale d ν))

def profileWeight (d : ℕ) (y : X) : ℝ :=
  ((2 * Real.pi)^d)⁻¹ * ‖y‖^(d-1)

theorem profileWeight_nonneg (d : ℕ) (y : X) : 0 ≤ profileWeight d y := by
  unfold profileWeight
  positivity

theorem profileWeight_continuous (d : ℕ) : Continuous (profileWeight (X := X) d) :=
  continuous_const.mul (continuous_norm.pow _)

theorem profileBall_mono (d : ℕ) (ν : ℝ) :
    Monotone (profileBall (X := X) d ν) := by
  intro i j hij
  exact Metric.closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hij)
      (Real.sqrt_nonneg _))

theorem profileBall_cover (d : ℕ) {ν : ℝ} (hv : 0 < ν) :
    (⋃ m, profileBall (X := X) d ν m) = univ := by
  have hr : 0 < Real.sqrt (2 * scale d ν) :=
    Real.sqrt_pos.mpr (mul_pos (by norm_num) (scale_pos d hv))
  apply Set.eq_univ_of_forall
  intro y
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (dist y 0 / Real.sqrt (2 * scale d ν))
    (show (1 : ℝ) < 2 by norm_num)
  exact Set.mem_iUnion.mpr ⟨m, Metric.mem_closedBall.mpr ((div_lt_iff₀ hr).mp hm).le⟩

variable [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} {d : ℕ} {ν : ℝ} {trunc : ℕ → ℝ → ℝ}
variable {V : ℝ → X → Y} {Vlim : X → Y}

/-- For X the angular frequency space, V t is the rescaled velocity and
Vlim the Gaussian times the linear projected moment. The last identity
is only needed for sufficiently late times on each fixed ball. -/
structure BallLimit (μ : Measure X) (d : ℕ) (ν : ℝ) (trunc : ℕ → ℝ → ℝ)
    (V : ℝ → X → Y) (Vlim : X → Y) where
  B : ℝ
  measurable : ∀ᶠ t : ℝ in atTop, AEStronglyMeasurable (V t) μ
  envelope : ∀ᶠ t : ℝ in atTop, ∀ᵐ y ∂μ, ‖V t y‖ ≤ B * ‖y‖
  pointwise : ∀ᵐ y ∂μ, Tendsto (fun t => V t y) atTop (𝓝 (Vlim y))
  integrable : Integrable (fun y => profileWeight d y * ‖Vlim y‖ ^ 2) μ
  rescaled : ∀ m, ∀ᶠ t : ℝ in atTop,
    t ^ ((d : ℝ) + 1/2) * trunc m t =
      ∫ y in profileBall d ν m, profileWeight d y * ‖V t y‖ ^ 2 ∂μ

def profileIntegral (μ : Measure X) (d : ℕ) (Vlim : X → Y) : ℝ :=
  ∫ y, profileWeight d y * ‖Vlim y‖ ^ 2 ∂μ

def profileMass (μ : Measure X) (d : ℕ) (ν : ℝ) (Vlim : X → Y) (m : ℕ) : ℝ :=
  ∫ y in profileBall d ν m, profileWeight d y * ‖Vlim y‖ ^ 2 ∂μ

variable [ProperSpace X]

theorem BallLimit.exhaust (p : BallLimit μ d ν trunc V Vlim) (hv : 0 < ν) :
    Tendsto (profileMass μ d ν Vlim) atTop (𝓝 (profileIntegral μ d Vlim)) := by
  have hm (m : ℕ) : MeasurableSet (profileBall (X := X) d ν m) :=
    (isCompact_closedBall (0 : X) ((2 : ℝ)^m * Real.sqrt (2 * scale d ν))).measurableSet
  have hh := tendsto_setIntegral_of_monotone hm (profileBall_mono d ν)
    (p.integrable.integrableOn (s := ⋃ m, profileBall d ν m))
  rw [profileBall_cover d hv, Measure.restrict_univ] at hh
  exact hh

variable [IsFiniteMeasureOnCompacts μ]

theorem BallLimit.on_ball (p : BallLimit μ d ν trunc V Vlim) (m : ℕ) :
    Tendsto (fun t : ℝ => t ^ ((d : ℝ) + 1/2) * trunc m t) atTop
      (𝓝 (profileMass μ d ν Vlim m)) := by
  let s : Set X := profileBall d ν m
  let g : X → ℝ := fun y => profileWeight d y * (p.B * ‖y‖) ^ 2
  have hc : Continuous g := (profileWeight_continuous d).mul
    ((continuous_const.mul continuous_norm).pow 2)
  have hg : Integrable g (μ.restrict s) :=
    hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hlim : Tendsto (fun t : ℝ =>
      ∫ y, profileWeight d y * ‖V t y‖ ^ 2 ∂μ.restrict s) atTop
      (𝓝 (profileMass μ d ν Vlim m)) := by
    unfold profileMass
    refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hg ?_
    · filter_upwards [p.measurable] with t ht
      exact ((profileWeight_continuous d).aestronglyMeasurable).mul
        (((ht.mono_measure Measure.restrict_le_self).norm).pow 2)
    · filter_upwards [p.envelope] with t ht
      filter_upwards [ae_restrict_of_ae ht] with y hy
      rw [Real.norm_of_nonneg (mul_nonneg (profileWeight_nonneg d y) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2)
        (profileWeight_nonneg d y)
    · filter_upwards [ae_restrict_of_ae p.pointwise] with y hy
      exact (hy.norm.pow 2).const_mul (profileWeight d y)
  refine hlim.congr' ?_
  filter_upwards [p.rescaled m] with t ht
  exact ht.symm

/-- Fill both limiting fields of the translated estimate. The compatible
strip witnesses still refer to the very same truncation used above. -/
def BallLimit.translated (p : BallLimit μ d ν trunc V Vlim) (hv : 0 < ν)
    (R e : ℝ → ℝ) (M C : ℝ)
    (splitting : Split (((d : ℝ)+2)/2) (e 0) M C e)
    (nonneg : ∀ t, 0 ≤ t → 0 ≤ e t)
    (strip : ∀ t : ℝ, 0 < t → Eligible d ν (e (t/2)) (t/2) →
      ∃ u : Strip d ν (e (t/2)) (t/2) (radius d ν (t/2)) (R t),
        ∀ m, trunc m t = u.trunc m) :
    Translated d ν (profileIntegral μ d Vlim) R where
  e := e
  M := M
  C := C
  splitting := splitting
  nonneg := nonneg
  trunc := trunc
  strip := strip
  mass := profileMass μ d ν Vlim
  local_limit := p.on_ball
  exhaustion := p.exhaust hv

end MMSMPhysical.TotalAction.Realize.Late
end
