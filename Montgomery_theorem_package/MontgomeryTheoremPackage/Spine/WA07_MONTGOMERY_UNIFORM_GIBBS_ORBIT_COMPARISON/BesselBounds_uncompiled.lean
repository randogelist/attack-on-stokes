import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.Definitions_uncompiled
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalAverage

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MeasureTheory

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Every finite phase packet defines a continuous real signal. -/
theorem FinitePhasePacket.continuous_signal (P : FinitePhasePacket) :
    Continuous P.signal := by
  unfold FinitePhasePacket.signal
  fun_prop

/-- The normalized I0 integral is strictly positive. -/
theorem modifiedBesselI0_pos (z : ℝ) :
    0 < modifiedBesselI0 z := by
  have hne : (-Real.pi : ℝ) ≠ Real.pi := by
    nlinarith [Real.pi_pos]
  have hcont :
      Continuous (fun θ : ℝ => Real.cosh (z * Real.cos θ)) := by
    fun_prop
  obtain ⟨c, _hc, havg⟩ :=
    exists_eq_interval_average
      (f := fun θ : ℝ => Real.cosh (z * Real.cos θ))
      hne hcont.continuousOn
  rw [modifiedBesselI0, ← havg]
  exact Real.cosh_pos _

@[simp] theorem modifiedBesselI0_zero :
    modifiedBesselI0 0 = 1 := by
  simp [modifiedBesselI0]


/-- The symmetric I0 average is at least one. -/
theorem modifiedBesselI0_ge_one (z : ℝ) :
    1 ≤ modifiedBesselI0 z := by
  have hne : (-Real.pi : ℝ) ≠ Real.pi := by
    nlinarith [Real.pi_pos]
  have hcont :
      Continuous (fun θ : ℝ => Real.cosh (z * Real.cos θ)) := by
    fun_prop
  obtain ⟨c, _hc, havg⟩ :=
    exists_eq_interval_average
      (f := fun θ : ℝ => Real.cosh (z * Real.cos θ))
      hne hcont.continuousOn
  rw [modifiedBesselI0, ← havg]
  exact Real.one_le_cosh _

/-- Subgaussian upper bound for the symmetric I0 average. -/
theorem modifiedBesselI0_le_exp_half_sq (z : ℝ) :
    modifiedBesselI0 z ≤ Real.exp (z ^ 2 / 2) := by
  have hne : (-Real.pi : ℝ) ≠ Real.pi := by
    nlinarith [Real.pi_pos]
  have hcont :
      Continuous (fun θ : ℝ => Real.cosh (z * Real.cos θ)) := by
    fun_prop
  obtain ⟨c, _hc, havg⟩ :=
    exists_eq_interval_average
      (f := fun θ : ℝ => Real.cosh (z * Real.cos θ))
      hne hcont.continuousOn
  rw [modifiedBesselI0, ← havg]
  calc
    Real.cosh (z * Real.cos c)
      ≤ Real.exp ((z * Real.cos c) ^ 2 / 2) :=
        Real.cosh_le_exp_half_sq _
    _ ≤ Real.exp (z ^ 2 / 2) := by
      apply Real.exp_le_exp.mpr
      have hc : (Real.cos c) ^ 2 ≤ 1 := Real.cos_sq_le_one c
      have hz : 0 ≤ z ^ 2 := sq_nonneg z
      have hmul :
          z ^ 2 * (Real.cos c) ^ 2 ≤ z ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hc hz
      nlinarith [hmul]


/-- Every registered Gibbs block moment is strictly positive. -/
theorem GibbsRequest.blockMoment_pos (q : GibbsRequest) :
    0 < q.blockMoment := by
  have hne : q.left ≠ q.right := ne_of_lt q.left_lt_right
  have hcont :
      Continuous (fun t : ℝ =>
        Real.exp (q.tilt * q.packet.signal t)) := by
    fun_prop [FinitePhasePacket.continuous_signal]
  obtain ⟨c, _hc, havg⟩ :=
    exists_eq_interval_average
      (f := fun t : ℝ =>
        Real.exp (q.tilt * q.packet.signal t))
      hne hcont.continuousOn
  rw [GibbsRequest.blockMoment, ← havg]
  exact Real.exp_pos _

/-- The torus pressure is always a finite real number built from positive I0 factors. -/
theorem GibbsRequest.torusPressure_finite (q : GibbsRequest) :
    ∀ i : Fin q.packet.n,
      0 < modifiedBesselI0
        (q.tilt * (q.packet.coefficient i).radius) := by
  intro i
  exact modifiedBesselI0_pos _

/--
Finite theorem target for the shell regime.

The classical inequality is stronger (one may use z^2/4), but z^2/2 is
already sufficient for the WA07 multiscale Chernoff receiver and follows
naturally from the subgaussian cosh estimate in Mathlib.
-/
def QuadraticBesselUpper : Prop :=
  ∀ z : ℝ,
    Real.log (modifiedBesselI0 z) ≤ z ^ 2 / 2


/-- The quadratic Bessel upper target is theoremic. -/
theorem quadraticBesselUpper : QuadraticBesselUpper := by
  intro z
  exact (Real.log_le_iff_le_exp (modifiedBesselI0_pos z)).2
    (modifiedBesselI0_le_exp_half_sq z)

/--
Finite theorem target for the saturating face regime.

A standard small-arc argument gives such a universal C: for z >= 1,
I0(z) is at least a constant multiple of exp(z)/sqrt(z), while bounded
z are absorbed by the additive constant.
-/
def LinearBesselLower : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ z : ℝ, 0 ≤ z →
      z - C * (1 + Real.log (1 + z)) ≤
        Real.log (modifiedBesselI0 z)

/-- Squared Euclidean coefficient mass of one finite packet. -/
def FinitePhasePacket.squareMass (P : FinitePhasePacket) : ℝ :=
  ∑ i : Fin P.n, (P.coefficient i).radius ^ 2

/-- Total Euclidean coefficient mass of one finite packet. -/
def FinitePhasePacket.amplitudeMass (P : FinitePhasePacket) : ℝ :=
  ∑ i : Fin P.n, (P.coefficient i).radius

/--
The quadratic I0 inequality gives the Gaussian torus-pressure upper bound
used by every high-shell request.
-/
theorem GibbsRequest.torusPressure_le_quadratic
    (hI0 : QuadraticBesselUpper) (q : GibbsRequest) :
    q.torusPressure ≤
      q.tilt ^ 2 / 2 * q.packet.squareMass := by
  unfold GibbsRequest.torusPressure FinitePhasePacket.squareMass
  calc
    ∑ i : Fin q.packet.n,
        Real.log
          (modifiedBesselI0
            (q.tilt * (q.packet.coefficient i).radius))
      ≤ ∑ i : Fin q.packet.n,
          (q.tilt * (q.packet.coefficient i).radius) ^ 2 / 2 := by
            exact Finset.sum_le_sum fun i _ => hI0 _
    _ = q.tilt ^ 2 / 2 *
        ∑ i : Fin q.packet.n, (q.packet.coefficient i).radius ^ 2 := by
          simp only [mul_pow]
          ring

/--
The linear I0 lower bound converts torus pressure into total packet amplitude,
up to the explicit entropy correction.
-/
theorem GibbsRequest.torusPressure_ge_linear
    (hI0 : LinearBesselLower) (q : GibbsRequest) :
    ∃ C : ℝ, 0 ≤ C ∧
      q.tilt * q.packet.amplitudeMass -
          C * ∑ i : Fin q.packet.n,
            (1 + Real.log
              (1 + q.tilt * (q.packet.coefficient i).radius))
        ≤ q.torusPressure := by
  obtain ⟨C, hC, hI0C⟩ := hI0
  refine ⟨C, hC, ?_⟩
  unfold GibbsRequest.torusPressure FinitePhasePacket.amplitudeMass
  have hr (i : Fin q.packet.n) :
      0 ≤ (q.packet.coefficient i).radius := by
    unfold HarmonicCoefficient.radius
    positivity
  have hz (i : Fin q.packet.n) :
      0 ≤ q.tilt * (q.packet.coefficient i).radius :=
    mul_nonneg q.tilt_nonneg (hr i)
  have hsum :
      ∑ i : Fin q.packet.n,
          (q.tilt * (q.packet.coefficient i).radius -
            C * (1 + Real.log
              (1 + q.tilt * (q.packet.coefficient i).radius)))
        ≤
      ∑ i : Fin q.packet.n,
          Real.log
            (modifiedBesselI0
              (q.tilt * (q.packet.coefficient i).radius)) := by
    exact Finset.sum_le_sum fun i _ => hI0C _ (hz i)
  calc
    q.tilt * ∑ i : Fin q.packet.n, (q.packet.coefficient i).radius -
        C * ∑ i : Fin q.packet.n,
          (1 + Real.log
            (1 + q.tilt * (q.packet.coefficient i).radius))
      =
        ∑ i : Fin q.packet.n,
          (q.tilt * (q.packet.coefficient i).radius -
            C * (1 + Real.log
              (1 + q.tilt * (q.packet.coefficient i).radius))) := by
          simp [Finset.mul_sum, Finset.sum_sub_distrib]
    _ ≤ _ := hsum

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
