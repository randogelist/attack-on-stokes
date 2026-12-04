import Spine.Bridges.O2PeriodicSignedWork

/-!
# O2: relative signed-work depletion

The remaining estimate can retain a fixed absorbable fraction of the
actual weighted critical dissipation. Only the residual nonlinear work
must be sublinear on arbitrarily long common horizons, on cofinal finite
cutoffs for each original physical weak path.

This receives an analytical hypothesis, not a proof of that hypothesis.
The native finite-mode balance is still an explicit input. No positivity,
summability or regularity of the full critical Fourier charge is assumed
at the start of the argument.

Caution: these weights are anchored at time zero. The resulting condition
can be stronger than eventual admission alone, since a positive-time
singular prefix is not removed by the weight. A translated-window variant
requires the corresponding native finite-mode balance on that interval.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace AttackOnStokes.Bridges.O2PeriodicRelativeWork

open MeasureTheory Set Filter
open scoped ENNReal BigOperators
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM
open O2PeriodicSignedWork

noncomputable section

def weightedDissipation (d q : ℕ) (T : ℝ)
    (F : Finset (Lattice d)) (u : ℝ → Field (periodic d)) : ℝ :=
  ∫ t in Icc 0 T, momentWeight q T t * finiteSq d (q+2) F (u t)

/-- The margin eta may depend on the initial datum, but not on the time
horizon, weak path or cutoff. The small residual is uniform over paths.
Only the cofinal enlarged cutoff can depend on the individual path. -/
def RelativeWorkDepletion (d q : ℕ) (ν : ℝ) : Prop :=
  ∀ a : Field (periodic d), Admissible (periodic d) a →
    ∃ η : ℝ, 0 ≤ η ∧ η < 1 ∧
      ∀ ε : ℝ, 0 < ε → ∀ T₀ : ℝ, 0 < T₀ →
        ∃ T : ℝ, T₀ ≤ T ∧
          ∀ p : LHPath (periodic d) ν a,
            ∀ F : Finset (Lattice d),
              ∃ G : Finset (Lattice d), F ⊆ G ∧
                workIntegral d q T G p.1 ≤
                  η * ν * weightedDissipation d q T G p.1 + ε*T

theorem long_time_error (q : ℕ) {ν T : ℝ}
    (hν : 0 < ν) (hT : 0 < T) (h : (q : ℝ)+1 ≤ ν*T) (E : ℝ) :
    T*(weightError q ν T * E) = ((q : ℝ)+1)*E := by
  have H : ((q : ℝ)+1)/(ν*T) ≤ 1 :=
    (div_le_iff₀ (mul_pos hν hT)).2 (by simpa using h)
  unfold weightError
  rw [max_eq_left H, one_pow, mul_one]
  field_simp [hT.ne'] <;> ring

/-- Absorb the relative work term without discarding the signed
interaction. This scalar step is valid on every individual finite set. -/
theorem absorb_relative {V W E R B η ν : ℝ}
    (hη : 0 ≤ η) (hη1 : η < 1) (hν : 0 < ν)
    (energy : ν*V ≤ E+W)
    (work : W ≤ η*ν*V+R)
    (budget : E+R ≤ (1-η)*ν*B) :
    W ≤ ν*B-E := by
  have hp : 0 < (1-η)*ν := mul_pos (sub_pos.mpr hη1) hν
  have hv : V ≤ B := by
    apply le_of_mul_le_mul_left _ hp
    have h : (1-η)*ν*V ≤ E+R := by linarith only [energy, work]
    exact h.trans budget
  have hm := mul_le_mul_of_nonneg_left hv (mul_nonneg hη hν.le)
  linarith only [work, hm, budget]

/-- At a suitably long common horizon, relative work depletion gives
the previously registered absolute signed upper cap, on the very same
cofinal family of Fourier cutoffs. -/
theorem signedWorkBudget_of_relative (d q : ℕ) (D ν : ℝ)
    (hD : 0 < D) (hν : 0 < ν)
    (calibration : NativeFiniteBalance d q ν)
    (depletion : RelativeWorkDepletion d q ν) :
    SignedWorkBudget d q D ν := by
  intro a ha
  obtain ⟨η, hη, hη1, dep⟩ := depletion a ha
  let b : ℝ := ((ν/(2*D))^2)/2
  have hb : 0 < b := by dsimp [b]; positivity
  have hsmall : ENNReal.ofReal b < criticalThreshold D ν := by
    unfold criticalThreshold
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    change ((ν/(2*D))^2)/2 < _
    nlinarith only [show 0 < (ν/(2*D))^2 by positivity]
  let C : ℝ := ((q : ℝ)+1)*‖a‖^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hh : 0 < halfWeight q := by unfold halfWeight; positivity
  let A : ℝ := (1-η)*ν*halfWeight q*b/2
  have hA : 0 < A := by
    dsimp [A]
    exact div_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr hη1) hν) hh) hb) (by norm_num)
  let ε : ℝ := A/2
  have hε : 0 < ε := div_pos hA (by norm_num)
  let T₀ : ℝ := 1 + ((q : ℝ)+1)/ν + C/ε
  have hq : 0 < ((q : ℝ)+1) := by positivity
  have hT₀ : 0 < T₀ := by dsimp [T₀]; positivity
  obtain ⟨T, hT₀T, caps⟩ := dep ε hε T₀ hT₀
  have hT := hT₀.trans_le hT₀T
  have hlong : (q : ℝ)+1 ≤ ν*T := by
    have h1 : ((q : ℝ)+1)/ν ≤ T := by
      have h2 : 0 ≤ C/ε := div_nonneg hC hε.le
      dsimp only [T₀] at hT₀T
      linarith
    have h2 := (div_le_iff₀ hν).mp h1
    simpa only [mul_comm T ν] using h2
  have hCbound : C ≤ ε*T := by
    have h1 : C/ε ≤ T := by
      have h2 : 0 ≤ ((q : ℝ)+1)/ν := div_nonneg hq.le hν.le
      dsimp only [T₀] at hT₀T
      linarith
    have h2 := (div_le_iff₀ hε).mp h1
    simpa only [mul_comm T ε] using h2
  have herr : T*(weightError q ν T * ‖a‖^2) = C :=
    long_time_error q hν hT hlong _
  refine ⟨T, b, hT, hb.le, hsmall, ?_⟩
  intro p F
  obtain ⟨G, hFG, hG⟩ := caps p F
  refine ⟨G, hFG, ?_⟩
  have energy := weighted_budget hν hT (calibration a p T hT) G
  change ν*weightedDissipation d q T G p.1 ≤
    T*(weightError q ν T * ‖a‖^2) + workIntegral d q T G p.1 at energy
  have budget :
      T*(weightError q ν T * ‖a‖^2) + ε*T ≤
        (1-η)*ν*(halfWeight q*(T/2*b)) := by
    rw [herr]
    calc
      C+ε*T ≤ ε*T+ε*T := add_le_add_right hCbound _
      _ = A*T := by dsimp [ε]; ring
      _ = _ := by dsimp [A]; ring
  have W := absorb_relative hη hη1 hν energy hG budget
  simpa only [mul_assoc] using W

theorem O2_PERIODIC_ADMISSION_OF_RELATIVE_WORK
    (d : ℕ) (hd : 4 ≤ d) (D ν : ℝ) (hD : 0 < D) (hν : 0 < ν)
    (calibration : NativeFiniteBalance d (d-4) ν)
    (depletion : RelativeWorkDepletion d (d-4) ν) :
    HilbertAdmission (periodic d) (torusSq d (d-2)) D ν :=
  O2_PERIODIC_ADMISSION_OF_SIGNED_WORK d hd D ν hν calibration
    (signedWorkBudget_of_relative d (d-4) D ν hD hν calibration depletion)

#check @absorb_relative
#check @O2_PERIODIC_ADMISSION_OF_RELATIVE_WORK

end
end AttackOnStokes.Bridges.O2PeriodicRelativeWork
