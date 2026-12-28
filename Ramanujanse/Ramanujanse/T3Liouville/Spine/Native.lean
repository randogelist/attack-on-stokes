import Ramanujanse.T3Liouville.Spine.Statement
import Ramanujanse.T3Liouville.Spine.Coordinates
import MethbokeAddon.EhrenfestObstruction.PhysicalForcing
import SingularClosure.CriticalGalerkin
import SingularClosure.PhysicalProjection

/-! The canonical trajectories realize all static phase points.
The native energy comparison keeps each trajectory in its initial ball. -/
noncomputable section
set_option autoImplicit false
open Set Filter SingularClosure
open MethbokeAddon.EhrenfestObstruction AttackOnStokes.XRegular
namespace T3Liouville

abbrev state (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ) :=
  (canonicalFamily ν hν a n).coeff

theorem state_phase (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) : phase n (state ν hν a n t) := by
  let g := canonicalFamily ν hν a n
  exact ⟨g.cutoffCoeff_eq t ht, g.real_symmetry t ht, g.solenoidal t ht⟩

theorem realize_phase (ν : ℝ) (hν : 0 < ν) {n : ℕ} {x : FourierCoeff}
    (hx : phase n x) : ∃ a : SmoothDatum, state ν hν a n 0 = x := by
  have ha : SmoothSigmaZero (finiteSynthesis (n + 1) x) :=
    ⟨finiteSynthesis_contDiff _ _, finiteSynthesis_periodic _ _,
      finiteSynthesis_divergence_free _ _ hx.2.2, finiteSynthesis_meanZero_of_reality _ _ hx.2.1⟩
  let a : SmoothDatum := ⟨finiteSynthesis (n + 1) x, ha⟩
  refine ⟨a, ?_⟩
  have he : state ν hν a n 0 = cutoffCoeff (n + 1) x :=
    criticalGalerkin_initial_coeff (ν := ν) (N := n + 1) (c := x) hx.2.1
      (canonicalFamily ν hν a n)
  exact he.trans hx.1

theorem ball1_to_ball0 (ν : ℝ) {n : ℕ} {R : ℝ} {x : FourierCoeff}
    (hx : (native ν).ball1 n R x) : (native ν).ball0 n R x :=
  ⟨hx.1, (coefficientEnergy_le_dissipation (n + 1) x).trans hx.2⟩

theorem stay_in_ball (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ)
    {R : ℝ} (h : (native ν).ball0 n R (state ν hν a n 0))
    (t : ℝ) (ht : 0 ≤ t) : (native ν).ball0 n R (state ν hν a n t) :=
  ⟨state_phase ν hν a n t ht,
    ((canonicalFamily ν hν a n).coefficientEnergy_le_initial hν.le ht).trans h.2⟩

theorem rate_state (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ) (t : ℝ) :
    (native ν).rate ν n (state ν hν a n t) =
      canonicalD ν hν a n t ^ 2 / ν ^ 3 := rfl

theorem eventual_rate_drop (ν : ℝ) (hν : 0 < ν) (n : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∀ b : SmoothDatum,
      (native ν).rate ν n (state ν hν b n T) ≤
        (native ν).rate ν n (state ν hν b n 0) := by
  filter_upwards [eventual_contraction ν hν n] with T hT
  intro b
  rw [rate_state, rate_state]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (canonicalD_nonneg ν hν b n T) (hT b) 2) (pow_nonneg hν.le 3)

end T3Liouville
end
