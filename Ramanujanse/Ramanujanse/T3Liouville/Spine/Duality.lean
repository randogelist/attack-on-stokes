import Ramanujanse.T3Liouville.Spine.Native
import Ramanujanse.T3Liouville.Spine.Payment
import Ramanujanse.T3Liouville.Spine.Sharp

/-! The finite-dimensional analytic input is isolated in WindowApprox.
One polynomial approximates the whole fixed window on one energy ball.
No bound uniform in the cutoff, radius, degree or time is assumed. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory SingularClosure
open MethbokeAddon.EhrenfestObstruction AttackOnStokes.XRegular
open scoped ENNReal Topology
namespace T3Liouville

/-- Finite-time polynomial approximation with the Taylor terms through
degree three removed. The target derivative is final rate minus initial rate.
Only canonical finite systems occur here. -/
def WindowApprox (ν : ℝ) (hν : 0 < ν) : Prop :=
  ∀ (n : ℕ) (R : ℝ), 0 < R → ∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε →
    ∃ p : Poly Axis, 4 ≤ p.order ∧ ∀ b : SmoothDatum,
      (native ν).ball0 n R (state ν hν b n 0) →
      |p.eval (readAxis (state ν hν b n 0)) - paid ν hν b n T| ≤ ε ∧
      |(native ν).L n p (state ν hν b n 0) -
        ((native ν).rate ν n (state ν hν b n T) -
          (native ν).rate ν n (state ν hν b n 0))| ≤
        ε * (native ν).rate ν n (state ν hν b n 0)

variable {ν : ℝ} {hν : 0 < ν}

theorem paid_mono (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ)
    {s t : ℝ} (hst : s ≤ t) (ht : 0 ≤ t) :
    paid ν hν a n s ≤ paid ν hν a n t := by
  unfold paid
  apply ENNReal.toReal_mono (T3_CUTOFF_ACTION_LT_TOP ν hν a t ht n).ne
  unfold action
  exact lintegral_mono_set (show Icc (0 : ℝ) s ⊆ Icc 0 t from fun _ h => ⟨h.1, h.2.trans hst⟩)

/-- Above the transient time the terminal rate is bounded by the initial
rate at every point of the energy ball. Finite synthesis supplies that point. -/
theorem cofinal_jet (W : WindowApprox ν hν) (a : SmoothDatum) (n : ℕ)
    {R : ℝ} (hR : 0 < R) (hx : (native ν).ball0 n R (state ν hν a n 0)) :
    ∀ᶠ T : ℝ in atTop,
      (native ν).Jet ν n R (state ν hν a n 0) (paid ν hν a n T) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventual_rate_drop ν hν n] with T ht hd
  intro ε hε
  obtain ⟨p, hp, hb⟩ := W n R hR T ht ε hε
  refine ⟨p, hp, (hb a hx).1, ?_⟩
  intro y hy
  obtain ⟨b, rfl⟩ := realize_phase ν hν (n := n) (x := y) hy.1
  exact ⟨_, (native ν).rate_nonneg hν n (state ν hν b n T), hd b, (hb b hy).2⟩

theorem paid_le_of_bound (W : WindowApprox ν hν) (a : SmoothDatum) (n : ℕ)
    {R C : ℝ} (hR : 0 < R) (hx : (native ν).ball0 n R (state ν hν a n 0))
    (hC : 0 ≤ C) (hb : (native ν).BoundAt ν n R (state ν hν a n 0) C)
    (t : ℝ) (ht : 0 ≤ t) : paid ν hν a n t ≤ C := by
  obtain ⟨T, htT, hj⟩ := ((eventually_ge_atTop t).and (cofinal_jet W a n hR hx)).exists
  exact (paid_mono ν hν a n htT (ht.trans htT)).trans
    ((native ν).le_of_jet hC hb hj)

/-- The upper estimate uses no approximation input. -/
theorem bound_of_paid (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ)
    {R C : ℝ} (hx : (native ν).ball0 n R (state ν hν a n 0))
    (hb : ∀ t, 0 ≤ t → paid ν hν a n t ≤ C) :
    (native ν).BoundAt ν n R (state ν hν a n 0) C := by
  intro p hp
  let u : ℝ → Axis → ℝ := fun t => readAxis (state ν hν a n t)
  let f : ℝ → ℝ := fun t => p.eval (u t)
  have hc : ContinuousOn f (Ici 0) := by
    intro t ht
    exact p.eval_tendsto (l := 𝓝[Ici (0 : ℝ)] t) (u := u) (x := u t)
      (fun i => axis_continuous ν hν a n i t ht)
  have hd : Tendsto f atTop (𝓝 0) := by
    have hu := p.eval_tendsto (u := u) (x := 0) (l := atTop) (axis_decay ν hν a n)
    rw [p.eval_zero (lt_of_lt_of_le (by decide : 0 < (4 : ℕ)) hp.1)] at hu
    exact hu
  refine absolute_endpoint (f := f) hc (paid_continuous ν hν a n)
    (paid_zero ν hν a n) hd hb ?_
  intro t ht
  exact ⟨_, _, p.chain (u := u) (v := fieldAxis ν n (state ν hν a n t))
    (axis_deriv ν hν a n t ht), paid_deriv ν hν a n t ht,
    hp.2 _ (stay_in_ball ν hν a n hx t ht.le)⟩

/-- Equality of all nonnegative upper bounds expresses the sharp constant,
including the case of zero data. It requires no extremizing polynomial. -/
theorem EVALUATION_BOUND_IFF_ACTION_BOUND
    (W : WindowApprox ν hν) (a : SmoothDatum) (n : ℕ) {R C : ℝ}
    (hR : 0 < R) (hx : (native ν).ball0 n R (state ν hν a n 0)) (hC : 0 ≤ C) :
    (native ν).BoundAt ν n R (state ν hν a n 0) C ↔
      ∀ t, 0 ≤ t → paid ν hν a n t ≤ C :=
  ⟨paid_le_of_bound W a n hR hx hC, bound_of_paid ν hν a n hx⟩

end T3Liouville
end
