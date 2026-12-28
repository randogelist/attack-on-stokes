import Ramanujanse.T3Liouville.Converse.Spine.Loss

/-! A single near-maximizer at the initial point captures all payments
on this trajectory simultaneously. The same unit ball is used at both ends. -/
noncomputable section
set_option autoImplicit false
open Set Filter SingularClosure MethbokeAddon.EhrenfestObstruction
open AttackOnStokes.XRegular
open scoped Topology

namespace T3Liouville.Converse

variable (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ)

def dropAt (p : Poly Axis) (t : ℝ) : ℝ :=
  p.eval (readAxis (state ν hν a n 0)) - p.eval (readAxis (state ν hν a n t))

theorem drop_le_payment {R : ℝ} (hx : (native ν).ball0 n R (state ν hν a n 0))
    {p : Poly Axis} (hp : (native ν).UnitTest ν n R p) (t : ℝ) (ht : 0 ≤ t) :
    dropAt ν hν a n p t ≤ paid ν hν a n t := by
  let u := fun s : ℝ => readAxis (state ν hν a n s)
  let f := fun s : ℝ => p.eval (u s)
  have hc : ContinuousOn f (Ici 0) := by
    intro s hs
    exact p.eval_tendsto (l := 𝓝[Ici (0 : ℝ)] s) (u := u) (x := u s)
      (fun i => axis_continuous ν hν a n i s hs)
  have hd : ∀ s ∈ interior (Ici (0 : ℝ)),
      ∃ d : ℝ, HasDerivAt (fun z => f z + paid ν hν a n z) d s ∧ 0 ≤ d := by
    rw [interior_Ici]
    intro s hs
    have hs' : 0 < s := hs
    have hf : HasDerivAt f ((native ν).L n p (state ν hν a n s)) s :=
      p.chain (u := u) (v := fieldAxis ν n (state ν hν a n s))
        (axis_deriv ν hν a n s hs')
    have hu := (abs_le.mp (hp.2 _ (stay_in_ball ν hν a n hx s hs'.le))).1
    rw [rate_state] at hu
    refine ⟨_, hf.add (paid_deriv ν hν a n s hs'), ?_⟩
    linarith only [hu]
  have hm : MonotoneOn (fun s => f s + paid ν hν a n s) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (hc.add (paid_continuous ν hν a n)) ?_ ?_
    · intro s hs
      obtain ⟨_, hr, _⟩ := hd s hs
      exact hr.differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨_, hr, hle⟩ := hd s hs
      exact hle.trans_eq hr.deriv.symm
  have hh : f 0 + paid ν hν a n 0 ≤ f t + paid ν hν a n t :=
    hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  rw [paid_zero, add_zero] at hh
  change f 0 - f t ≤ _
  linarith only [hh]

theorem restart_total (b : SmoothDatum) {t : ℝ} (ht : 0 ≤ t)
    (hb : state ν hν b n 0 = state ν hν a n t) :
    totalAction ν hν a n = paid ν hν a n t + totalAction ν hν b n := by
  apply le_antisymm
  · apply total_le_of_payments
    intro s hs
    rcases le_total s t with hst | hts
    · exact (paid_mono ν hν a n hst ht).trans (le_add_of_nonneg_right (total_nonneg ν hν b n))
    rw [R89.paid_split ν hν a b n ht hts hb]
    exact add_le_add (le_refl _) (paid_le_total ν hν b n _ (sub_nonneg.mpr hts))
  · rw [add_comm, ← le_sub_iff_add_le]
    apply total_le_of_payments
    intro s hs
    have hts : t ≤ s + t := le_add_of_nonneg_left hs
    have hu := paid_le_total ν hν a n (s + t) (add_nonneg hs ht)
    rw [R89.paid_split ν hν a b n ht hts hb, add_sub_cancel_right] at hu
    exact le_sub_iff_add_le.mpr ((add_comm _ _).le.trans hu)

def normDrop (R t : ℝ) : ℝ :=
  evaluationNorm ν n R (state ν hν a n 0) -
    evaluationNorm ν n R (state ν hν a n t)

theorem normDrop_eq_payment {R : ℝ} (hR : 0 < R)
    (hx : (native ν).ball0 n R (state ν hν a n 0)) (t : ℝ) (ht : 0 ≤ t) :
    normDrop ν hν a n R t = paid ν hν a n t := by
  obtain ⟨b, hb⟩ := realize_phase ν hν (n := n) (x := state ν hν a n t)
    (state_phase ν hν a n t ht)
  have hy := stay_in_ball ν hν a n hx t ht
  rw [← hb] at hy
  unfold normDrop
  rw [← hb, EVALUATION_NORM_EQ_TOTAL_ACTION_NATIVE hν a n hR hx,
    EVALUATION_NORM_EQ_TOTAL_ACTION_NATIVE hν b n hR hy, restart_total ν hν a n b ht hb,
    add_sub_cancel_right]

/-- Selection precedes the choice of observation time. -/
theorem one_test_all_times {R : ℝ} (hR : 0 < R)
    (hx : (native ν).ball0 n R (state ν hν a n 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Poly Axis, (native ν).UnitTest ν n R p ∧
      ∀ t : ℝ, 0 ≤ t →
        paid ν hν a n t - ε < dropAt ν hν a n p t ∧
        dropAt ν hν a n p t ≤ paid ν hν a n t := by
  obtain ⟨p, hp, hlo, _⟩ := select_unit_near ν hν a n hR hx hε
  refine ⟨p, hp, fun t ht => ⟨?_, drop_le_payment ν hν a n hx hp t ht⟩⟩
  obtain ⟨b, hb⟩ := realize_phase ν hν (n := n) (x := state ν hν a n t)
    (state_phase ν hν a n t ht)
  have hy := stay_in_ball ν hν a n hx t ht
  rw [← hb] at hy
  have hu : (native ν).BoundAt ν n R (state ν hν b n 0) (totalAction ν hν b n) :=
    bound_of_paid ν hν b n hy (paid_le_total ν hν b n)
  have htst : p.eval (readAxis (state ν hν b n 0)) ≤ totalAction ν hν b n :=
    (le_abs_self _).trans (hu p hp)
  rw [restart_total ν hν a n b ht hb] at hlo
  unfold dropAt
  rw [← hb]
  linarith only [hlo, htst]

def DropEscape (times : ℕ → ℝ) : Prop :=
  ∃ (R : ℝ) (p : ℕ → Poly Axis), 0 < R ∧
    (∀ n, (native ν).ball1 n R (state ν hν a n 0)) ∧
    (∀ n, (native ν).UnitTest ν n R (p n)) ∧
    Tendsto (fun n => dropAt ν hν a n (p n) (times n)) atTop atTop

theorem drop_iff_payment (times : ℕ → ℝ) (ht : ∀ n, 0 ≤ times n) :
    DropEscape ν hν a times ↔
      Tendsto (fun n => paid ν hν a n (times n)) atTop atTop := by
  constructor
  · rintro ⟨R, p, _, hx, hp, he⟩
    exact tendsto_atTop_mono (fun n =>
      drop_le_payment ν hν a n (ball1_to_ball0 ν (hx n)) (hp n) _ (ht n)) he
  · intro he
    obtain ⟨R, hR, hinit⟩ := initial_ball ν hν a
    have hx : ∀ n, (native ν).ball1 n R (state ν hν a n 0) :=
      fun n => ⟨state_phase ν hν a n 0 le_rfl, hinit n⟩
    obtain ⟨p, hp⟩ := Classical.axiomOfChoice (fun n =>
      one_test_all_times ν hν a n hR (ball1_to_ball0 ν (hx n)) zero_lt_one)
    refine ⟨R, p, hR, hx, fun n => (hp n).1, ?_⟩
    apply tendsto_atTop.mpr
    intro C
    filter_upwards [he.eventually (eventually_ge_atTop (C + 1))] with n hn
    have hlo := ((hp n).2 (times n) (ht n)).1
    change C + 1 ≤ paid ν hν a n (times n) at hn
    exact (le_sub_iff_add_le.mpr hn).trans hlo.le

end T3Liouville.Converse
end
