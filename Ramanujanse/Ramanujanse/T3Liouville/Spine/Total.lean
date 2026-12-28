import Ramanujanse.T3Liouville.Spine.Fixed

/-! The two real suprema are taken only after accounting for nonemptiness
and boundedness. At fixed cutoff this requires no universal regularity. -/
noncomputable section
set_option autoImplicit false
open Set Filter SingularClosure
open MethbokeAddon.EhrenfestObstruction AttackOnStokes.XRegular
namespace T3Liouville

def payments (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ) : Set ℝ :=
  {u | ∃ t : ℝ, 0 ≤ t ∧ paid ν hν a n t = u}

def totalAction (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ) : ℝ :=
  sSup (payments ν hν a n)

theorem payments_bdd (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ) :
    BddAbove (payments ν hν a n) := by
  obtain ⟨R, _, hR⟩ := initial_ball ν hν a
  obtain ⟨B, hb⟩ := fixed_action_bound ν hν R n
  refine ⟨B, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact hb a (hR n) t ht

theorem paid_le_total (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) : paid ν hν a n t ≤ totalAction ν hν a n :=
  le_csSup (payments_bdd ν hν a n) ⟨t, ht, rfl⟩

theorem total_nonneg (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ) :
    0 ≤ totalAction ν hν a n := by
  simpa only [paid_zero] using paid_le_total ν hν a n 0 le_rfl

theorem total_le_of_payments (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ)
    {C : ℝ} (h : ∀ t, 0 ≤ t → paid ν hν a n t ≤ C) :
    totalAction ν hν a n ≤ C := by
  unfold totalAction
  apply csSup_le
  · exact ⟨0, 0, le_rfl, paid_zero ν hν a n⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact h t ht

/-- Zero is included explicitly, as in the nonnegative operator norm. -/
def values (ν : ℝ) (n : ℕ) (R : ℝ) (x : FourierCoeff) : Set ℝ :=
  {z | z = 0 ∨ ∃ p : Poly Axis, (native ν).UnitTest ν n R p ∧
    |p.eval (readAxis x)| = z}

def evaluationNorm (ν : ℝ) (n : ℕ) (R : ℝ) (x : FourierCoeff) : ℝ :=
  sSup (values ν n R x)

theorem values_le_total (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ)
    {R : ℝ} (hx : (native ν).ball0 n R (state ν hν a n 0)) :
    totalAction ν hν a n ∈ upperBounds (values ν n R (state ν hν a n 0)) := by
  rintro _ (rfl | ⟨p, hp, rfl⟩)
  · exact total_nonneg ν hν a n
  · exact bound_of_paid ν hν a n hx (paid_le_total ν hν a n) p hp

/-- The nontrivial inequality for this direction is from the chain rule.
There is no polynomial approximation or compactness premise. -/
theorem evaluationNorm_le_total (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ)
    {R : ℝ} (hx : (native ν).ball0 n R (state ν hν a n 0)) :
    evaluationNorm ν n R (state ν hν a n 0) ≤ totalAction ν hν a n :=
  csSup_le (s := values ν n R (state ν hν a n 0))
    ⟨0, Or.inl rfl⟩ (fun _ hz => values_le_total ν hν a n hx hz)

theorem EVALUATION_NORM_EQ_TOTAL_ACTION {ν : ℝ} {hν : 0 < ν}
    (W : WindowApprox ν hν) (a : SmoothDatum) (n : ℕ) {R : ℝ}
    (hR : 0 < R) (hx : (native ν).ball0 n R (state ν hν a n 0)) :
    evaluationNorm ν n R (state ν hν a n 0) = totalAction ν hν a n := by
  refine le_antisymm (evaluationNorm_le_total ν hν a n hx) ?_
  have hb : BddAbove (values ν n R (state ν hν a n 0)) :=
    ⟨_, values_le_total ν hν a n hx⟩
  have hn : 0 ≤ evaluationNorm ν n R (state ν hν a n 0) :=
    le_csSup hb (Or.inl rfl)
  apply total_le_of_payments
  apply paid_le_of_bound W a n hR hx hn
  intro p hp
  exact le_csSup hb (Or.inr ⟨p, hp, rfl⟩)

end T3Liouville
end
