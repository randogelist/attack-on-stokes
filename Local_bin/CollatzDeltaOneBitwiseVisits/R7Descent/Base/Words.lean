-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import Level.Five.Main

/-!
# Visits above an arbitrary entrance threshold

Only the mass at the end of the initial comparison and the height of
the seed affect selection of the terminal words. The path from that
seed to a prescribed target can be supplied afterwards.
-/

@[expose] public section

namespace CollatzLocal.Gate

open Finset CollatzPosDens.Level.FixedTime Five Five.LateSchedule Five.LateMoment

variable {N t B j : ℕ}

/-- The binary length at the reset is known exactly. -/
theorem first_level (h : 523385440 ≤ clockLevel N t) :
    ∃ j, 0.2243 * lateLength j ≤ clockLevel N t ∧
      clockLevel N t ≤ 0.2517 * lateLength j := by
  have hinit : 0.2243 * (lateLength 0 : ℝ) ≤ clockLevel N t := by
    have he : lateLength 0 = 2333417028 := Entry.endpoint.1
    rw [he]
    exact le_trans (by norm_num) h
  refine clock_level_select (by norm_num) hinit (fun i => (late_bounds i).2.1) ?_
  intro i
  linarith only [(late_bounds i).2.2, Nat.cast_nonneg (α := ℝ) (lateLength i)]

/-- A common lower bound on N/t suffices for the first comparison. -/
theorem level_of_ratio (ht : 0 < t) (hN : 2 ^ (523385442 : ℕ) * t ≤ N) :
    523385440 ≤ clockLevel N t := by
  have ha : (2 : ℝ) ^ (523385442 : ℕ) * t ≤ N := by exact_mod_cast hN
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hb : (2 : ℝ) ^ (523385440 : ℕ) ≤ (N : ℝ) / (9/4) / t := by
    rw [le_div_iff₀ ht', le_div_iff₀ (by norm_num : (0:ℝ) < 9/4)]
    refine le_trans ?_ ha
    rw [show (523385442 : ℕ) = 523385440 + 2 by rfl, pow_add, mul_right_comm _ _ (9/4:ℝ)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by norm_num) (by positivity)) ht'.le
  have hr := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hb
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hr
  unfold clockLevel
  exact_mod_cast hr

theorem pairs (ht : 1 ≤ t) (hb : 0.14 ≤ massAt t 96)
    (ha : massAt t 95 ≤ 2 * massAt t 96)
    (hL : 0.2243 * (lateLength j : ℝ) ≤ clockLevel N t)
    (hU : clockLevel N t ≤ 0.2517 * lateLength j) :
    ∃ V : Finset (BWord × BWord), (1 / 5000 ≤ ∑ p ∈ V, (bwt p.1 : ℝ) * bwt p.2) ∧
      ∀ p ∈ V, LateVisit N t (lateLength j) p.1 p.2 := by
  obtain ⟨W, hsum, hw⟩ := valid_pairs t (retained j) fun u =>
    visits (lateLength j) (lateEll N t (lateLength j) (ones u))
  refine ⟨W, (selected_visits ht hb ha hL hU).trans_eq hsum.symm, ?_⟩
  intro p hp
  obtain ⟨hu, hv, hvalid⟩ := hw p hp
  obtain ⟨hu', hcounts⟩ := retained_mem.mp hu
  obtain ⟨hlen, _, hoff⟩ := LateSchedule.family_shape hu'
  obtain ⟨_, hhi, he, hlast⟩ := mem_visits.mp hv
  exact ⟨hlen, hcounts, hoff.trans (by norm_num), hvalid, hlast, hhi, he⟩

/-- Each word carries both a location certificate and its excess bound. -/
theorem words (ht : 1 ≤ t) (hb : 0.14 ≤ massAt t 96)
    (ha : massAt t 95 ≤ 2 * massAt t 96) (hN : 2 ^ (523385442 : ℕ) * t ≤ N) :
    ∃ (S : ℝ) (V : Finset BWord), (1 / 5000 ≤ ∑ v ∈ V, (bwt v : ℝ)) ∧
      ∀ v ∈ V, ClockWord N t v ∧ 0.21 * S + 1 ≤ Yv v ∧
        UniformRanges S ((ones v : ℝ) - v.length / 2) := by
  obtain ⟨j, hL, hU⟩ := first_level (level_of_ratio ht hN)
  obtain ⟨V, hm, hw⟩ := pairs ht hb ha hL hU
  have hS := length_min j
  have hS' : (2 : ℝ) ^ 28 ≤ lateLength j := le_trans (by norm_num) hS
  let full : BWord × BWord → BWord := fun p => p.1 ++ p.2
  have hinj : Set.InjOn full (V : Set (BWord × BWord)) := by
    intro p hp q hq he
    have hlen := (hw p hp).len.trans (hw q hq).len.symm
    obtain ⟨h1, h2⟩ := List.append_inj (show p.1 ++ p.2 = q.1 ++ q.2 from he) hlen
    exact Prod.ext h1 h2
  refine ⟨lateLength j, V.image full, ?_, ?_⟩
  · rw [sum_image hinj]
    simpa only [full, bwt_append, Rat.cast_mul] using hm
  intro w hmem
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hmem
  have h := hw p hp
  have htar := lateTarget_of_count hS hL hU h.counts.window
  have hc := (h.clockVisit htar).word hS'
  refine ⟨hc, (clock_level_margin hS' hL).trans hc.lo, ?_⟩
  have he : (ones (full p) : ℝ) - (full p).length / 2 =
      ((ones p.1 : ℝ) - lateLength j / 2) + ((ones p.2 : ℝ) - p.2.length / 2) := by
    simp only [full, List.length_append, h.len, ones_append, Nat.cast_add]
    ring
  rw [he]
  exact h.ranges htar

end CollatzLocal.Gate
end
