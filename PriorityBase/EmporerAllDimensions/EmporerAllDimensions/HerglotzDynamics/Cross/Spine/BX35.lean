import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.NormNum

/-! BX35. Stabilized threshold columns for the logarithmic energy.
All definitions use a scalar energy indexed by integer cutoffs. The analytic
finite-limit and divergence assertions in (42) are explicit hypotheses
of the final specialization. -/

set_option autoImplicit false
noncomputable section

namespace EmporerAllDimensions.HerglotzDynamics.Cross

open Filter Topology
open scoped Classical

def logRatio (E : ℕ → ℝ) (X : ℕ) : ℝ := E X / Real.log (X : ℝ)

def tailBit (E : ℕ → ℝ) (h : ℕ) (q : ℚ) (N : ℕ) : Bool :=
  if ∃ X : ℕ, h ≤ X ∧ X ≤ N ∧ (q : ℝ) * Real.log (X : ℝ) < E X then true else false

def tailHit (E : ℕ → ℝ) (h : ℕ) (q : ℚ) : Bool :=
  if ∃ X : ℕ, h ≤ X ∧ (q : ℝ) * Real.log (X : ℝ) < E X then true else false

theorem tailBit_persistent (E : ℕ → ℝ) (h : ℕ) (q : ℚ) {N M : ℕ} (hn : N ≤ M)
    (ht : tailBit E h q N = true) : tailBit E h q M = true := by
  unfold tailBit at ht ⊢
  split at ht
  · rename_i hit
    obtain ⟨X, hx, hxN, he⟩ := hit
    apply if_pos
    exact ⟨X, hx, hxN.trans hn, he⟩
  · contradiction

theorem tailBit_stabilizes (E : ℕ → ℝ) (h : ℕ) (q : ℚ) :
    ∀ᶠ N in atTop, tailBit E h q N = tailHit E h q := by
  unfold tailHit
  by_cases hit : ∃ X : ℕ, h ≤ X ∧ (q : ℝ) * Real.log (X : ℝ) < E X
  · rw [if_pos hit]
    obtain ⟨X, hx, he⟩ := hit
    filter_upwards [eventually_ge_atTop X] with N hN
    unfold tailBit
    apply if_pos
    exact ⟨X, hx, hN, he⟩
  · rw [if_neg hit]
    apply Eventually.of_forall
    intro N
    unfold tailBit
    apply if_neg
    rintro ⟨X, hx, _, he⟩
    exact hit ⟨X, hx, he⟩

private theorem log_pos_of_two_le {X : ℕ} (h : 2 ≤ X) : 0 < Real.log (X : ℝ) := by
  have hx : 1 < X := h
  exact Real.log_pos (by exact_mod_cast hx)

theorem tailHit_false_iff (E : ℕ → ℝ) {h : ℕ} (hh : 2 ≤ h) (q : ℚ) :
    tailHit E h q = false ↔ ∀ X ≥ h, logRatio E X ≤ (q : ℝ) := by
  unfold tailHit logRatio
  constructor
  · intro hm X hx
    apply (div_le_iff₀ (log_pos_of_two_le (hh.trans hx))).mpr
    apply le_of_not_gt
    intro he
    have hex : ∃ Z : ℕ, h ≤ Z ∧ (q : ℝ) * Real.log (Z : ℝ) < E Z :=
      ⟨X, hx, he⟩
    rw [if_pos hex] at hm
    contradiction
  · intro hb
    apply if_neg
    rintro ⟨X, hx, he⟩
    exact (not_lt_of_ge ((div_le_iff₀ (log_pos_of_two_le (hh.trans hx))).mp (hb X hx))) he

/-- Some positive rational threshold is never exceeded on some integer tail. -/
def logBound (E : ℕ → ℝ) : Prop :=
  ∃ h : ℕ, 2 ≤ h ∧ ∃ q : ℚ, 0 < q ∧ tailHit E h q = false

/-- Strict upper cuts of the nonnegative extended value of (78). -/
def logCut (E : ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ h : ℕ, 2 ≤ h ∧ ∃ q : ℚ, 0 < q ∧ (q : ℝ) < a ∧ tailHit E h q = false

private theorem tailHit_eventual (E : ℕ → ℝ) (q : ℚ)
    (he : ∀ᶠ n in atTop, logRatio E n ≤ (q : ℝ)) :
    ∃ h : ℕ, 2 ≤ h ∧ tailHit E h q = false := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  refine ⟨max 2 N, le_max_left _ _, (tailHit_false_iff E (le_max_left 2 N) q).2 ?_⟩
  exact fun X hx => hN X ((le_max_right _ _).trans hx)

theorem logBound_iff_bounded (E : ℕ → ℝ) :
    logBound E ↔ IsBoundedUnder (· ≤ ·) atTop (logRatio E) := by
  constructor
  · rintro ⟨h, hh, q, _, hq⟩
    have hp : ∀ᶠ X in atTop, logRatio E X ≤ (q : ℝ) :=
      eventually_atTop.2 ⟨h, (tailHit_false_iff E hh q).1 hq⟩
    exact isBoundedUnder_of_eventually_le hp
  · intro hb
    obtain ⟨c, hc⟩ := hb.eventually_le
    obtain ⟨q, hq⟩ := exists_rat_gt (max 0 c)
    have hpos : (0 : ℝ) < q := (le_max_left _ _).trans_lt hq
    have hle : c ≤ (q : ℝ) := (le_max_right _ _).trans hq.le
    obtain ⟨h, hh, ht⟩ := tailHit_eventual E q (hc.mono fun _ hi => hi.trans hle)
    exact ⟨h, hh, q, Rat.cast_pos.mp hpos, ht⟩

theorem logCut_implies_bound {E : ℕ → ℝ} {a : ℝ} (hc : logCut E a) : logBound E := by
  obtain ⟨h, hh, q, hq, _, ht⟩ := hc
  exact ⟨h, hh, q, hq, ht⟩

/-- In the bounded case the rational tail bits recover every strict upper cut
of the real limsup. In the unbounded case all cuts are false by the previous lemma. -/
theorem logCut_iff_limsup_lt (E : ℕ → ℝ) (hn : ∀ X ≥ 2, 0 ≤ E X) (hb : logBound E)
    (a : ℝ) : logCut E a ↔ limsup (logRatio E) atTop < a := by
  have hu := (logBound_iff_bounded E).1 hb
  have hlo : ∀ᶠ X in atTop, 0 ≤ logRatio E X := by
    filter_upwards [eventually_ge_atTop 2] with X hx
    exact div_nonneg (hn X hx) (log_pos_of_two_le hx).le
  constructor
  · rintro ⟨h, hh, q, _, hqa, ht⟩
    have hle : ∀ᶠ X in atTop, logRatio E X ≤ (q : ℝ) :=
      eventually_atTop.2 ⟨h, (tailHit_false_iff E hh q).1 ht⟩
    exact (limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop hlo) hle).trans_lt hqa
  · intro ha
    have hpos : 0 ≤ limsup (logRatio E) atTop :=
      le_limsup_of_frequently_le hlo.frequently hu
    obtain ⟨q, hq, hqa⟩ := exists_rat_btwn ha
    have hle := eventually_lt_of_limsup_lt hq hu
    obtain ⟨h, hh, ht⟩ := tailHit_eventual E q (hle.mono fun _ hi => hi.le)
    exact ⟨h, hh, q, Rat.cast_pos.mp (hpos.trans_lt hq), hqa, ht⟩

theorem logCut_of_limit (E : ℕ → ℝ) (hn : ∀ X ≥ 2, 0 ≤ E X) {s : ℝ}
    (hs : Tendsto (logRatio E) atTop (𝓝 s)) (a : ℝ) :
    logCut E a ↔ s < a := by
  have hb := (logBound_iff_bounded E).2 hs.isBoundedUnder_le
  rw [logCut_iff_limsup_lt E hn hb, hs.limsup_eq]

/-- G is the line assertion, D simplicity, R the reciprocal derivative bound.
Both parts of the analytic dichotomy are supplied by the caller. -/
theorem logBound_iff_of_dichotomy (E : ℕ → ℝ) (G D R : Prop) (s : ℝ)
    (hfinite : G ∧ D ∧ R → Tendsto (logRatio E) atTop (𝓝 s))
    (hdiv : ¬ (G ∧ D ∧ R) → Tendsto (logRatio E) atTop atTop) :
    logBound E ↔ G ∧ D ∧ R := by
  rw [logBound_iff_bounded]
  constructor
  · intro hb
    by_contra hn
    exact not_isBoundedUnder_of_tendsto_atTop (hdiv hn) hb
  · intro h
    exact (hfinite h).isBoundedUnder_le

end EmporerAllDimensions.HerglotzDynamics.Cross

end
