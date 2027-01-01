-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Times.Transfer

/-! The two time limits have a common transition, measured from the input on both clocks. -/

@[expose] public section
namespace CollatzLocal.Pace
open Finset CollatzLocal.Descent CollatzLocal.Power CollatzLocal.Rival CollatzLocal.Slide

open Filter Topology CollatzPosDens.Level.FixedTime

variable {a b p ε : ℝ} {u r x : ℕ}

def Deadline (a b : ℝ) (x : ℕ) : Prop :=
  ReachWithin collatz 1 x ⌊a * Real.log x⌋₊ ∧
  ReachWithin collatzAccel 1 (oddPart x) ⌊b * Real.log x⌋₊

theorem Deadline.settles (h : Deadline a b x) : Settles x := by
  obtain ⟨t, _, ht⟩ := h.1
  exact ⟨t, ht⟩

theorem fits (ha : 1 + ε ≤ speed * a) (hb : 1 + ε ≤ 3 * speed * b)
    (h : Regular ε x) (hs : Settles x) : Deadline a b x := by
  obtain ⟨t, q, ht, hq, h1, h2⟩ := h.2 hs
  have hl := Real.log_natCast_nonneg x
  have hv : 0 < speed := by linarith only [speed_bounds.1]
  refine ⟨⟨t, Nat.le_floor ?_, ht.1⟩, q, Nat.le_floor ?_, hq.1⟩
  · apply le_of_mul_le_mul_left _ hv
    linarith only [(abs_le.mp h1).2, mul_le_mul_of_nonneg_right ha hl]
  · apply le_of_mul_le_mul_left _ (show 0 < 3 * speed by positivity)
    linarith only [(abs_le.mp h2).2, mul_le_mul_of_nonneg_right hb hl]

theorem misses (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hgap : speed * a < 1 - ε ∨ 3 * speed * b < 1 - ε)
    (h : Regular ε x) : ¬Deadline a b x := by
  intro hd
  obtain ⟨t, q, ht, hq, h1, h2⟩ := h.2 hd.settles
  obtain ⟨⟨s, hs, hs'⟩, r, hr, hr'⟩ := hd
  have hl : 0 < Real.log x := Real.log_pos (by exact_mod_cast h.1)
  have hv : 0 < speed := by linarith only [speed_bounds.1]
  rcases hgap with g|g
  · have ht' : t ≤ s := le_of_not_gt fun hl => ht.2 _ hl hs'
    have he := (Nat.cast_le.mpr (ht'.trans hs)).trans (Nat.floor_le (mul_nonneg ha hl.le))
    linarith only [mul_le_mul_of_nonneg_left he hv.le, mul_lt_mul_of_pos_right g hl,
      (abs_le.mp h1).1]
  · have hq' : q ≤ r := le_of_not_gt fun hl => hq.2 _ hl hr'
    have he := (Nat.cast_le.mpr (hq'.trans hr)).trans (Nat.floor_le (mul_nonneg hb hl.le))
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 3 * speed by positivity),
      mul_lt_mul_of_pos_right g hl, (abs_le.mp h2).1]

theorem above (hr : r < u) (ht : Tendsto (average Settles) atTop (𝓝 p))
    (ha : 1 < speed * a) (hb : 1 < 3 * speed * b) :
    Tendsto (proportion (fun i => Deadline a b (u * i + r))) atTop (𝓝 p) := by
  let η := min (speed * a - 1) (3 * speed * b - 1)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have ha' : 1 + η ≤ speed * a := by linarith only [show η ≤ speed * a - 1 from min_le_left _ _]
  have hb' : 1 + η ≤ 3 * speed * b := by
    linarith only [show η ≤ 3 * speed * b - 1 from min_le_right _ _]
  refine transfer (F := Settles) hr (regular hη) (lanes stable_settles ht u r hr) ?_
  exact fun _ h => ⟨fits ha' hb' h, Deadline.settles⟩

theorem below (hr : r < u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hgap : speed * a < 1 ∨ 3 * speed * b < 1) :
    Tendsto (proportion (fun i => Deadline a b (u * i + r))) atTop (𝓝 0) := by
  obtain ⟨ε, he, hd⟩ : ∃ ε : ℝ, 0 < ε ∧ (speed * a < 1 - ε ∨ 3 * speed * b < 1 - ε) := by
    rcases hgap with h|h
    · exact ⟨(1 - speed * a) / 2, by linarith, .inl (by linarith)⟩
    · exact ⟨(1 - 3 * speed * b) / 2, by linarith, .inr (by linarith)⟩
  refine transfer (F := fun _ => False) hr (regular he) ?_
    (fun _ h => ⟨False.elim, fun d => misses ha hb hd h d⟩)
  refine (tendsto_const_nhds (x := (0 : ℝ))).congr' (Eventually.of_forall fun n => ?_)
  simp [proportion]

end CollatzLocal.Pace
end
