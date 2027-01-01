-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Times.Deadline

/-! The limiting proportion that reaches 1 under both time limits.
A first-hit assertion always uses the ordinary clock from x and the
accelerated clock from the odd part of x. -/

@[expose] public section
namespace CollatzLocal
open Finset Filter Topology Power Pace Descent CollatzPosDens.Level.FixedTime

open Classical in
private theorem raw {a b p : ℝ} {u r : ℕ}
    (h : Tendsto (proportion (fun i => Deadline a b (u * i + r))) atTop (𝓝 p)) :
    Tendsto (fun N : ℕ => ((#{i ∈ range N |
      ReachWithin collatz 1 (u * i + r) ⌊a * Real.log (u * i + r : ℕ)⌋₊ ∧
      ReachWithin collatzAccel 1 (oddPart (u * i + r)) ⌊b * Real.log (u * i + r : ℕ)⌋₊}) : ℝ) / N)
        atTop (𝓝 p) := by
  refine h.congr' (Eventually.of_forall fun N => ?_)
  unfold proportion
  congr 3
  exact filter_congr (fun _ _ => Iff.rfl)

open Classical in
/-- Counting on a fixed arithmetic progression gives the same answer for any
two deadlines above the transition as for unrestricted convergence. Below
either transition the answer is zero. -/
theorem deadline_transition :
    ∃ p : ℝ, ∀ u r : ℕ, r < u →
      Tendsto (fun N : ℕ => ((#{i ∈ range N | ∃ t : ℕ, collatz^[t] (u * i + r) = 1}) : ℝ) / N)
        atTop (𝓝 p) ∧
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        let F := fun N : ℕ => ((#{i ∈ range N |
          ReachWithin collatz 1 (u * i + r) ⌊a * Real.log (u * i + r : ℕ)⌋₊ ∧
          ReachWithin collatzAccel 1 (oddPart (u * i + r))
           ⌊b * Real.log (u * i + r : ℕ)⌋₊}) : ℝ) / N
        (3 < Real.log (4 / 3) * a ∧ 1 < Real.log (4 / 3) * b → Tendsto F atTop (𝓝 p)) ∧
        (Real.log (4 / 3) * a < 3 ∨ Real.log (4 / 3) * b < 1 → Tendsto F atTop (𝓝 0)) := by
  obtain ⟨p, ht⟩ := stable_density stable_settles
  refine ⟨p, fun u r hr => ⟨lanes stable_settles ht u r hr, ?_⟩⟩
  intro a b ha hb
  dsimp only
  constructor
  · rintro ⟨h1, h2⟩
    exact raw (Pace.above (a := a) (b := b) hr ht (by unfold speed; linarith only [h1])
      (by unfold speed; linarith only [h2]))
  · intro h
    refine raw (Pace.below hr ha hb ?_)
    unfold speed
    rcases h with h|h
    · exact .inl (by linarith)
    · exact .inr (by linarith)

open Classical in
/-- At the challenge deadlines the loss has natural density zero. -/
theorem time_limits_free :
    ∃ p : ℝ, ∀ u r : ℕ, r < u →
      Tendsto (fun N : ℕ => ((#{i ∈ range N | ∃ t : ℕ, collatz^[t] (u * i + r) = 1}) : ℝ) / N)
        atTop (𝓝 p) ∧
      Tendsto (fun N : ℕ => ((#{i ∈ range N |
        ReachWithin collatz 1 (u * i + r) ⌊10.42818 * Real.log (u * i + r : ℕ)⌋₊ ∧
        ReachWithin collatzAccel 1 (oddPart (u * i + r))
           ⌊3.47606 * Real.log (u * i + r : ℕ)⌋₊}) : ℝ) / N)
          atTop (𝓝 p) := by
  obtain ⟨p, ht⟩ := stable_density stable_settles
  refine ⟨p, fun u r hr => ⟨lanes stable_settles ht u r hr, ?_⟩⟩
  exact raw (Pace.above (a := 10.42818) (b := 3.47606) hr ht (by linarith only [speed_bounds.1])
    (by linarith only [speed_bounds.1]))

open Classical in
/-- Both first clocks concentrate on the settling population. -/
theorem paired_first_times (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun N : ℕ => ((#{x ∈ range N |
      1 < x ∧ ((∃ t : ℕ, collatz^[t] x = 1) → ∃ t q : ℕ,
        (collatz^[t] x = 1 ∧ ∀ i < t, collatz^[i] x ≠ 1) ∧
        (collatzAccel^[q] (oddPart x) = 1 ∧ ∀ i < q, collatzAccel^[i] (oddPart x) ≠ 1) ∧
        |Real.log (4 / 3) / 3 * t - Real.log x| ≤ ε * Real.log x ∧
        |3 * (Real.log (4 / 3) / 3) * q - Real.log x| ≤ ε * Real.log x)}) : ℝ) / N)
          atTop (𝓝 1) := by
  refine (Pace.regular he).congr' (Eventually.of_forall fun N => ?_)
  unfold proportion
  congr 3
  exact filter_congr (fun _ _ => Iff.rfl)

end CollatzLocal
end
