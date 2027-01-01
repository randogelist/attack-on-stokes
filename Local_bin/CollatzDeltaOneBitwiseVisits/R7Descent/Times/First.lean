-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Paths.Results
public import R7Descent.Density.Main

/-! The ordinary and odd clocks along the same first passage to 1. -/

@[expose] public section
namespace CollatzLocal.Pace
open Finset CollatzLocal.Descent CollatzLocal.Power CollatzLocal.Rival CollatzLocal.Slide

open CollatzPosDens.Level.FixedTime
variable {x t i : ℕ}

/-- The ordinary clock starts at x. The accelerated clock starts at its odd part. -/
def First (g : ℕ → ℕ) (x t : ℕ) : Prop := g^[t] x = 1 ∧ ∀ i < t, g^[i] x ≠ 1

theorem shifted {g : ℕ → ℕ} (h : First g x (t + 1)) : First g (g x) t := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [← Function.iterate_succ_apply]
    exact h.1
  rw [← Function.iterate_succ_apply]
  exact h.2 _ (by omega)

theorem prepend {g : ℕ → ℕ} (h : First g (g x) t) (hx : x ≠ 1) : First g x (t + 1) := by
  refine ⟨?_, ?_⟩
  · rw [Function.iterate_succ_apply]
    exact h.1
  rintro (_|i) hi
  · exact hx
  rw [Function.iterate_succ_apply]
  exact h.2 _ (by omega)

theorem clocks (hx : 0 < x) (h : First tmap x t) :
    First collatz x (clock x t) ∧ First collatzAccel (oddPart x) (oddCount x t) := by
  induction t generalizing x with
  | zero =>
    have h1 : x = 1 := h.1
    subst x
    simp [First, clock, oddCount, oddPart_of_odd (show Odd 1 by decide)]
  | succ t ih =>
    have hx' : x ≠ 1 := h.2 0 (by omega)
    have hp : 0 < tmap x := positive hx 1
    obtain ⟨ho, ha⟩ := ih hp (shifted h)
    have hc : oddCount x (t + 1) = x % 2 + oddCount (tmap x) t := by
      rw [Nat.add_comm t, joint]
      simp [oddCount, advance]
    rw [clock, hc]
    unfold clock at ho
    rcases Nat.mod_two_eq_zero_or_one x with ev | od
    · have he : collatz x = tmap x := by simp [collatz, tmap, ev]
      have hw : oddPart x = oddPart (tmap x) := by
        have e : x = 2 * tmap x := by rw [tmap, ite_eq_left ev]; omega
        exact (congrArg oddPart e).trans (oddPart_two_mul hp.ne')
      rw [ev, zero_add, hw, show t + 1 + oddCount (tmap x) t = t + oddCount (tmap x) t + 1 by omega]
      exact ⟨prepend (by rw [he]; exact ho) hx', ha⟩
    · have he : collatz x = 3 * x + 1 := by rw [collatz, ite_eq_right (by omega)]
      have hw : collatzAccel (oddPart x) = oddPart (tmap x) := by
        have e : 3 * x + 1 = 2 * tmap x := by rw [tmap, ite_eq_right (by omega)]; omega
        rw [oddPart_of_odd (Nat.odd_iff.mpr od), collatzAccel_eq_oddPart, e,
          oddPart_two_mul hp.ne']
      rw [od, Nat.add_comm 1, show t + 1 + (oddCount (tmap x) t + 1) =
        t + oddCount (tmap x) t + 1 + 1 by omega]
      refine ⟨prepend (prepend ?_ (by omega)) hx', prepend ?_ ?_⟩
      · rw [two_steps (by omega)]
        exact ho
      · rw [hw]
        exact ha
      · rwa [oddPart_of_odd (Nat.odd_iff.mpr od)]

theorem reaches {t x : ℕ} (h : collatz^[t] x = 1) : ∃ i, advance x i = 1 := by
  induction t using Nat.strong_induction_on generalizing x with
  | h t ih =>
    rcases t with _|t
    · exact ⟨0, h⟩
    rw [Function.iterate_succ_apply] at h
    suffices ∃ i, advance (tmap x) i = 1 by
      obtain ⟨i, hi⟩ := this
      exact ⟨i + 1, by unfold advance; rw [Function.iterate_succ_apply]; exact hi⟩
    by_cases he : x % 2 = 0
    · rw [show tmap x = collatz x by simp [tmap, collatz, he]]
      exact ih t (by omega) h
    cases t with
    | zero =>
      rw [Function.iterate_zero_apply, collatz, ite_eq_right he] at h
      omega
    | succ t =>
      rw [Function.iterate_succ_apply, two_steps he] at h
      exact ih t (by omega) h

theorem first_hit (h : Settles x) : ∃ t, First tmap x t := by
  obtain ⟨s, hs⟩ := h
  have he : ∃ i, tmap^[i] x = 1 := reaches hs
  exact ⟨Nat.find he, Nat.find_spec he, fun _ hi => Nat.find_min he hi⟩

end CollatzLocal.Pace
end
