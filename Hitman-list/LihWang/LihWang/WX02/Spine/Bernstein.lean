import LihWang.Unconditional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The scalar reduction of §42.1. The five coefficient signs must be
supplied by the finite or moment certificates of §§42.2–42.3.
-/

noncomputable section

namespace LihWang.WX02

/-- Evaluate a quartic in the Bernstein basis. Only indices 0 to 4 are used. -/
def bernstein4 (c : ℝ → ℝ) (u : ℝ) : ℝ :=
  c 0 * (1 - u)^4 + 4 * c 1 * u * (1 - u)^3 +
    6 * c 2 * u^2 * (1 - u)^2 + 4 * c 3 * u^3 * (1 - u) + c 4 * u^4

theorem bernstein4_nonneg {c : ℝ → ℝ} {u : ℝ}
    (h0 : 0 ≤ c 0) (h1 : 0 ≤ c 1) (h2 : 0 ≤ c 2)
    (h3 : 0 ≤ c 3) (h4 : 0 ≤ c 4) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    0 ≤ bernstein4 c u := by
  have hrem : 0 ≤ 1 - u := sub_nonneg.mpr hu'
  unfold bernstein4
  positivity

/-- Falling-factorial formula for 384 times the Bernstein coefficients
of a quartic after substituting `u = 2t`. -/
def scaledQuartic (a b c d e z : ℝ) : ℝ :=
  384 * a + 48 * z * b + 8 * z * (z - 1) * c +
    2 * z * (z - 1) * (z - 2) * d + z * (z - 1) * (z - 2) * (z - 3) * e

set_option maxHeartbeats 600000 in
theorem scaledQuartic_eval (a b c d e t : ℝ) :
    bernstein4 (scaledQuartic a b c d e) (2 * t) =
      384 * (a + b * t + c * t^2 + d * t^3 + e * t^4) := by
  unfold bernstein4 scaledQuartic
  ring

/-- Chord gap for a polynomial of degree at most six. The constant
and linear terms cancel identically. -/
def sixChordGap (g : ℕ → ℝ) (t : ℝ) : ℝ :=
  t * (g 2 + g 3 + g 4 + g 5 + g 6) -
    (g 2 * t^2 + g 3 * t^3 + g 4 * t^4 + g 5 * t^5 + g 6 * t^6)

/-- The function whose values at 0,1,2,3,4 are exactly H_z in (A42-2). -/
def sixBernstein (g : ℕ → ℝ) : ℝ → ℝ :=
  scaledQuartic (20000 * (g 2 + g 3 + g 4 + g 5 + g 6) - g 2)
    (20000 * (g 3 + g 4 + g 5 + g 6)) (20000 * (g 4 + g 5 + g 6))
    (20000 * (g 5 + g 6)) (20000 * g 6)

/-- Division-free identity, valid also at the endpoints. -/
theorem sixBernstein_identity (g : ℕ → ℝ) (t : ℝ) :
    t * (1 - t) * bernstein4 (sixBernstein g) (2 * t) =
      384 * (20000 * sixChordGap g t - g 2 * t * (1 - t)) := by
  unfold sixBernstein
  rw [scaledQuartic_eval]
  unfold sixChordGap
  ring

/-- The first comparison of (A42-1) follows from the five signs of (A42-2). -/
theorem sixChord_of_signs {g : ℕ → ℝ} {t : ℝ}
    (h0 : 0 ≤ sixBernstein g 0) (h1 : 0 ≤ sixBernstein g 1)
    (h2 : 0 ≤ sixBernstein g 2) (h3 : 0 ≤ sixBernstein g 3)
    (h4 : 0 ≤ sixBernstein g 4) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    g 2 * t * (1 - t) / 20000 ≤ sixChordGap g t := by
  have hu : 0 ≤ 2 * t := by linarith only [ht]
  have hu' : 2 * t ≤ 1 := by linarith only [ht']
  have hrem : 0 ≤ 1 - t := by linarith only [ht']
  have h := mul_nonneg (mul_nonneg ht hrem)
    (bernstein4_nonneg h0 h1 h2 h3 h4 hu hu')
  rw [sixBernstein_identity] at h
  linarith only [h]

/-- (A42-1) for a normalized polynomial, given the six-term expansion,
the second-coefficient bound and the five certificate signs. -/
theorem sixChord_normalized {P : ℝ → ℝ} {g : ℕ → ℝ} {V t : ℝ}
    (hexp : ∀ s : ℝ, P s = 1 + g 1 * s + g 2 * s^2 + g 3 * s^3 +
      g 4 * s^4 + g 5 * s^5 + g 6 * s^6)
    (hg : V / 2 ≤ g 2)
    (h0 : 0 ≤ sixBernstein g 0) (h1 : 0 ≤ sixBernstein g 1)
    (h2 : 0 ≤ sixBernstein g 2) (h3 : 0 ≤ sixBernstein g 3)
    (h4 : 0 ≤ sixBernstein g 4) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    V * t * (1 - t) / 40000 ≤ 1 - t + t * P 1 - P t := by
  have hrem : 0 ≤ 1 - t := by linarith only [ht']
  calc
    _ = (V / 2) * t * (1 - t) / 20000 := by ring
    _ ≤ g 2 * t * (1 - t) / 20000 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg ht) hrem)
        (by positivity)
    _ ≤ sixChordGap g t := sixChord_of_signs h0 h1 h2 h3 h4 ht ht'
    _ = _ := by
      rw [hexp 1, hexp t]
      unfold sixChordGap
      ring

end LihWang.WX02
