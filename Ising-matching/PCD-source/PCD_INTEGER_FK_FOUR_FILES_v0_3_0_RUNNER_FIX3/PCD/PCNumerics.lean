import PCD.PCTheo
import PCD.Q3Aggregate

/-!
# 3. Numerical specifications: exact FK path and distinct fast predictor

(A) pc_estimate uses radius = resolution = n+2 and exact rational bisection
of the finite FK polynomial. This specifies the estimator; large-box graph
polynomials have NOT been evaluated in this release. Computing them by a
naive configuration sum is exponentially expensive.

(B) fastPrediction is the recovered calibrated rational-susceptibility branch
for q=1,2 and the original square-loop formula for q=3. It has NO R,m parameters
and is NOT used by PCIdentification. Its q=1 anchor is a numerical input.
The q=1,2 display table below is reference data, not a theorem of accuracy.
The q=3 formula-rounding proofs are imported unchanged from the older source.
-/

namespace PCD.IntegerFK
noncomputable section

/-- Exact bisection. Equality leaves the exact root as the upper endpoint. -/
def bisect (f : ℚ → ℚ) : ℕ → ℚ × ℚ
  | 0 => (0, 1)
  | k + 1 =>
      let b := bisect f k
      let mid := (b.1 + b.2) / 2
      if f mid < 0 then (mid, b.2) else (b.1, mid)

/-- R and m are both n+2; k is the number of rational bisection steps. -/
def pc_bracket (d q n k : ℕ) : ℚ × ℚ :=
  bisect (fun p : ℚ =>
    (rootPoly d q (radius n) (resolution n)).eval₂ (Int.castRingHom ℚ) p) k

/-- Midpoint estimator of a FINITE root, not a finite-size bound on pc_inf. -/
def pc_estimate (d q n k : ℕ) : ℚ :=
  let b := pc_bracket d q n k
  (b.1 + b.2) / 2

/-- Exact width of the rational bisection interval; no physical assumptions. -/
theorem bisect_width (f : ℚ → ℚ) (k : ℕ) :
    (bisect f k).2 - (bisect f k).1 = (1 : ℚ) / 2 ^ k := by
  induction k with
  | zero => norm_num [bisect]
  | succ k ih =>
      simp only [bisect]
      split_ifs <;> simp only [Prod.fst, Prod.snd]
      all_goals
        rw [pow_succ]
        have h2 : (2 : ℚ) ^ k ≠ 0 := by positivity
        field_simp at ih ⊢
        nlinarith

/-- Explicit schedule, kept separately from formula evaluation settings. -/
theorem numerical_schedule (n : ℕ) : radius n = n + 2 ∧ resolution n = n + 2 :=
  ⟨rfl, rfl⟩

/-- Arithmetic enclosure width only: validity for the root needs root-sign facts. -/
theorem pc_bracket_width (d q n k : ℕ) :
    (pc_bracket d q n k).2 - (pc_bracket d q n k).1 = (1 : ℚ) / 2 ^ k :=
  bisect_width _ k

end
end PCD.IntegerFK

namespace PCD.CrossBranch
noncomputable section

/-- Intended fast-predictor grid, not an extrapolation in q. -/
def Grid (d q : ℕ) : Prop := 3 ≤ d ∧ d ≤ 11 ∧ 1 ≤ q ∧ q ≤ 3

def sigma (d : ℕ) : ℝ := 2 * (d : ℝ) - 1
def x (d : ℕ) : ℝ := 1 / sigma d

/-- Calibration input in the recovered branch: 0.24881182. -/
def calibrationAnchor : ℚ := 24881182 / 100000000

def kappaA : ℝ := 671162525
def kappaB : ℝ := 78816735448
def kappaC : ℝ := 1133715312500

/-- Positive root of A k^2 + B k - C = 0; approximately 12.95502015555. -/
def kappa : ℝ :=
  (Real.sqrt (kappaB ^ 2 + 4 * kappaA * kappaC) - kappaB) / (2 * kappaA)

def a2 (q : ℕ) : ℝ := (8 - 3 * (q : ℝ)) / 2
def a3 (q : ℕ) : ℝ := 3 * a2 q
def a4 (q : ℕ) : ℝ := 3 * (68 - 31 * (q : ℝ) + (q : ℝ) ^ 2) / 2
def a5 (q : ℕ) : ℝ := (8664 - 3798 * (q : ℝ) - 11 * (q : ℝ) ^ 2) / 12
def a6 (q : ℕ) : ℝ :=
  (78768 - 36714 * (q : ℝ) + 405 * (q : ℝ) ^ 2 - 50 * (q : ℝ) ^ 3) / 12

def lambda (q : ℕ) : ℝ := kappa * (q : ℝ)

def F (d q : ℕ) : ℝ :=
  a2 q * x d ^ 3 + a3 q * x d ^ 4 + a4 q * x d ^ 5 +
    (a5 q + lambda q * a2 q ^ 2) * x d ^ 6 +
    (a6 q + 2 * lambda q * a2 q * a3 q) * x d ^ 7

def tau (d q : ℕ) : ℝ := x d + F d q / (1 + lambda q * F d q)

def rationalPrediction (d q : ℕ) : ℝ :=
  (q : ℝ) * tau d q / (1 + ((q : ℝ) - 1) * tau d q)

/-- Explicit integer branch selection; unsupported q gives 0, not extrapolation. -/
def fastPrediction (d q : ℕ) : ℝ :=
  if q = 1 ∨ q = 2 then rationalPrediction d q
  else if q = 3 then PCD.pSquare d else 0

theorem fast_q1 (d : ℕ) : fastPrediction d 1 = rationalPrediction d 1 := by
  simp [fastPrediction]

theorem fast_q2 (d : ℕ) : fastPrediction d 2 = rationalPrediction d 2 := by
  simp [fastPrediction]

theorem fast_q3 (d : ℕ) : fastPrediction d 3 = PCD.pSquare d := by
  simp [fastPrediction]

/-- Integer selector: 0 at q=1,2 and 1 at q=3. No real-q claim is made. -/
def q3Selector (q : ℕ) : ℝ := ((q : ℝ) - 1) * ((q : ℝ) - 2) / 2

/-- A single expression for the supported integer q=1,2,3 prediction. -/
def uniformPrediction (d q : ℕ) : ℝ :=
  (1 - q3Selector q) * rationalPrediction d q + q3Selector q * PCD.pSquare d

theorem uniformPrediction_eq_fast {d q : ℕ} (hq : q = 1 ∨ q = 2 ∨ q = 3) :
    uniformPrediction d q = fastPrediction d q := by
  rcases hq with rfl | rfl | rfl <;>
    norm_num [uniformPrediction, q3Selector, fastPrediction]

/-- Stored rounded reference values; q=1,2 entries are not Lean certificates. -/
def displayNumerator (d q : ℕ) : ℕ :=
  match d, q with
  | 3, 1 => 24881182 | 3, 2 => 35795423 | 3, 3 => 42473310
  | 4, 1 => 16046545 | 4, 2 => 25886897 | 4, 3 => 32233576
  | 5, 1 => 11777361 | 5, 2 => 20370887 | 5, 3 => 26065061
  | 6, 1 => 9400461  | 6, 2 => 16853859 | 6, 3 => 21906526
  | 7, 1 => 7860433  | 7, 2 => 14393358 | 7, 3 => 18902489
  | 8, 1 => 6768321  | 8, 2 => 12567704 | 8, 3 => 16627150
  | 9, 1 => 5948650  | 9, 2 => 11156529 | 9, 3 => 14842644
  | 10, 1 => 5308873 | 10, 2 => 10031980 | 10, 3 => 13405008
  | 11, 1 => 4794800 | 11, 2 => 9114293 | 11, 3 => 12221782
  | _, _ => 0

def displayValue (d q : ℕ) : ℚ := (displayNumerator d q : ℚ) / 100000000

/-- Inherited q=3 eight-decimal evaluation theorem, not physical accuracy. -/
theorem fast_q3_all_round_to_8 :
    PCD.roundsTo8Real (fastPrediction 3 3) 42473310 ∧
    PCD.roundsTo8Real (fastPrediction 4 3) 32233576 ∧
    PCD.roundsTo8Real (fastPrediction 5 3) 26065061 ∧
    PCD.roundsTo8Real (fastPrediction 6 3) 21906526 ∧
    PCD.roundsTo8Real (fastPrediction 7 3) 18902489 ∧
    PCD.roundsTo8Real (fastPrediction 8 3) 16627150 ∧
    PCD.roundsTo8Real (fastPrediction 9 3) 14842644 ∧
    PCD.roundsTo8Real (fastPrediction 10 3) 13405008 ∧
    PCD.roundsTo8Real (fastPrediction 11 3) 12221782 := by
  simpa only [fast_q3] using PCD.Q3_SQUARELOOP_8DIGIT_CERTIFIED

end
end PCD.CrossBranch
