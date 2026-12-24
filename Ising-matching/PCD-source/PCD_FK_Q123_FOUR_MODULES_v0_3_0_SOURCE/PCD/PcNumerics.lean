import PCD.PcTheo
import PCD.Q3Defs

/-!
# 3. Numerical and analytical predictions, integer q = 1,2,3; d = 3..11

There are TWO different kinds of estimates in this file.
(A) Exact FK finite-volume diagonal: R=1,m=2; R=2,m=3; etc.
    At R=1 the wired FK model simplifies to a closed-form root.
    Higher R polynomial roots are specified but NOT evaluated here.
(B) Cross-branch GP / square-loop predictions independent of finite R,m.
    The q=1 branch uses an explicit external d=3 calibration target.
    The q=2 branch is rational GP-4; q=3 is the retained square-loop formula.

Import PCD.Q3Aggregate separately for pre-existing q=3 eight-digit proofs.
The cross-branch q=1/2/3 values are NOT certified physical thresholds.
-/

namespace PCD.FK

noncomputable section

/-- Explicit selected finite-volume (R,m) pair. -/
def selectedRM (R : ℕ) : ℕ × ℕ := (R, mOfRadius R)

example : selectedRM 1 = (1, 2) := rfl
example : selectedRM 2 = (2, 3) := rfl
example : selectedRM 4 = (4, 5) := rfl
example : selectedRM 8 = (8, 9) := rfl

/-- At R=1, only the origin is an unwired interior vertex. After wiring the
boundary, its 2d incident edges become parallel bonds. Up to a common factor:
Z_1 = q + [(1+v)^(2d)-1], C_1 = (1+v)^(2d)-1. -/
def radiusOneConnected (d : ℕ) (v : ℝ) : ℝ :=
  (1 + v) ^ (2 * d) - 1

def radiusOnePartition (d q : ℕ) (v : ℝ) : ℝ :=
  (q : ℝ) + radiusOneConnected d v

/-- Exact R=1,m=2 root equation is (1+v)^(2d)=1+q. -/
theorem radius_one_root_equiv (d q : ℕ) (v : ℝ) :
    (2 * radiusOneConnected d v = radiusOnePartition d q v) ↔
      (1 + v) ^ (2 * d) = 1 + (q : ℝ) := by
  dsimp [radiusOneConnected, radiusOnePartition]
  constructor <;> intro h <;> linarith

/-- Exact R=1,m=2 wired FK probability, not an extrapolation. -/
def radiusOneEstimate (d q : ℕ) : ℝ :=
  1 - ((1 + (q : ℝ)) ^ (-(1 : ℝ) / (2 * (d : ℝ))))

/-- Sigma=2d-1. -/
def sigma (d : ℕ) : ℝ := 2 * (d : ℝ) - 1

/-- d=3 q=1 cross-branch calibration: an explicitly chosen reference value.
This is NOT an independently predicted 3D threshold. -/
def pStarQ1 : ℝ := 2488113570536495 / 10000000000000000

/-- High-order q=1 (20th-root) continuation polynomial H(sigma). -/
def H (s : ℝ) : ℝ :=
  1 + 50 / s ^ 2 + 150 / s ^ 3 +
  4655 / (2 * s ^ 4) + 45650 / (3 * s ^ 5) +
  459995 / (3 * s ^ 6) + 2726235 / (2 * s ^ 7) +
  649160335 / (48 * s ^ 8)

/-- Calibration coefficient uniquely forced by p_q1(3)=pStarQ1. -/
def lambdaQ1 : ℝ := (5 * pStarQ1) ^ 20 - H 5

/-- q=1 FAST S12^2 continuation (calibrated at d=3). -/
def pQ1 (d : ℕ) : ℝ :=
  (H (sigma d) + lambdaQ1 * (5 / sigma d) ^ 9) ^ ((1 : ℝ) / 20) /
    sigma d

/-- q=2 rational GP-4 prediction, no d-wise literature fitting. -/
def pQ2 (d : ℕ) : ℝ :=
  let s := sigma d
  2 * (s ^ 4 + s ^ 2 + 3 * s + 15) /
    (s ^ 5 + s ^ 4 + s ^ 2 + 3 * s + 15)

/-- q=3 analytic square-loop formula retained verbatim from the Lean
certificates (PCD.pSquare). -/
def pQ3 (d : ℕ) : ℝ := PCD.pSquare d

/-- Cross-branch alternative (Oct 10): calibrated rational-continuation
model shared by q=1 and q=2. kappa was fixed using a q=1, d=3 target,
so it is a calibration input. -/
def kappaCont : ℝ :=
  129550201555496356148776506726 / 10000000000000000000000000000

def a2 (q : ℕ) : ℝ := (8 - 3 * (q : ℝ)) / 2
def a3 (q : ℕ) : ℝ := 3 * a2 q
def a4 (q : ℕ) : ℝ :=
  3 * (68 - 31 * (q : ℝ) + (q : ℝ) ^ 2) / 2
def a5 (q : ℕ) : ℝ :=
  (8664 - 3798 * (q : ℝ) - 11 * (q : ℝ) ^ 2) / 12
def a6 (q : ℕ) : ℝ :=
  (78768 - 36714 * (q : ℝ) + 405 * (q : ℝ) ^ 2 -
    50 * (q : ℝ) ^ 3) / 12

def contF (d q : ℕ) : ℝ :=
  let x : ℝ := 1 / sigma d
  let l : ℝ := kappaCont * (q : ℝ)
  a2 q * x ^ 3 + a3 q * x ^ 4 + a4 q * x ^ 5 +
    (a5 q + l * (a2 q) ^ 2) * x ^ 6 +
    (a6 q + 2 * l * a2 q * a3 q) * x ^ 7

def contTau (d q : ℕ) : ℝ :=
  let l : ℝ := kappaCont * (q : ℝ)
  1 / sigma d + contF d q / (1 + l * contF d q)

/-- Alternative rational unified q=1,2 continuation (not a physical theorem). -/
def pContinuous (d q : ℕ) : ℝ :=
  ((q : ℝ) * contTau d q) /
    (1 + ((q : ℝ) - 1) * contTau d q)

/-- October 10 alternative combined prescription: continuation for q=1,2,
square-loop for q=3. -/
def pCrossContinuous (d q : ℕ) : ℝ :=
  if q = 1 then pContinuous d q
  else if q = 2 then pContinuous d q
  else if q = 3 then pQ3 d
  else 0

/-- Piecewise single prescription for the q=1,2,3 integer grid. -/
def pCross (d q : ℕ) : ℝ :=
  if q = 1 then pQ1 d
  else if q = 2 then pQ2 d
  else if q = 3 then pQ3 d
  else 0

@[simp] theorem pCross_q1 (d : ℕ) : pCross d 1 = pQ1 d := by
  simp [pCross]
@[simp] theorem pCross_q2 (d : ℕ) : pCross d 2 = pQ2 d := by
  simp [pCross]
@[simp] theorem pCross_q3 (d : ℕ) : pCross d 3 = pQ3 d := by
  simp [pCross]

/-- Lagrange selectors for q=1,2,3. -/
def ell1 (q : ℕ) : ℝ := ((q : ℝ) - 2) * ((q : ℝ) - 3) / 2
def ell2 (q : ℕ) : ℝ := ((q : ℝ) - 1) * (3 - (q : ℝ))
def ell3 (q : ℕ) : ℝ := ((q : ℝ) - 1) * ((q : ℝ) - 2) / 2

/-- A uniform (non-piecewise) odds interpolation; valid at q=1,2,3 when
all branch probabilities lie strictly between zero and one. -/
def oddsOf (p : ℝ) : ℝ := p / (1 - p)

def uniformOdds (d q : ℕ) : ℝ :=
  oddsOf (pQ1 d) ^ (ell1 q) *
  oddsOf (pQ2 d) ^ (ell2 q) *
  oddsOf (pQ3 d) ^ (ell3 q)

def uniformPrediction (d q : ℕ) : ℝ :=
  uniformOdds d q / (1 + uniformOdds d q)

/-- The q=2 prediction is exactly rational; this is an explicit finite check
of one claimed 8-digit display. The full grid is supplied in estimates.csv. -/
theorem q2_d3_8digits : PCD.roundsTo8Real (pQ2 3) 35742444 := by
  norm_num [PCD.roundsTo8Real, pQ2, sigma]


/-- All q=2 d=3..11 model values, certified as rational inequalities. -/
theorem q2_d4_8digits : PCD.roundsTo8Real (pQ2 4) 25771005 := by
  norm_num [PCD.roundsTo8Real, pQ2, sigma]
theorem q2_d5_8digits : PCD.roundsTo8Real (pQ2 5) 20336817 := by
  norm_num [PCD.roundsTo8Real, pQ2, sigma]
theorem q2_d6_8digits : PCD.roundsTo8Real (pQ2 6) 16842847 := by
  norm_num [PCD.roundsTo8Real, pQ2, sigma]
theorem q2_d7_8digits : PCD.roundsTo8Real (pQ2 7) 14389230 := by
  norm_num [PCD.roundsTo8Real, pQ2, sigma]
theorem q2_d8_8digits : PCD.roundsTo8Real (pQ2 8) 12565949 := by
  norm_num [PCD.roundsTo8Real, pQ2, sigma]
theorem q2_d9_8digits : PCD.roundsTo8Real (pQ2 9) 11155704 := by
  norm_num [PCD.roundsTo8Real, pQ2, sigma]
theorem q2_d10_8digits : PCD.roundsTo8Real (pQ2 10) 10031559 := by
  norm_num [PCD.roundsTo8Real, pQ2, sigma]
theorem q2_d11_8digits : PCD.roundsTo8Real (pQ2 11) 9114064 := by
  norm_num [PCD.roundsTo8Real, pQ2, sigma]

theorem Q2_GP4_8DIGIT_CERTIFICATE :
    PCD.roundsTo8Real (pQ2 3) 35742444 ∧
    PCD.roundsTo8Real (pQ2 4) 25771005 ∧
    PCD.roundsTo8Real (pQ2 5) 20336817 ∧
    PCD.roundsTo8Real (pQ2 6) 16842847 ∧
    PCD.roundsTo8Real (pQ2 7) 14389230 ∧
    PCD.roundsTo8Real (pQ2 8) 12565949 ∧
    PCD.roundsTo8Real (pQ2 9) 11155704 ∧
    PCD.roundsTo8Real (pQ2 10) 10031559 ∧
    PCD.roundsTo8Real (pQ2 11) 9114064 := by
  exact ⟨q2_d3_8digits, q2_d4_8digits, q2_d5_8digits,
    q2_d6_8digits, q2_d7_8digits, q2_d8_8digits,
    q2_d9_8digits, q2_d10_8digits, q2_d11_8digits⟩

end
end PCD.FK
