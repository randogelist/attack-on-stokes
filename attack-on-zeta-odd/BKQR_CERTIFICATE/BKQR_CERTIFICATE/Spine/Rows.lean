import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact specifications of the finite rows. The progression uses the
paper's j (j! and not (j+1)!). The pair sum below is a specification,
not a recommendation to enumerate a billion ordered pairs inside Lean. -/

namespace BKQ.Certificate
noncomputable section

inductive Order where
  | five
  | seven
  deriving DecidableEq

def degree : Order → ℕ
  | .five => 6
  | .seven => 9

def exponent : Order → ℕ
  | .five => 5
  | .seven => 7

def etaScale : Order → ℕ
  | .five => 16
  | .seven => 64

def theta : Order → ℝ
  | .five => (riemannZeta 5).re
  | .seven => (riemannZeta 7).re

def cap (j : ℕ) : ℕ := 1 + 2 ^ (j + 2) * j.factorial
def grid (j : ℕ) : ℕ := 2 ^ (40 + j)
def poly (s : Order) (p : ℕ) : ℕ := p ^ (degree s - 1) * (p - 1)

def window (j : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 (2 ^ (j + 2))).image
    (fun m : ℕ => 1 + m * j.factorial)).filter Nat.Prime

def firstPrime (j : ℕ) : ℕ :=
  if hw : (window j).Nonempty then (window j).min' hw else 1

def valuation (s : Order) (p : ℕ) : ℕ := padicValNat (exponent s) (p - 1)

def scale (s : Order) (j : ℕ) : ℕ :=
  exponent s ^ (5 * (window j).sup (valuation s))

def intWeight (s : Order) (j p : ℕ) : ℕ :=
  let v := (window j).sup (valuation s)
  scale s j - exponent s ^ (5 * (v - valuation s p))

def binTail (L i : ℕ) : ℕ := ∑ k ∈ Finset.Icc i L, Nat.choose L k

def signedSum (s : Order) (L : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 L,
    (-1 : ℤ) ^ (i - 1) * ((binTail L i / i ^ exponent s : ℕ) : ℤ)

def lower (s : Order) (L : ℕ) : ℝ :=
  (etaScale s : ℝ) * ((signedSum s L : ℝ) - ((L : ℝ) + 1)) /
    (((etaScale s - 1 : ℕ) : ℝ) * (2 : ℝ) ^ L)

def widthNum (s : Order) (L : ℕ) : ℕ := 2 * etaScale s * (L + 1)
def widthDen (s : Order) (L : ℕ) : ℕ := (etaScale s - 1) * 2 ^ L

/-- This analytic estimate is a separate formal obligation. -/
def EtaEnclosure (s : Order) : Prop :=
  ∀ L : ℕ, 1 ≤ L →
    0 < theta s - lower s L ∧
    theta s - lower s L < (widthNum s L : ℝ) / (widthDen s L : ℝ)

def startDepth (s : Order) (j : ℕ) : ℕ :=
  degree s * ((cap j).log2 + 1) + j + 80

def workSize (s : Order) (j : ℕ) : ℕ := grid j * cap j ^ degree s

private theorem sq_le_two_pow (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
      rw [pow_succ 2 n]
      nlinarith [Nat.mul_le_mul_right n hn]

theorem depth_exists (s : Order) (j : ℕ) :
    ∃ L : ℕ, startDepth s j ≤ L ∧ workSize s j * widthNum s L < widthDen s L := by
  let k := workSize s j * (2 * etaScale s)
  let L := startDepth s j + 2 * k + 4
  have hL : 4 ≤ L := by dsimp [L]; omega
  have hk : 2 * k < L := by dsimp [L]; omega
  have ha : 1 ≤ etaScale s - 1 := by cases s <;> decide
  refine ⟨L, by dsimp [L]; omega, ?_⟩
  calc
    workSize s j * widthNum s L = k * (L + 1) := by
      unfold widthNum
      exact (Nat.mul_assoc _ _ _).symm
    _ ≤ k * (2 * L) := Nat.mul_le_mul_left _ (by omega)
    _ = (2 * k) * L := by ring
    _ < L * L := Nat.mul_lt_mul_of_pos_right hk (by omega)
    _ = L ^ 2 := (pow_two _).symm
    _ ≤ 2 ^ L := sq_le_two_pow L hL
    _ ≤ widthDen s L := by
      unfold widthDen
      simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ L) ha

def depth (s : Order) (j : ℕ) : ℕ := Nat.find (depth_exists s j)

theorem depth_spec (s : Order) (j : ℕ) :
    startDepth s j ≤ depth s j ∧
      workSize s j * widthNum s (depth s j) < widthDen s (depth s j) :=
  Nat.find_spec (depth_exists s j)

def correction : Order → ℕ → ℕ → ℕ
  | .five, j, p => 5 * grid j / (12 * p)
  | .seven, j, p => 7 * (p - 1) * grid j / (10 * p * p)

def tick (s : Order) (j p : ℕ) : ℤ :=
  (⌊((grid j * poly s p : ℕ) : ℝ) * lower s (depth s j)⌋ +
    (correction s j p : ℤ)) % (grid j : ℤ)

def gap (s : Order) (j p q : ℕ) : ℕ :=
  let t := (tick s j p - tick s j q).natAbs
  min t (grid j - t)

def loss (s : Order) (j : ℕ) : ℕ :=
  ∑ p ∈ window j, ∑ q ∈ window j, intWeight s j p * intWeight s j q * gap s j p q

def baseMass (s : Order) (j : ℕ) : ℕ :=
  grid j * (∑ p ∈ window j, intWeight s j p) ^ 2

def errDen (s : Order) (j : ℕ) : ℕ :=
  match s with
  | .five => 24 * firstPrime j ^ 2
  | .seven => 6 * firstPrime j ^ 3

def errCoeff : Order → ℕ
  | .five => 7
  | .seven => 11

/-- Ordered pairs give twice the unordered distance sum in the calculators. -/
def rowData (s : Order) (j : ℕ) : ℕ × ℕ :=
  let D := baseMass s j
  let v := errDen s j
  let G := grid j
  ((D - 2 * loss s j) * v * G + D * (2 * (3 * v + errCoeff s * G)), D * v * G)

/-- Saturated upper ceiling. The zero-mass convention is included. -/
def rounded (j : ℕ) (z : ℕ × ℕ) : ℕ :=
  if z.2 ≤ z.1 then 2 ^ j else (2 ^ j * z.1 + z.2 - 1) / z.2

def h (s : Order) (j : ℕ) : ℕ := rounded j (rowData s j)

end
end BKQ.Certificate
