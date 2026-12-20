import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Basic
import AHVRPNTChecks.GP4D.main

/-!
The finite statistic uses order r = k+1, the cutoff 10^r and the Taylor
denominator k!. The exceptional set uses a strict inequality. All prime
and continuous terms are centered at 2+it. No zero data enter L.
-/

set_option autoImplicit false
noncomputable section
namespace AHVR.PrimeReconstruction.GPExceedance

def center (t : ℝ) : ℂ := 2 + (t : ℂ) * Complex.I

def primeCoeff (n : ℕ) : ℂ := if n.Prime then (Real.log n : ℂ) else 0

def primeTerm (k : ℕ) (t : ℝ) (n : ℕ) : ℂ :=
  LSeries.term (LSeries.logMul^[k] primeCoeff) (center t) n / (k.factorial : ℂ)

def finitePrime (k : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (10^(k+1)+1), primeTerm k t n

def fullPrime (k : ℕ) (t : ℝ) : ℂ := ∑' n, primeTerm k t n

def poleTerm (k : ℕ) (t : ℝ) : ℂ := 1 / (center t - 1)^(k+1)

/-- The integral of (log x)^k x^(-s) / k! from 1 to 10^(k+1),
written using its finite antiderivative. -/
def finitePole (k : ℕ) (t : ℝ) : ℂ :=
  poleTerm k t - Complex.exp ((1 - center t) * (Real.log ((10 : ℝ)^(k+1)) : ℂ)) *
    ∑ j ∈ Finset.range (k+1), (Real.log ((10 : ℝ)^(k+1)) : ℂ)^j /
      (j.factorial : ℂ) / (center t - 1)^(k+1-j)

def discrepancy (k : ℕ) (t : ℝ) : ℂ := finitePrime k t - finitePole k t

def exceed (k : ℕ) : Set ℝ := {t | (2/3 : ℝ)^(k+1) < ‖discrepancy k t‖}

def weight (t : ℝ) : ℝ := 2 / (Real.pi * (4 + t^2))

def mass (S : Set ℝ) : ℝ := ∫ t : ℝ, S.indicator weight t

/-- L k denotes L_{k+1} in the paper. -/
def L (k : ℕ) : ℝ := mass (exceed k)

def rightZeros : Set ℂ := {z | 1/2 < z.re ∧ z ≠ 1 ∧ riemannZeta z = 0}

/-- Union of open height intervals seen at distance less than 3/2. -/
def shadow : Set ℝ := {t | ∃ z ∈ rightZeros, ‖center t - z‖ < 3/2}

def zetaReg : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ 1
def regLog (s : ℂ) : ℂ := -deriv zetaReg s / zetaReg s

end AHVR.PrimeReconstruction.GPExceedance
