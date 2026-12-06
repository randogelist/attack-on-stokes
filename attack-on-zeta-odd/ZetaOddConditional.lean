import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mixed AHVRPNT/GP/HVR circle receiver for zeta(7)

This is a conditional receiving theorem, not an unconditional proof.
The analytic providers below are explicit theorem hypotheses. Their B-Tier
derivation and the still-open mixed HVR packet admission are in B-Tier.txt.
The concrete readout is the regularized additive prime-power resolvent of
the rational Hankel determinant approximants, not an arbitrary special value.

Prepared source; no native compilation or theorem-level audit is claimed.
-/

noncomputable section

open scoped BigOperators Topology

namespace ZetaOdd

/-- The actual Riemann zeta special value. -/
def zetaSeven : ℝ := (riemannZeta (7 : ℂ)).re

def harmonicSeven (k : ℕ) : ℚ :=
  (Finset.range k).sum fun j => 1 / ((j : ℚ) + 1) ^ 7

def gramMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j =>
    1 / ((i.val : ℚ) + (j.val : ℚ) + 1) ^ 7 -
      1 / ((i.val : ℚ) + (j.val : ℚ) + 2) ^ 7

def momentMatrix (n : ℕ) (x : ℚ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  fun i j => x - harmonicSeven (i.val + j.val)

def determinantValue (n : ℕ) (x : ℚ) : ℚ :=
  (momentMatrix n x).det

/-- The rational affine Hankel determinant root. The nonzero Gram
denominator and the interpretation as a root are analytical groundwork. -/
def determinantApproximant (n : ℕ) : ℚ :=
  -(determinantValue n 0) / (gramMatrix n).det

def phase (m : ℕ) : ℚ :=
  (Nat.factorial (Nat.sqrt m) : ℚ) * determinantApproximant (2 ^ m)

def principalResidue (m : ℕ) : ℂ :=
  (ArithmeticFunction.moebius (phase m).den : ℂ) /
    (Nat.totient (phase m).den : ℂ)

def additivePhase (m n : ℕ) : ℂ :=
  Complex.exp
    (2 * (Real.pi : ℂ) * Complex.I * ((phase m : ℝ) : ℂ) * (n : ℂ))

/-- This series is the readout in the absolutely convergent region Re(s)>1.
The analytic continuation is supplied by the exact readout and holomorphy
fields of CircleProviders, rather than evaluating a divergent series. -/
def regularizedPrimeSeries (m : ℕ) (s : ℂ) : ℂ :=
  (∑' j : ℕ,
    (ArithmeticFunction.vonMangoldt (j + 1) : ℂ) *
      additivePhase m (j + 1) / Complex.cpow ((j : ℂ) + 1) s) -
    principalResidue m / (s - 1)

/-- Normalized circle L2 energy, on the circle of radius 1/4 about 1. -/
def mixedCircleEnergy (R : ℕ → ℂ → ℂ) (m : ℕ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    intervalIntegral
      (fun θ : ℝ =>
        ‖R m (1 + (1 / 4 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2)
      0 (2 * Real.pi) MeasureTheory.volume

/-- The removable value at 1 is prescribed, not obtained by evaluating
a totalized field division at the pole. -/
def defect (R : ℕ → ℂ → ℂ) (m : ℕ) (s : ℂ) : ℂ := by
  classical
  exact if s = 1 then -1
    else (s - 1) * (R m s + deriv riemannZeta s / riemannZeta s)

def diskMaximum (f : ℂ → ℂ) (c : ℂ) (r : ℝ) : ℝ :=
  sSup ((fun s : ℂ => ‖f s‖) '' Metric.closedBall c r)

def innerMaximum (R : ℕ → ℂ → ℂ) (m : ℕ) : ℝ :=
  diskMaximum (defect R m) (17 / 16 : ℂ) (1 / 32 : ℝ)

def outerMaximum (R : ℕ → ℂ → ℂ) (m : ℕ) : ℝ :=
  diskMaximum (defect R m) (17 / 16 : ℂ) (1 / 8 : ℝ)

def obstructionRate : ℝ := (3 / 8 : ℝ) * Real.log 2

/-- Cofinal, not necessarily eventual, subexponential growth. For
nonnegative V, equivalent on paper to liminf log(1+V_m)/m = 0.
The positive constant C is included so fixed factors can be absorbed. -/
def CofinalSubexponential (V : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ C : ℝ, 0 < C → ∀ N : ℕ,
    ∃ m : ℕ, N ≤ m ∧ C * (1 + V m) < Real.exp (ε * (m : ℝ))

/-- Analytic groundwork, kept as explicit providers for the first
conditional formal receiver. In B-Tier.txt the estimates follow from the
determinant representation, GRH holomorphy and classical complex analysis.
No provider here is a global axiom or an assertion of irrationality. -/
structure CircleProviders (R : ℕ → ℂ → ℂ) where
  gram_nonsingular : ∀ n : ℕ, (gramMatrix n).det ≠ 0
  determinant_positive : ∀ n : ℕ, 0 < zetaSeven - (determinantApproximant n : ℝ)
  determinant_rate :
    Filter.Tendsto
      (fun n : ℕ => (n : ℝ) ^ 12 * (zetaSeven - (determinantApproximant n : ℝ)))
      Filter.atTop (𝓝 (120 : ℝ))
  exact_readout : ∀ (m : ℕ) (s : ℂ), 1 < s.re →
    R m s = regularizedPrimeSeries m s
  resolvent_holomorphic : ∀ m : ℕ,
    DifferentiableOn ℂ (R m) (Metric.ball (1 : ℂ) (1 / 3 : ℝ))
  defect_holomorphic : ∀ m : ℕ,
    DifferentiableOn ℂ (defect R m) (Metric.ball (1 : ℂ) (1 / 3 : ℝ))
  energy_nonneg : ∀ m : ℕ, 0 ≤ mixedCircleEnergy R m
  inner_nonneg : ∀ m : ℕ, 0 ≤ innerMaximum R m
  outer_nonneg : ∀ m : ℕ, 0 ≤ outerMaximum R m
  inner_decay : ∀ (q : ℚ), zetaSeven = (q : ℝ) →
    ∀ a : ℝ, 0 < a → a < obstructionRate →
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
        innerMaximum R m * Real.exp (a * (m : ℝ)) ≤ 1
  three_circle : ∀ m : ℕ, 1 ≤ innerMaximum R m * outerMaximum R m
  outerConstant : ℝ
  outerConstant_pos : 0 < outerConstant
  outer_bound : ∀ m : ℕ,
    outerMaximum R m ≤ outerConstant * (1 + Real.sqrt (mixedCircleEnergy R m))

theorem cofinalSubexponential_mono {U V : ℕ → ℝ}
    (hUV : ∀ m, U m ≤ V m) (hV : CofinalSubexponential V) :
    CofinalSubexponential U := by
  intro ε hε C hC N
  obtain ⟨m, hm, hsmall⟩ := hV ε hε C hC N
  refine ⟨m, hm, lt_of_le_of_lt ?_ hsmall⟩
  have hadd : 1 + U m ≤ 1 + V m := by
    linarith [hUV m]
  exact mul_le_mul_of_nonneg_left hadd hC.le

theorem cofinalSubexponential_sqrt (E : ℕ → ℝ)
    (hnonneg : ∀ m, 0 ≤ E m) (h : CofinalSubexponential E) :
    CofinalSubexponential (fun m => Real.sqrt (E m)) := by
  intro ε hε C hC N
  have htwoC : 0 < 2 * C := mul_pos (by norm_num) hC
  obtain ⟨m, hm, hsmall⟩ := h ε hε (2 * C) htwoC N
  have hs : 1 + Real.sqrt (E m) ≤ 2 * (1 + E m) := by
    nlinarith [sq_nonneg (Real.sqrt (E m) - 1),
      Real.sq_sqrt (hnonneg m), hnonneg m]
  refine ⟨m, hm, ?_⟩
  calc
    C * (1 + Real.sqrt (E m)) ≤ C * (2 * (1 + E m)) :=
      mul_le_mul_of_nonneg_left hs hC.le
    _ = (2 * C) * (1 + E m) := by ring
    _ < Real.exp (ε * (m : ℝ)) := hsmall

/-- The quantitative three-circle obstruction at every strictly subcritical
rate. The endpoint liminf exponent (3/4) log 2 is derived in B-Tier.txt. -/
theorem rationalityForcesExponentialNorm
    (R : ℕ → ℂ → ℂ) (P : CircleProviders R)
    (q : ℚ) (hq : zetaSeven = (q : ℝ))
    (a : ℝ) (ha : 0 < a) (hrate : a < obstructionRate) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      Real.exp (a * (m : ℝ)) ≤
        P.outerConstant * (1 + Real.sqrt (mixedCircleEnergy R m)) := by
  obtain ⟨N, hN⟩ := P.inner_decay q hq a ha hrate
  refine ⟨N, ?_⟩
  intro m hm
  calc
    Real.exp (a * (m : ℝ)) = 1 * Real.exp (a * (m : ℝ)) :=
      (one_mul _).symm
    _ ≤ (innerMaximum R m * outerMaximum R m) * Real.exp (a * (m : ℝ)) :=
      mul_le_mul_of_nonneg_right (P.three_circle m) (Real.exp_pos _).le
    _ = (innerMaximum R m * Real.exp (a * (m : ℝ))) * outerMaximum R m := by
      ring
    _ ≤ 1 * outerMaximum R m :=
      mul_le_mul_of_nonneg_right (hN m hm) (P.outer_nonneg m)
    _ = outerMaximum R m := one_mul _
    _ ≤ P.outerConstant * (1 + Real.sqrt (mixedCircleEnergy R m)) :=
      P.outer_bound m

theorem irrationalOfNormAdmission
    (R : ℕ → ℂ → ℂ) (P : CircleProviders R)
    (hvr : CofinalSubexponential (fun m => Real.sqrt (mixedCircleEnergy R m))) :
    Irrational zetaSeven := by
  classical
  by_contra hirr
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hirr
  let a : ℝ := Real.log 2 / 4
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < a := by
    dsimp [a]
    linarith
  have hrate : a < obstructionRate := by
    dsimp [a, obstructionRate]
    linarith
  obtain ⟨N, hlower⟩ := rationalityForcesExponentialNorm R P q hq a ha hrate
  obtain ⟨m, hm, hupper⟩ := hvr a ha P.outerConstant P.outerConstant_pos N
  exact (not_lt_of_ge (hlower m hm)) hupper

/-- Main soft conditional receiver. The mixed HVR energy admission is
an explicit, unresolved hypothesis, not a result of GRH alone. -/
theorem HVR_GP_AHVRPNT_ZETA7_IRRATIONALITY
    (R : ℕ → ℂ → ℂ) (P : CircleProviders R)
    (hvr : CofinalSubexponential (mixedCircleEnergy R)) :
    Irrational zetaSeven := by
  exact irrationalOfNormAdmission R P
    (cofinalSubexponential_sqrt (mixedCircleEnergy R) P.energy_nonneg hvr)

/-- CellNorm records the norms of the cells of one compatible HVR packet. -/
def packetVariation (cellNorm : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  (Finset.range (m + 1)).sum (cellNorm m)

/-- The exact mixed-packet cell receiver, with the historical variation
growth and the norm equality explicitly assumed for the same packet.
An exact L2 cell equality implies this norm equality on paper. -/
theorem HVR_MIXED_GAUSS_PACKET_CELL_READOUT
    (R : ℕ → ℂ → ℂ) (P : CircleProviders R)
    (cellNorm : ℕ → ℕ → ℝ)
    (nonnegative : ∀ m j, 0 ≤ cellNorm m j)
    (readout : ∀ m, cellNorm m 0 = Real.sqrt (mixedCircleEnergy R m))
    (growth : CofinalSubexponential (packetVariation cellNorm)) :
    Irrational zetaSeven := by
  apply irrationalOfNormAdmission R P
  refine cofinalSubexponential_mono ?_ growth
  intro m
  rw [← readout m]
  unfold packetVariation
  exact Finset.single_le_sum (fun j _ => nonnegative m j)
    (Finset.mem_range.mpr (Nat.zero_lt_succ m))

end ZetaOdd
