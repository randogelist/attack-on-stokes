import LanglandsAssembly.LanglandsCompletion

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory
open scoped Topology BigOperators ENNReal

namespace LanglandsAssembly
namespace GrandRHArithmeticSkeleton

/-!
# GRAND_RH: arithmetic L², Hardy, Gram and prime–Laguerre skeleton

The data provider must realize all standard unitary cuspidal GL_n L-functions
over all number fields. No such universal provider is constructed here.
The primary proof takes the analytic interfaces and the finite prime-power
cancellation estimate as explicit arguments, never a proof of GRAND_RH.
-/

/-- Actual functions and arithmetic coefficients supplied by a future automorphic provider. -/
structure AutomorphicData where
  Datum : Type
  dual : Datum → Datum
  standardL : Datum → ℂ → ℂ
  coefficients : Datum → ℕ → ℂ
  inverseCoefficients : Datum → ℕ → ℂ
  vonMangoldt : Datum → ℕ → ℂ
  poleFactor : Datum → ℂ → ℂ
  hardyOrder : Datum → ℕ

/-- Literal zero predicate for the standard L-function in the open critical strip. -/
def NontrivialZero (A : AutomorphicData) (D : A.Datum) (ρ : ℂ) : Prop :=
  0 < ρ.re ∧ ρ.re < 1 ∧ A.standardL D ρ = 0

def GRAND_RH (A : AutomorphicData) : Prop :=
  ∀ (D : A.Datum) (ρ : ℂ), NontrivialZero A D ρ → ρ.re = (1 : ℝ) / 2

def RightZeroFreeAt (A : AutomorphicData) (D : A.Datum) : Prop :=
  ∀ ρ : ℂ, NontrivialZero A D ρ → ¬ ((1 : ℝ) / 2 < ρ.re)

def RightZeroFree (A : AutomorphicData) : Prop :=
  ∀ D : A.Datum, RightZeroFreeAt A D

/-- The nontrivial-zero reflection supplied by the completed functional equation. -/
def ZeroReflection (A : AutomorphicData) : Prop :=
  ∀ (D : A.Datum) (ρ : ℂ),
    NontrivialZero A D ρ → NontrivialZero A (A.dual D) (1 - ρ)

theorem GRAND_RH_iff_rightZeroFree (A : AutomorphicData)
    (reflection : ZeroReflection A) : GRAND_RH A ↔ RightZeroFree A := by
  constructor
  · intro h D ρ hρ hr
    have hc := h D ρ hρ
    linarith
  · intro h D ρ hρ
    rcases lt_trichotomy ρ.re ((1 : ℝ) / 2) with hl | hc | hr
    · have hdual := h (A.dual D) (1 - ρ) (reflection D ρ hρ)
      have hre : (1 - ρ).re = 1 - ρ.re := by simp
      exfalso
      apply hdual
      rw [hre]
      linarith
    · exact hc
    · exact False.elim (h D ρ hρ hr)

/-- Fixed Cayley center s=3, mapping the disk to Re(s)>1/2. -/
def primeCayley (w : ℂ) : ℂ := 3 + 5 * w / (1 - w)

def regularizedL (A : AutomorphicData) (D : A.Datum) (s : ℂ) : ℂ :=
  A.poleFactor D s * A.standardL D s

def cayleyLogDerivative (A : AutomorphicData) (D : A.Datum) (w : ℂ) : ℂ :=
  deriv (fun v : ℂ => regularizedL A D (primeCayley v)) w /
    regularizedL A D (primeCayley w)

def poleLogDerivative (A : AutomorphicData) (D : A.Datum) (w : ℂ) : ℂ :=
  deriv (fun v : ℂ => A.poleFactor D (primeCayley v)) w /
    A.poleFactor D (primeCayley w)

/-- Taylor coefficients of the actual regularized logarithmic derivative. -/
def taylorCoefficient (A : AutomorphicData) (D : A.Datum) (k : ℕ) : ℂ :=
  iteratedDeriv k (cayleyLogDerivative A D) 0 / (Nat.factorial k : ℂ)

def poleTaylorCoefficient (A : AutomorphicData) (D : A.Datum) (k : ℕ) : ℂ :=
  iteratedDeriv k (poleLogDerivative A D) 0 / (Nat.factorial k : ℂ)

/-- Generalized Laguerre polynomial L_k^(1), defined by its finite sum. -/
def laguerreOne (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (-1 : ℝ) ^ j * (Nat.choose (k + 1) (j + 1) : ℝ) * x ^ j /
      (Nat.factorial j : ℝ)

def primeCutoff (k : ℕ) : ℕ :=
  Nat.floor (Real.exp (4 * (k : ℝ)))

def primeLaguerreTerm (A : AutomorphicData) (D : A.Datum) (k n : ℕ) : ℂ :=
  A.vonMangoldt D n / (n : ℂ) ^ 3 *
    (laguerreOne k (5 * Real.log (n : ℝ)) : ℂ)

/-- The finite arithmetic target; no reference to a zero divisor in its definition. -/
def finitePrimeLaguerre (A : AutomorphicData) (D : A.Datum) (k : ℕ) : ℂ :=
  poleTaylorCoefficient A D k -
    5 * (∑ n ∈ Finset.Icc 2 (primeCutoff k), primeLaguerreTerm A D k n)

/-- Explicit Euler-product/Laguerre Taylor identity (external analytical bridge). -/
def PrimeLaguerreIdentity (A : AutomorphicData) : Prop :=
  ∀ (D : A.Datum) (k : ℕ),
    HasSum (fun n : ℕ => if 2 ≤ n then primeLaguerreTerm A D k n else 0)
      ((poleTaylorCoefficient A D k - taylorCoefficient A D k) / 5)

/-- Subexponential growth expressed without limsup or root conventions. -/
def Subexponential (c : ℕ → ℂ) : Prop :=
  ∀ b : ℝ, 1 < b → ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖c k‖ ≤ C * b ^ k

def FiniteArithmeticBound (A : AutomorphicData) : Prop :=
  ∀ D : A.Datum, Subexponential (finitePrimeLaguerre A D)

def BoundedDifference (x y : ℕ → ℂ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, ‖x k - y k‖ ≤ B

/-- The explicit exponentially decaying truncation remainder is an external input. -/
def ExponentialTail (A : AutomorphicData) : Prop :=
  ∀ D : A.Datum, ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ,
    ‖taylorCoefficient A D k - finitePrimeLaguerre A D k‖ ≤
      B * (677 / 1000 : ℝ) ^ k

private theorem one_le_base_pow (b : ℝ) (hb : 1 < b) (k : ℕ) :
    (1 : ℝ) ≤ b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (1 : ℝ) ≤ b := le_of_lt hb
      _ = 1 * b := (one_mul b).symm
      _ ≤ b ^ k * b := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = b ^ (k + 1) := (pow_succ b k).symm

private theorem decay_pow_le_one (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    q ^ k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      q ^ (k + 1) = q ^ k * q := pow_succ q k
      _ ≤ 1 * q := mul_le_mul_of_nonneg_right ih hq0
      _ = q := one_mul q
      _ ≤ 1 := hq1

theorem boundedDifference_of_exponentialTail (A : AutomorphicData)
    (h : ExponentialTail A) (D : A.Datum) :
    BoundedDifference (taylorCoefficient A D) (finitePrimeLaguerre A D) := by
  obtain ⟨B, hB, htail⟩ := h D
  refine ⟨B, hB, ?_⟩
  intro k
  calc
    ‖taylorCoefficient A D k - finitePrimeLaguerre A D k‖ ≤
        B * (677 / 1000 : ℝ) ^ k := htail k
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left
      (decay_pow_le_one (677 / 1000) (by norm_num) (by norm_num) k) hB
    _ = B := mul_one B

theorem subexponential_transfer {x y : ℕ → ℂ}
    (h : BoundedDifference x y) (hy : Subexponential y) :
    Subexponential x := by
  obtain ⟨B, hB, hxy⟩ := h
  intro b hb
  obtain ⟨C, hC, hc⟩ := hy b hb
  refine ⟨B + C, add_nonneg hB hC, ?_⟩
  intro k
  have hBmul : B ≤ B * b ^ k := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (one_le_base_pow b hb k) hB
  calc
    ‖x k‖ = ‖(x k - y k) + y k‖ := by rw [sub_add_cancel]
    _ ≤ ‖x k - y k‖ + ‖y k‖ := norm_add_le _ _
    _ ≤ B + C * b ^ k := add_le_add (hxy k) (hc k)
    _ ≤ B * b ^ k + C * b ^ k := add_le_add_right hBmul _
    _ = (B + C) * b ^ k := by ring

theorem subexponential_iff_of_boundedDifference {x y : ℕ → ℂ}
    (h : BoundedDifference x y) : Subexponential x ↔ Subexponential y := by
  obtain ⟨B, hB, hxy⟩ := h
  have hyx : BoundedDifference y x := by
    refine ⟨B, hB, ?_⟩
    intro k
    rw [norm_sub_rev]
    exact hxy k
  exact ⟨subexponential_transfer hyx, subexponential_transfer ⟨B, hB, hxy⟩⟩

/-- Local obstruction: an actual right-of-line zero forces a Taylor growth base > 1.
The analytic proof via a logarithmic-derivative pole and Cauchy–Hadamard is external. -/
def TaylorObstruction (A : AutomorphicData) : Prop :=
  ∀ (D : A.Datum) (ρ : ℂ), NontrivialZero A D ρ → (1 : ℝ) / 2 < ρ.re →
    ∃ b : ℝ, 1 < b ∧ ∀ C : ℝ, 0 ≤ C →
      ∃ k : ℕ, C * b ^ k < ‖taylorCoefficient A D k‖

/-- Reverse analytic implication, used only for the equivalence atlas. -/
def NoRightZeroTaylorControl (A : AutomorphicData) : Prop :=
  ∀ D : A.Datum, RightZeroFreeAt A D → Subexponential (taylorCoefficient A D)

/-- No RH inhabitant is stored. The arithmetic bound is separately supplied. -/
structure ForwardConditions (A : AutomorphicData) : Prop where
  reflection : ZeroReflection A
  tail : ExponentialTail A
  obstruction : TaylorObstruction A

structure EquivalenceConditions (A : AutomorphicData) : Prop where
  forward : ForwardConditions A
  noRightZeroTaylorControl : NoRightZeroTaylorControl A

theorem rightZeroFreeAt_of_taylorBound (A : AutomorphicData) (D : A.Datum)
    (hObstruction : TaylorObstruction A)
    (hGrowth : Subexponential (taylorCoefficient A D)) :
    RightZeroFreeAt A D := by
  intro ρ hρ hr
  obtain ⟨b, hb, hbad⟩ := hObstruction D ρ hρ hr
  obtain ⟨C, hC, hbound⟩ := hGrowth b hb
  obtain ⟨k, hk⟩ := hbad C hC
  exact (not_lt_of_ge (hbound k)) hk

/-- Minimal conditional receiving theorem. No historical RH or target axiom is used. -/
theorem GRAND_RH_CONDITIONAL_FORMAL_CLOSURE (A : AutomorphicData)
    (E : ForwardConditions A) (h : FiniteArithmeticBound A) : GRAND_RH A := by
  apply (GRAND_RH_iff_rightZeroFree A E.reflection).2
  intro D
  exact rightZeroFreeAt_of_taylorBound A D E.obstruction
    (subexponential_transfer (boundedDifference_of_exponentialTail A E.tail D) (h D))

/-- The finite-sum criterion, conditional on the explicitly stated analytic bridges. -/
theorem GRAND_RH_iff_finiteArithmeticBound (A : AutomorphicData)
    (E : EquivalenceConditions A) : GRAND_RH A ↔ FiniteArithmeticBound A := by
  constructor
  · intro h D
    have hr : RightZeroFreeAt A D :=
      (GRAND_RH_iff_rightZeroFree A E.forward.reflection).1 h D
    exact (subexponential_iff_of_boundedDifference
      (boundedDifference_of_exponentialTail A E.forward.tail D)).1
      (E.noRightZeroTaylorControl D hr)
  · exact GRAND_RH_CONDITIONAL_FORMAL_CLOSURE A E.forward

/-- Exact obstruction directly at the finite arithmetic level. -/
theorem offCriticalZero_obstructs_finiteArithmeticBound
    (A : AutomorphicData) (E : ForwardConditions A)
    (D : A.Datum) (ρ : ℂ) (hρ : NontrivialZero A D ρ)
    (hr : (1 : ℝ) / 2 < ρ.re) :
    ¬ Subexponential (finitePrimeLaguerre A D) := by
  intro h
  exact (rightZeroFreeAt_of_taylorBound A D E.obstruction
    (subexponential_transfer (boundedDifference_of_exponentialTail A E.tail D) h)) ρ hρ hr

/-! The other arithmetic L² and Hardy/Gram nodes are explicit expressions.
Their analytic links are separate optional inputs, not consequences asserted by fiat. -/

def rieszSum (a : ℕ → ℂ) (m : ℕ) (x : ℝ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 (Nat.floor x),
    a n * (((1 - (n : ℝ) / x) ^ m : ℝ) : ℂ)) / (Nat.factorial m : ℂ)

def inverseEnergy (A : AutomorphicData) (D : A.Datum) (m : ℕ) (σ : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Set.Ici (1 : ℝ),
    ENNReal.ofReal (‖rieszSum (A.inverseCoefficients D) m x‖ ^ 2 /
      Real.rpow x (1 + 2 * σ))

def InverseEnergyAt (A : AutomorphicData) (D : A.Datum) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 1 ≤ m ∧
    inverseEnergy A D m ((1 : ℝ) / 2 + ε) < ⊤

def hardyF (A : AutomorphicData) (D : A.Datum) (z : ℂ) : ℂ :=
  regularizedL A D ((1 / 2 : ℂ) + z) / (1 + z) ^ A.hardyOrder D

def causalArithmetic (A : AutomorphicData) (q : A.Datum → ℝ → ℂ)
    (D : A.Datum) (u : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor (Real.exp u)),
    A.coefficients D n / (Real.sqrt (n : ℝ) : ℂ) * q D (u - Real.log (n : ℝ))

/-- Forward L² realization, with the rational inverse-Laplace kernel external. -/
structure CausalL2Conditions (A : AutomorphicData) where
  kernel : A.Datum → ℝ → ℂ
  squareIntegrable : ∀ D : A.Datum,
    (∫⁻ u in Set.Ici (0 : ℝ), ENNReal.ofReal (‖causalArithmetic A kernel D u‖ ^ 2)) < ⊤
  laplaceIdentity : ∀ (D : A.Datum) (z : ℂ), 0 < z.re →
    (∫ u in Set.Ici (0 : ℝ), causalArithmetic A kernel D u *
      Complex.exp (-z * (u : ℂ))) = hardyF A D z

def circlePoint (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

def diskBoundaryF (A : AutomorphicData) (D : A.Datum) (θ : ℝ) : ℂ :=
  hardyF A D ((1 + circlePoint θ) / (1 - circlePoint θ))

def hardyPolynomial (N : ℕ) (v : Fin N → ℂ) (w : ℂ) : ℂ :=
  ∑ j : Fin N, v j * w ^ (j : ℕ)

/-- Disk version of approximation of the normalized half-plane kernel e_0. -/
def hardySquaredError (A : AutomorphicData) (D : A.Datum)
    (N : ℕ) (v : Fin N → ℂ) : ℝ :=
  (1 / (2 * Real.pi)) *
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖1 - diskBoundaryF A D θ * hardyPolynomial N v (circlePoint θ)‖ ^ 2)

def HardyApproximationAt (A : AutomorphicData) (D : A.Datum) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (v : Fin N → ℂ), hardySquaredError A D N v < ε

def gramMatrix (A : AutomorphicData) (D : A.Datum) (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ :=
  fun i j => ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((‖diskBoundaryF A D θ‖ ^ 2 : ℝ) : ℂ) *
        (star (circlePoint θ ^ (i : ℕ)) * circlePoint θ ^ (j : ℕ)))

def gramRatio (A : AutomorphicData) (D : A.Datum) (N : ℕ) : ℝ :=
  (gramMatrix A D (N + 1)).det.re / (gramMatrix A D N).det.re

def GramClosureAt (A : AutomorphicData) (D : A.Datum) : Prop :=
  Tendsto (gramRatio A D) atTop (𝓝 (‖hardyF A D 1‖ ^ 2))

def jensenDefect (A : AutomorphicData) (D : A.Datum) : ℝ :=
  (1 / Real.pi) *
      (∫ t : ℝ, Real.log ‖hardyF A D ((t : ℂ) * Complex.I)‖ / (1 + t ^ 2)) -
    Real.log ‖hardyF A D 1‖

def JensenClosureAt (A : AutomorphicData) (D : A.Datum) : Prop :=
  jensenDefect A D = 0

/-- Pointwise analytic obligations for the optional equivalence atlas. -/
structure L2AtlasConditions (A : AutomorphicData) : Prop where
  inverseEnergy : ∀ D : A.Datum, RightZeroFreeAt A D ↔ InverseEnergyAt A D
  hardy : ∀ D : A.Datum, RightZeroFreeAt A D ↔ HardyApproximationAt A D
  gram : ∀ D : A.Datum, HardyApproximationAt A D ↔ GramClosureAt A D
  jensen : ∀ D : A.Datum, GramClosureAt A D ↔ JensenClosureAt A D

private theorem family_iff {D : Type} {P Q : D → Prop} (h : ∀ d : D, P d ↔ Q d) :
    (∀ d : D, P d) ↔ (∀ d : D, Q d) :=
  ⟨fun hp d => (h d).1 (hp d), fun hq d => (h d).2 (hq d)⟩

theorem GRAND_RH_ARITHMETIC_ATLAS (A : AutomorphicData)
    (E : EquivalenceConditions A) (H : L2AtlasConditions A) :
    (GRAND_RH A ↔ (∀ D : A.Datum, InverseEnergyAt A D)) ∧
    (GRAND_RH A ↔ (∀ D : A.Datum, HardyApproximationAt A D)) ∧
    (GRAND_RH A ↔ (∀ D : A.Datum, GramClosureAt A D)) ∧
    (GRAND_RH A ↔ (∀ D : A.Datum, JensenClosureAt A D)) ∧
    (GRAND_RH A ↔ FiniteArithmeticBound A) := by
  have hr := GRAND_RH_iff_rightZeroFree A E.forward.reflection
  have hi := hr.trans (family_iff H.inverseEnergy)
  have hh := hr.trans (family_iff H.hardy)
  have hg := hh.trans (family_iff H.gram)
  have hj := hg.trans (family_iff H.jensen)
  exact ⟨hi, hh, hg, hj, GRAND_RH_iff_finiteArithmeticBound A E⟩

/-- External all-number-field, all-degree unitary cuspidal universe.
A concrete provider must construct this interface; an arbitrary instance alone
does not certify that the universe is the intended automorphic category. -/
structure AutomorphicUniverse where
  NumberField : Type
  Cuspidal : NumberField → ℕ → Type
  standardL : ∀ (K : NumberField) (n : ℕ), Cuspidal K n → ℂ → ℂ

def GRAND_RH_on (U : AutomorphicUniverse) : Prop :=
  ∀ (K : U.NumberField) (n : ℕ), 0 < n →
    ∀ (π : U.Cuspidal K n) (ρ : ℂ), 0 < ρ.re → ρ.re < 1 →
      U.standardL K n π ρ = 0 → ρ.re = (1 : ℝ) / 2

structure ExactAutomorphicCoverage (A : AutomorphicData) (U : AutomorphicUniverse) where
  encode : ∀ (K : U.NumberField) (n : ℕ), 0 < n → U.Cuspidal K n → A.Datum
  exactL : ∀ (K : U.NumberField) (n : ℕ) (hn : 0 < n)
    (π : U.Cuspidal K n) (s : ℂ),
      A.standardL (encode K n hn π) s = U.standardL K n π s

theorem GRAND_RH_ALL_AUTOMORPHIC_CONDITIONAL
    (A : AutomorphicData) (U : AutomorphicUniverse)
    (C : ExactAutomorphicCoverage A U) (E : ForwardConditions A)
    (h : FiniteArithmeticBound A) : GRAND_RH_on U := by
  intro K n hn π ρ hlo hhi hz
  exact GRAND_RH_CONDITIONAL_FORMAL_CLOSURE A E h (C.encode K n hn π) ρ
    ⟨hlo, hhi, (C.exactL K n hn π ρ).trans hz⟩

/-- Optional compatibility with the historical selected-family GRAND_RH_PLUS. -/
structure HistoricalFamilyCoverage (A : AutomorphicData) (F : LanglandsFamily) where
  encode : A.Datum → F.Datum
  preserveZero : ∀ (D : A.Datum) (ρ : ℂ),
    NontrivialZero A D ρ → F.nontrivialZero (encode D) ρ

theorem grandRH_of_historicalFamily (A : AutomorphicData) (F : LanglandsFamily)
    (C : HistoricalFamilyCoverage A F) (h : GRAND_RH_PLUS F) : GRAND_RH A := by
  intro D ρ hρ
  exact h (C.encode D) ρ (C.preserveZero D ρ hρ)

end GrandRHArithmeticSkeleton
end LanglandsAssembly
