import AttackOnTPC.ArithmeticCore
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exact objects of the mixed sieve comparison

The arithmetic expression uses real embeddings of rational sums.
The primality tests and the cube cut have natural number arguments.
The index of Nat.nth is zero based. The discrepancy uses ranks 1 through k.
-/

set_option autoImplicit false
noncomputable section

open Filter

namespace AttackOnTPC.RHTPC

def H (n : ℕ) : ℝ := ∑ i ∈ Finset.Icc 1 n, (i : ℝ)⁻¹

theorem H_eq (m : ℕ) : H m = (harmonic m : ℝ) := by
  simp only [H, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

def h (n : ℕ) : ℝ := H (n^2) - H n

def C (n : ℕ) : ℝ := ∑ m ∈ Finset.Icc 2 n, (h m)⁻¹

theorem h_nonneg (m : ℕ) : 0 ≤ h m := by
  have hm : m ≤ m ^ 2 := by
    cases m with
    | zero => simp
    | succ k =>
      rw [sq]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
  unfold h H
  apply sub_nonneg.mpr
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro i hi
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
  exact Finset.mem_Icc.mpr ⟨hl, hu.trans hm⟩

theorem C_mono : Monotone C := by
  intro i j hij
  unfold C
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => inv_nonneg.mpr (h_nonneg m))
  intro m hm
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hm
  exact Finset.mem_Icc.mpr ⟨hl, hu.trans hij⟩

/-- See Predictor for existence of the least rank crossing. -/
def a (k : ℕ) : ℕ := sInf {n : ℕ | 2 ≤ n ∧ (k : ℝ) ≤ C n}

def primeCount (m : ℕ) : ℕ := ((Finset.Icc 2 m).filter Nat.Prime).card

def D (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, ((Nat.nth Nat.Prime i : ℝ) - (a (i+1) : ℝ))

def B (X : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 2 X, (max 0 (-D (primeCount m)))^2

def starts (X : ℕ) : Finset ℕ := (Finset.Icc 3 X).filter Nat.Prime

def largeDivisors (X p : ℕ) : Finset ℕ :=
  (p+2).divisors.filter (fun d => X+2 < d^3)

def smallDivisors (X p : ℕ) : Finset ℕ :=
  (p+2).divisors.filter (fun d => d^3 ≤ X+2)

def mob (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℤ)

def R (X : ℕ) : ℝ :=
  ∑ p ∈ starts X, h p * ∑ d ∈ largeDivisors X p, mob d * h d

/-- The factor 2 belongs in this sieve product. -/
def primorialCut (X : ℕ) : ℕ :=
  ∏ q ∈ (Finset.Icc 2 (X+2)).filter (fun q => q.Prime ∧ q^3 ≤ X+2), q

def survivors (X : ℕ) : Finset ℕ :=
  (starts X).filter (fun p => (p+2).Coprime (primorialCut X))

def S (X : ℕ) : ℝ := ∑ p ∈ survivors X, B p

/-- CX (A). The named conjecture is a proposition, passed to proofs explicitly. -/
def CX_RH_TPC_MIXED_SIEVE : Prop :=
  ∀ᶠ X : ℕ in atTop,
    S X + (X : ℝ)^3 * R X ≤ (X : ℝ)^4 + B X / 2

/-- Sole-CX target. Its type is kept distinct from the theorem with open proofs. -/
def ConditionalClosure : Prop :=
  CX_RH_TPC_MIXED_SIEVE → (_root_.RiemannHypothesis ↔ AttackOnTPC.TwinPrimeConjecture)

def mass (X : ℕ) : ℝ :=
  ∑ p ∈ starts X, Real.log p * ArithmeticFunction.vonMangoldt (p+2)

def largeLog (X : ℕ) : ℝ :=
  ∑ p ∈ starts X, Real.log p * ∑ d ∈ largeDivisors X p, mob d * Real.log d

def smallMain (X : ℕ) : ℝ :=
  - (∑ p ∈ starts X, Real.log p * ∑ d ∈ smallDivisors X p, mob d * Real.log d)

def powers (X : ℕ) : ℝ :=
  ∑ p ∈ (starts X).filter (fun p => ¬ Nat.Prime (p+2)),
    Real.log p * ArithmeticFunction.vonMangoldt (p+2)

def twinMass (X : ℕ) : ℝ :=
  ∑ p ∈ (starts X).filter (fun p => Nat.Prime (p+2)),
    Real.log p * ArithmeticFunction.vonMangoldt (p+2)

end AttackOnTPC.RHTPC
