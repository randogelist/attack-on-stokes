import NOWHERE_DENSE_SPECTRAL_SET.ArithmeticGridTower
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Exact rational-polynomial criterion for the finite Fourier equations.
No complex numerical zero tests, no conjectural number-theoretic input. -/
set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open Polynomial Complex
open scoped BigOperators ENNReal

/-- Shift each signed coordinate difference by q so all exponents
are natural numbers. The extra integral phase is exactly one. -/
def gridExponent {d : ℕ} (q : ℕ) (a l l' : GridIndex d) : ℕ :=
  ∑ i, (l i+q-l' i)*a i

def gridMask {d : ℕ} (q : ℕ) (A : Finset (GridIndex d))
    (l l' : GridIndex d) : ℚ[X] :=
  ∑ a ∈ A, Polynomial.X ^ gridExponent q a l l'

def gridRoot (q : ℕ) : ℂ := Complex.exp (2*Real.pi*Complex.I/q)

theorem NDS_gridExponent_cast {d : ℕ} (q : ℕ) (a l l' : GridIndex d)
    (hl' : ∀ i, l' i < q) :
    (gridExponent q a l l' : ℝ) =
      ∑ i, ((l i : ℝ)+(q : ℝ)-(l' i : ℝ))*(a i : ℝ) := by
  unfold gridExponent
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hle : l' i ≤ l i+q := (le_of_lt (hl' i)).trans (Nat.le_add_left _ _)
  rw [Nat.cast_mul,Nat.cast_sub hle,Nat.cast_add]

theorem NDS_gridRoot_pow {d : ℕ} (q : ℕ) (hq : 0 < q)
    (a l l' : GridIndex d) (hl' : ∀ i, l' i < q) :
    gridRoot q ^ gridExponent q a l l' =
      exponentialCharacter (fun i => ((l i : ℝ)-(l' i : ℝ))/q)
        (fun i => (a i : ℝ)) := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have he : (gridExponent q a l l' : ℝ)/q =
      (∑ i, (((l i : ℝ)-(l' i : ℝ))/q)*(a i : ℝ)) +
        (∑ i, (a i : ℝ)) := by
    rw [NDS_gridExponent_cast q a l l' hl',Finset.sum_div,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    field_simp
    ring
  unfold gridRoot exponentialCharacter
  rw [← Complex.exp_nat_mul]
  have hExp :
      (gridExponent q a l l' : ℂ) * (2 * Real.pi * Complex.I / q) =
      (2 * Real.pi * Complex.I *
        ((∑ i, (((l i : ℝ)-(l' i : ℝ))/q)*(a i : ℝ)) : ℂ)) +
      ((∑ i, a i : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    calc
      _ = 2*Real.pi*Complex.I * ((gridExponent q a l l' : ℂ)/q) := by ring
      _ = 2*Real.pi*Complex.I * (((gridExponent q a l l' : ℝ)/q : ℝ) : ℂ) := by
        push_cast
        ring
      _ = _ := by
        rw [he]
        push_cast
        ring
  rw [hExp,Complex.exp_add,Complex.exp_nat_mul_two_pi_mul_I,mul_one]
  push_cast <;> rfl

theorem NDS_gridMask_aeval {d : ℕ} (q : ℕ) (hq : 0 < q)
    (A : Finset (GridIndex d)) (l l' : GridIndex d) (hl' : ∀ i, l' i < q) :
    Polynomial.aeval (gridRoot q) (gridMask q A l l') =
      ∑ a ∈ A, exponentialCharacter (fun i => ((l i : ℝ)-(l' i : ℝ))/q)
        (fun i => (a i : ℝ)) := by
  unfold gridMask
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_pow,Polynomial.aeval_X,NDS_gridRoot_pow q hq a l l' hl']

/-- Exact cyclotomic divisibility iff the finite Fourier entry vanishes. -/
theorem NDS_gridMask_zero_iff {d : ℕ} (q : ℕ) (hq : 0 < q)
    (A : Finset (GridIndex d)) (l l' : GridIndex d) (hl' : ∀ i, l' i < q) :
    cyclotomic q ℚ ∣ gridMask q A l l' ↔
      (∑ a ∈ A, exponentialCharacter (fun i => ((l i : ℝ)-(l' i : ℝ))/q)
          (fun i => (a i : ℝ))) = 0 := by
  have hp : IsPrimitiveRoot (gridRoot q) q := Complex.isPrimitiveRoot_exp q hq.ne'
  rw [cyclotomic_eq_minpoly_rat hp hq,minpoly.dvd_iff,NDS_gridMask_aeval q hq A l l' hl']

def gridCyclotomicPair {d : ℕ} (q : ℕ) (A L : Finset (GridIndex d)) : Prop :=
  0 < q ∧ (∀ a ∈ A, ∀ i, a i < q) ∧ (∀ l ∈ L, ∀ i, l i < q) ∧
  0 < A.card ∧ A.card = L.card ∧
  ∀ l ∈ L, ∀ l' ∈ L, l ≠ l' → cyclotomic q ℚ ∣ gridMask q A l l'

theorem NDS_gridPair_iff_cyclotomic {d : ℕ} (q : ℕ) (A L : Finset (GridIndex d)) :
    gridPair q A L ↔ gridCyclotomicPair q A L := by
  constructor
  · rintro ⟨hq,ha,hl,hcard,heq,h⟩
    exact ⟨hq,ha,hl,hcard,heq,fun l hL l' hL' hne =>
      (NDS_gridMask_zero_iff q hq A l l' (hl l' hL')).mpr (h l hL l' hL' hne)⟩
  · rintro ⟨hq,ha,hl,hcard,heq,h⟩
    exact ⟨hq,ha,hl,hcard,heq,fun l hL l' hL' hne =>
      (NDS_gridMask_zero_iff q hq A l l' (hl l' hL')).mp (h l hL l' hL' hne)⟩

#print axioms NDS_gridMask_aeval
#print axioms NDS_gridMask_zero_iff
#print axioms NDS_gridPair_iff_cyclotomic

end NowhereDenseSpectralNative
