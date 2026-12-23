import Mathlib

/-! C02. Polynomial roots modulo p, counted once each. The two product
identities hold even at bad primes. Interpreting these counts as field
coefficients requires a separate local theorem. -/
set_option autoImplicit false
noncomputable section
namespace FRONTIER10B.C02
open Finset

/-- Each residue class has one representative in [0,p). -/
def rootCount (f : Polynomial ℤ) (p : ℕ) : ℕ :=
  ((range p).filter (fun u : ℕ => f.eval (u : ℤ) % (p : ℤ) = 0)).card

def primesLT (n : ℕ) : Finset ℕ := (range n).filter Nat.Prime

theorem mem_primesLT {n p : ℕ} : p ∈ primesLT n ↔ p < n ∧ Nat.Prime p := by
  simp only [primesLT, mem_filter, mem_range]

def integrated (f : Polynomial ℤ) (n : ℕ) : ℕ :=
  ∏ p ∈ primesLT n, p ^ ((n-p) * rootCount f p)

def layer (f : Polynomial ℤ) (j : ℕ) : ℕ :=
  ∏ p ∈ primesLT (j+1), p ^ rootCount f p

def theta (f : Polynomial ℤ) (j : ℕ) : ℝ :=
  ∑ p ∈ primesLT (j+1), (rootCount f p : ℝ) * Real.log (p : ℝ)

theorem integrated_pos (f : Polynomial ℤ) (n : ℕ) : 0 < integrated f n :=
  Finset.prod_pos fun _ hp => pow_pos (mem_primesLT.mp hp).2.pos _

theorem layer_pos (f : Polynomial ℤ) (j : ℕ) : 0 < layer f j :=
  Finset.prod_pos fun _ hp => pow_pos (mem_primesLT.mp hp).2.pos _

/-- C_f(n+1) = C_f(n) times the complete layer through n. -/
theorem integrated_succ (f : Polynomial ℤ) (n : ℕ) :
    integrated f (n+1) = integrated f n * layer f n := by
  have sub : primesLT n ⊆ primesLT (n+1) := by
    intro p hp
    obtain ⟨hl, hq⟩ := mem_primesLT.mp hp
    exact mem_primesLT.mpr ⟨by omega, hq⟩
  have pad : integrated f n =
      ∏ p ∈ primesLT (n+1), p ^ ((n-p) * rootCount f p) := by
    unfold integrated
    apply Finset.prod_subset sub
    intro p hp hn
    obtain ⟨hl, hq⟩ := mem_primesLT.mp hp
    have hnp : n ≤ p := le_of_not_gt fun h => hn (mem_primesLT.mpr ⟨h, hq⟩)
    rw [Nat.sub_eq_zero_of_le hnp, zero_mul, pow_zero]
  rw [pad]
  unfold integrated layer
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have h := (mem_primesLT.mp hp).1
  rw [show n + 1 - p = n - p + 1 by omega, add_mul, one_mul, pow_add]

theorem quotient (f : Polynomial ℤ) (n : ℕ) :
    (integrated f (n+1) : ℚ) / (integrated f n : ℚ) =
      (∏ p ∈ primesLT (n+1), (p : ℚ) ^ rootCount f p) := by
  have h : (integrated f n : ℚ) ≠ 0 := by exact_mod_cast (integrated_pos f n).ne'
  apply (div_eq_iff h).mpr
  rw [integrated_succ, Nat.cast_mul, mul_comm (integrated f n : ℚ)]
  simp only [layer, Nat.cast_prod, Nat.cast_pow]

theorem log_layer (f : Polynomial ℤ) (j : ℕ) :
    Real.log (layer f j : ℝ) = theta f j := by
  have hn : ∀ p ∈ primesLT (j+1), (p : ℝ) ^ rootCount f p ≠ 0 := by
    intro p hp
    have h : 0 < (p : ℝ) := by exact_mod_cast (mem_primesLT.mp hp).2.pos
    exact (pow_pos h _).ne'
  simp only [layer, theta, Nat.cast_prod, Nat.cast_pow, Real.log_prod hn, Real.log_pow]

/-- The j=0 term is empty, so this is the sum from 1 through n-1. -/
theorem log_integrated (f : Polynomial ℤ) (n : ℕ) :
    Real.log (integrated f n : ℝ) = ∑ j ∈ range n, theta f j := by
  induction n with
  | zero => simp [integrated, primesLT]
  | succ n ih =>
    have h : (integrated f n : ℝ) ≠ 0 := by exact_mod_cast (integrated_pos f n).ne'
    have g : (layer f n : ℝ) ≠ 0 := by exact_mod_cast (layer_pos f n).ne'
    rw [integrated_succ, Nat.cast_mul, Real.log_mul h g, ih, log_layer, sum_range_succ]

theorem root_product (f : Polynomial ℤ) (n : ℕ) :
    integrated f (n+1) = integrated f n * layer f n ∧
    Real.log (integrated f n : ℝ) = ∑ j ∈ range n, theta f j :=
  ⟨integrated_succ f n, log_integrated f n⟩

end FRONTIER10B.C02
end
