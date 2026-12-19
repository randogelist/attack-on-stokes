import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Ring

/-!
# Reciprocal odd samples as moments

The finite binomial transform uses only absolutely convergent L-series.
The growth estimates for the resulting sequence are a separate question.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

def delta (f : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (-1 : ℂ) ^ j * f j

def node (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 1) ^ 2

def atom (g : ℕ → ℂ) (n : ℕ) : ℂ := g (n + 1) / ((n : ℂ) + 1) ^ 3

private theorem shifted_term (g : ℕ → ℂ) (n j : ℕ) :
    LSeries.term g (3 + 2 * (j : ℂ)) (n + 1) =
      atom g n * (1 / ((n : ℂ) + 1) ^ 2) ^ j := by
  have he : (3 : ℂ) + 2 * (j : ℂ) = ((3 + 2 * j : ℕ) : ℂ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), he, Complex.cpow_natCast,
    Nat.cast_add, Nat.cast_one, pow_add, pow_mul, atom, one_div_pow,
    ← mul_div_assoc, mul_one, div_div]

/-- Take the binomial transform in the sample index before reading
the moments of the fixed weights g(n)/n³ on the sites 1−1/n². -/
theorem delta_moment {g f : ℕ → ℂ}
    (h : ∀ j : ℕ, LSeriesHasSum g (3 + 2 * (j : ℂ)) (f j)) (k : ℕ) :
    HasSum (fun n => atom g n * (node n : ℂ) ^ k) (delta f k) := by
  have hs (j : ℕ) :
      HasSum (fun n : ℕ => atom g n * (1 / ((n : ℂ) + 1) ^ 2) ^ j) (f j) := by
    have hj := h j
    unfold LSeriesHasSum at hj
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, LSeries.term_zero, sub_zero] at hj
    exact hj.congr_fun fun n => (shifted_term g n j).symm
  let c (j : ℕ) := (k.choose j : ℂ) * (-1 : ℂ) ^ j
  have ht := hasSum_sum (s := Finset.range (k + 1))
    (f := fun j n : ℕ => c j * (atom g n * (1 / ((n : ℂ) + 1) ^ 2) ^ j))
    (a := fun j => c j * f j) (fun j _ => (hs j).mul_left (c j))
  refine ht.congr_fun ?_
  intro n
  rw [node, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
    sub_eq_neg_add, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [neg_pow, one_pow]
  unfold c
  ring

open scoped LSeries.notation ArithmeticFunction.Moebius

/-- One sequence of coefficients works throughout the half-plane of
absolute convergence of the reciprocal zeta function. -/
theorem zeta_reciprocal :
    ∃ g : ℕ → ℂ, ∀ s : ℂ, 1 < s.re → LSeriesHasSum g s (riemannZeta s)⁻¹ := by
  refine ⟨↗μ, ?_⟩
  intro s hs
  refine LSeriesHasSum_iff.mpr ⟨ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs, ?_⟩
  rw [← LSeries_one_eq_riemannZeta hs]
  exact (inv_eq_of_mul_eq_one_right (LSeries_one_mul_Lseries_moebius hs)).symm

/-- The twisted Möbius sequence works for any nonzero modulus. -/
theorem dirichlet_reciprocal {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    ∃ g : ℕ → ℂ, ∀ s : ℂ, 1 < s.re → LSeriesHasSum g s (χ.LFunction s)⁻¹ := by
  refine ⟨↗χ * ↗μ, ?_⟩
  intro s hs
  refine LSeriesHasSum_iff.mpr ⟨χ.LSeriesSummable_mul
    (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs), ?_⟩
  rw [χ.LFunction_eq_LSeries hs]
  exact (inv_eq_of_mul_eq_one_right
    (DirichletCharacter.LSeries.mul_mu_eq_one χ hs)).symm

#print axioms delta_moment
#print axioms zeta_reciprocal
#print axioms dirichlet_reciprocal

end Secondgen.Admission.OddURH

end
