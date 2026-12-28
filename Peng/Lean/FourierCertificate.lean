import Fourier
import FourierTail

/-! Conditional certificate theorem for Peng 2.00069.

The remaining premise is exactly the compact positivity test in the
two real variables r and s. The diagonal, both amplitude tails, infinite
ratio tail, and positive definiteness are all proved here or in imports.
-/
noncomputable section
namespace Peng.Fourier
open Finset OMA.S_arxiv_2606_27606

theorem peng_200069_remainder (ok : CompactScalar)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0) :
    C N x ≤ (200069 / 100000) * (A N x * E3 N x - P rows N x -
      406/1000 * (∑ a ∈ Icc 1 N, (y x a)^3)) :=
  bound_remainder interp_valid diagonal_checked (tests_of_compact ok) N x hx cut

theorem peng_200069 (ok : CompactScalar)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0) :
    C N x ≤ (200069 / 100000) * A N x * E3 N x :=
  bound rows_pos interp_valid diagonal_checked (tests_of_compact ok) N x hx cut

theorem peng_two_of_remainder (ok : CompactScalar)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0)
    (res : 69/200069 * (A N x * E3 N x) ≤ P rows N x +
      406/1000 * (∑ a ∈ Icc 1 N, (y x a)^3)) :
    C N x ≤ 2 * A N x * E3 N x :=
  exact_of_remainder interp_valid diagonal_checked (tests_of_compact ok) N x hx cut res

end Peng.Fourier
