import OldroydBConcentration.Spine.RowT
import OldroydBConcentration.Spine.RowS
import OldroydBConcentration.Spine.Concentration

/-!
Quantitative concentration for Peng's cubic convolution problem (arXiv:2606.27606).
The statements use the three finite sums from the public problem. The
common-shift consequence follows from T alone, without importing a proof
of that consequence or assuming the unrestricted sharp inequality.
-/

namespace OldroydBConcentration
open Finset

/-- Two simultaneous bounds on the cubic convolution of every finite input. -/
theorem main (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0) :
    C N x ≤ (1986/1000) * A N x * E3 N x + (27/1000) * X N x 18 20 (19/20) ∧
    C N x ≤ (19998/10000) * A N x * E3 N x + (117/10000) * X N x 26 29 (97/100) :=
  ⟨concentration_T RowT.allocation RowT.bounds.1 RowT.bounds.2 N x hx cut,
   concentration_S RowS.allocation RowS.bounds.1 RowS.bounds.2 N x hx cut⟩

/-- Neither implication assumes that a violating sequence exists. -/
theorem concentration_required (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0) (bad : 2 * A N x * E3 N x < C N x) :
    (14/27) * A N x * E3 N x < X N x 18 20 (19/20) ∧
    (2/117) * A N x * E3 N x < X N x 26 29 (97/100) :=
  ⟨necessary_T N x (main N x hx cut).1 bad, necessary_S N x (main N x hx cut).2 bad⟩

/-- The sharp upper bound on the region covered by either test. -/
theorem sharp_of_low_concentration (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0)
    (small : X N x 18 20 (19/20) ≤ (14/27) * A N x * E3 N x ∨
      X N x 26 29 (97/100) ≤ (2/117) * A N x * E3 N x) :
    C N x ≤ 2 * A N x * E3 N x := by
  apply le_of_not_gt
  intro bad
  obtain ⟨ht, hs⟩ := concentration_required N x hx cut bad
  exact small.elim (not_le_of_gt ht) (not_le_of_gt hs)

/-- Specialization to the statement of R2.H2.R1.common_shift. -/
theorem common_shift (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : ∀ k, N < k → x k = 0) (bad : 2 * A N x * E3 N x < C N x) :
    let u := fun i : ℕ => (i:ℝ) * Real.sqrt i * x i
    ∃ n ∈ Icc 1 N, 0 < x n ∧ (19/20:ℝ) * E3 N x < (∑ i ∈ Icc 1 N, u i * u (i+n)) ∧
      ∃ i : ℕ, 1 ≤ i ∧ ∀ k : ℕ, k < 18 → 0 < x (i+k*n) := by
  exact common_shift_of_T N x hx hs (main N x hx hs).1 bad

end OldroydBConcentration
