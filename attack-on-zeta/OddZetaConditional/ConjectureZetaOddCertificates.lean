import OddZetaConditional.ConjectureZetaOdd

/-!
# Finite batches for the frozen odd-zeta arithmetic anchor

PREPARED_SOURCE: static inspection only; this module has not been executed.

Every finite check uses the fixed canonical Euler--Hankel roots. A batch
contains one pair of natural indices for each of the first M odd weights.
The diagonal batch condition is exactly equivalent to CONJECTURE_ZETA_ODD;
its proof needs no positivity or analytic provider.

The separate denominator-exclusion statements use the explicit structural
providers. One finite batch excludes only the specified denominator range.
No arithmetic admission, research axiom, or omitted proof is introduced.
-/

set_option autoImplicit false

namespace AttackOnZeta.ConjectureZetaOddCertificates

open UniformAdjacentAdmission UniformAdjacentSaturation

/-- Lowering a natural denominator budget preserves the finite check.
This remains true for a negative cost, so no structural premise is needed. -/
theorem adjacentCheck_mono_budget
    (r : ℕ → ℕ → ℚ) (b B J n : ℕ) (hbB : b ≤ B)
    (h : AdjacentCheck r B J n) : AdjacentCheck r b J n := by
  rw [adjacentCheck_iff_cost] at h ⊢
  have hbBq : (b : ℚ) ≤ (B : ℚ) := by exact_mod_cast hbB
  by_cases hcost : 0 ≤ cost r J n
  · exact (mul_le_mul_of_nonneg_right hbBq hcost).trans_lt h
  · have hcost' : cost r J n ≤ 0 := (lt_of_not_ge hcost).le
    have hnonpos : (b : ℚ) * cost r J n ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hcost'
    exact hnonpos.trans_lt (by norm_num)

/-- One finite certificate for each of the first M odd weights, all at
the same denominator budget B. The last root index is a degree index. -/
def BatchCheck (M B : ℕ) (J n : Fin M → ℕ) : Prop :=
  ∀ i : Fin M,
    AdjacentCheck (OddZetaEulerHankel.hankelRoot (i.val + 1))
      B (J i) (n i)

instance (M B : ℕ) (J n : Fin M → ℕ) :
    Decidable (BatchCheck M B J n) := by
  unfold BatchCheck
  infer_instance

theorem batchCheck_mono_budget
    (M b B : ℕ) (J n : Fin M → ℕ) (hbB : b ≤ B)
    (h : BatchCheck M B J n) : BatchCheck M b J n := by
  intro i
  exact adjacentCheck_mono_budget
    (OddZetaEulerHankel.hankelRoot (i.val + 1))
    b B (J i) (n i) hbB (h i)

/-- At stage N, certify the first N odd weights through denominator N. -/
def DiagonalCertificates : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ J n : Fin N → ℕ, BatchCheck N N J n

theorem diagonalCertificates_of_conjecture
    (h : CONJECTURE_ZETA_ODD) : DiagonalCertificates := by
  classical
  intro N hN
  have hlocal : ∀ i : Fin N, ∃ J n : ℕ,
      AdjacentCheck (OddZetaEulerHankel.hankelRoot (i.val + 1)) N J n := by
    intro i
    exact h (i.val + 1) (by omega) N hN
  choose J n hchecks using hlocal
  exact ⟨J, n, hchecks⟩

theorem conjecture_of_diagonalCertificates
    (h : DiagonalCertificates) : CONJECTURE_ZETA_ODD := by
  intro k hk B hB
  let N : ℕ := max k B
  have hkN : k ≤ N := le_max_left k B
  have hBN : B ≤ N := le_max_right k B
  have hN : 1 ≤ N := hk.trans hkN
  obtain ⟨J, n, hbatch⟩ := h N hN
  let i : Fin N := ⟨k - 1, by omega⟩
  have hi : i.val + 1 = k := by
    dsimp [i]
    omega
  have hcheck :
      AdjacentCheck (OddZetaEulerHankel.hankelRoot k) N (J i) (n i) := by
    simpa only [hi] using hbatch i
  exact ⟨J i, n i, adjacentCheck_mono_budget
    (OddZetaEulerHankel.hankelRoot k) B N (J i) (n i) hBN hcheck⟩

/-- Exact finite-batch characterization of the fixed canonical anchor. -/
theorem CONJECTURE_ZETA_ODD_IFF_DIAGONAL_CERTIFICATES :
    CONJECTURE_ZETA_ODD ↔ DiagonalCertificates :=
  ⟨diagonalCertificates_of_conjecture, conjecture_of_diagonalCertificates⟩

/-- A finite adjacent check excludes each proposed rational whose reduced
denominator is within the checked budget. -/
theorem ne_rational_of_adjacentCheck
    (alpha : ℝ) (r : ℕ → ℕ → ℚ)
    (hpos : PositiveErrors alpha r) (hhalf : HalfContraction alpha r)
    (B J n : ℕ) (hc : AdjacentCheck r B J n)
    (q : ℚ) (hq : q.den ≤ B) : alpha ≠ (q : ℝ) := by
  have hb := adjacent_next_error_bounds alpha r hpos hhalf J n
  have hgap : (0 : ℝ) ≤ (adjacentGap r J n : ℝ) :=
    (hb.1.trans_le hb.2).le
  have hqR : (q.den : ℝ) ≤ (B : ℝ) := by exact_mod_cast hq
  have hden : (0 : ℝ) ≤ ((r (J + 1) n).den : ℝ) := by positivity
  have hfactor := mul_le_mul_of_nonneg_right hqR hden
  have hsmall :
      (q.den : ℝ) * ((r (J + 1) n).den : ℝ) *
        (adjacentGap r J n : ℝ) < 1 :=
    (mul_le_mul_of_nonneg_right hfactor hgap).trans_lt
      ((adjacentCheck_iff_real r B J n).mp hc)
  exact PositiveRationalApproximation.ne_rational_of_positive_gap_budget
    alpha q (r (J + 1) n) (adjacentGap r J n : ℝ) hb.1 hb.2 hsmall

/-- Every checked member of a canonical finite batch excludes all rational
targets up to its common denominator budget. The analytic providers are
explicit and remain outside the arithmetic anchor. -/
theorem batch_excludes_bounded_denominators
    (S : ConjectureZetaOdd.StructuralProviders)
    (M B : ℕ) (J n : Fin M → ℕ) (h : BatchCheck M B J n) :
    ∀ i : Fin M, ∀ q : ℚ, q.den ≤ B →
      oddZeta (i.val + 1) ≠ (q : ℝ) := by
  intro i q hq
  have hk : 1 ≤ i.val + 1 := by omega
  exact ne_rational_of_adjacentCheck
    (oddZeta (i.val + 1)) (OddZetaEulerHankel.hankelRoot (i.val + 1))
    (S.positiveErrors (i.val + 1) hk) (S.halfContraction (i.val + 1) hk)
    B (J i) (n i) (h i) q hq

end AttackOnZeta.ConjectureZetaOddCertificates
