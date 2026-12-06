import AttackOnTPC.ConjecturalClosureCore
import AttackOnTPC.WeilShiftedCore
import Mathlib.Data.Rat.Cast.Order

set_option autoImplicit false

open scoped BigOperators
open AttackOnTPC.TraceReceiver
open AttackOnTPC.ShiftedHausdorff
open AttackOnTPC.WeilShifted

namespace AttackOnTPC.ConjecturalClosure

/-!
Finite-window sign certificates for the actual shifted Hausdorff moments.
With an exact readout, some positive finite margin in the fixed window
`(R,N]` is equivalent to an actual twin in that window. The coefficients
are rational after exact arithmetic identification, so each supplied
triple `(R,N,k)` has a decidable sign check.

A positive check certifies a bounded tail witness. Failure of finitely many
checks does not refute TPC: the exact negative criterion below contains an
infinite universal quantifier over all later cutoffs and all exponents.
No analytic provider or new research axiom is introduced here.
-/

theorem finiteMargin_nonpos_of_empty_window (A : ℕ → ℝ)
    (hA : ExactRatioReadout A) (R N k : ℕ)
    (hEmpty : ∀ n : ℕ, R < n → n ≤ N → ¬ TwinAt n) :
    finiteMargin A R N k ≤ 0 := by
  unfold finiteMargin
  apply Finset.sum_nonpos
  intro n hn
  by_cases h : n ≤ R
  · have hp := pow_le_pow_left₀ (edgeNode_bounds n).1 (edgeNode_mono h) k
    exact mul_nonpos_of_nonneg_of_nonpos (weight_bounds A hA n).1 (sub_nonpos.mpr hp)
  · have hnN : n ≤ N := by
      have hn' := Finset.mem_range.mp hn
      omega
    rw [weight_of_not_twin A hA (hEmpty n (lt_of_not_ge h) hnN), zero_mul]

/-- Beyond the threshold cutoff, every newly included term is nonnegative. -/
theorem finiteMargin_mono_cutoff (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    {R N M : ℕ} (hRN : R ≤ N) (hNM : N ≤ M) (k : ℕ) :
    finiteMargin A R N k ≤ finiteMargin A R M k := by
  unfold finiteMargin
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hNM))
  intro n _ hn
  have hNn : N < n := by
    have hn' : ¬ n < N + 1 := fun h => hn (Finset.mem_range.mpr h)
    omega
  have hRn : R ≤ n := hRN.trans hNn.le
  have hp := pow_le_pow_left₀ (edgeNode_bounds R).1 (edgeNode_mono hRn) k
  exact mul_nonneg (weight_bounds A hA n).1 (sub_nonneg.mpr hp)

/-- A fixed finite window has a positive signed moment iff it contains a tail twin. -/
theorem FINITE_MARGIN_IFF_TWIN_IN_WINDOW (A : ℕ → ℝ)
    (hA : ExactRatioReadout A) (R N : ℕ) (hR : 2 ≤ R) (hRN : R ≤ N) :
    (∃ k : ℕ, 1 ≤ k ∧ 0 < finiteMargin A R N k) ↔
      ∃ n : ℕ, R < n ∧ n ≤ N ∧ TwinAt n := by
  classical
  constructor
  · rintro ⟨k, _, hp⟩
    by_contra hnone
    have hEmpty : ∀ n : ℕ, R < n → n ≤ N → ¬ TwinAt n :=
      fun n hn hnN ht => hnone ⟨n, hn, hnN, ht⟩
    exact (not_lt_of_ge (finiteMargin_nonpos_of_empty_window A hA R N k hEmpty)) hp
  · rintro ⟨n, hn, hnN, ht⟩
    obtain ⟨k, hk, hp⟩ := twin_forces_finiteMargin A hA hR hn ht
    exact ⟨k, hk, hp.trans_le (finiteMargin_mono_cutoff A hA hn.le hnN k)⟩

/-- This decidability instance unfolds only the two literal natural primality predicates. -/
local instance twinAtDecidable (n : ℕ) : Decidable (TwinAt n) :=
  inferInstanceAs (Decidable (n.Prime ∧ (n + 2).Prime))

def rationalEdgeNode (n : ℕ) : ℚ :=
  1 - 1 / ((max n 2 : ℕ) : ℚ)

def rationalAtomWeight (n : ℕ) : ℚ :=
  if TwinAt n then (1 / 2 : ℚ) ^ n else 0

def rationalFiniteMargin (R N k : ℕ) : ℚ :=
  ∑ n ∈ Finset.range (N + 1), rationalAtomWeight n *
    (rationalEdgeNode n ^ k - rationalEdgeNode R ^ k)

theorem rationalEdgeNode_cast (n : ℕ) :
    (rationalEdgeNode n : ℝ) = edgeNode n := by
  simp [rationalEdgeNode, edgeNode]

theorem rationalAtomWeight_cast (A : ℕ → ℝ) (hA : ExactRatioReadout A) (n : ℕ) :
    (rationalAtomWeight n : ℝ) = atomWeight A n := by
  by_cases ht : TwinAt n
  · rw [rationalAtomWeight, if_pos ht, weight_of_twin A hA ht]
    change (Rat.castHom ℝ) ((1 / 2 : ℚ) ^ n) = (1 / 2 : ℝ) ^ n
    rw [map_pow]
    simp
  · rw [rationalAtomWeight, if_neg ht, Rat.cast_zero, weight_of_not_twin A hA ht]

/-- The rational expression is exactly the existing finite margin, for every exact readout. -/
theorem RATIONAL_FINITE_MARGIN_CAST (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (R N k : ℕ) :
    (rationalFiniteMargin R N k : ℝ) = finiteMargin A R N k := by
  unfold rationalFiniteMargin finiteMargin
  change (Rat.castHom ℝ) (∑ n ∈ Finset.range (N + 1), rationalAtomWeight n *
    (rationalEdgeNode n ^ k - rationalEdgeNode R ^ k)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [map_mul, map_sub, map_pow, map_pow]
  change (rationalAtomWeight n : ℝ) *
    ((rationalEdgeNode n : ℝ) ^ k - (rationalEdgeNode R : ℝ) ^ k) = _
  rw [rationalAtomWeight_cast A hA n, rationalEdgeNode_cast n, rationalEdgeNode_cast R]

theorem RATIONAL_FINITE_MARGIN_POS_IFF (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (R N k : ℕ) :
    0 < rationalFiniteMargin R N k ↔ 0 < finiteMargin A R N k := by
  rw [← RATIONAL_FINITE_MARGIN_CAST A hA R N k]
  exact (Rat.cast_pos (K := ℝ)).symm

def RationalMarginCertificate (R N k : ℕ) : Prop :=
  1 ≤ k ∧ 0 < rationalFiniteMargin R N k

instance rationalMarginCertificateDecidable (R N k : ℕ) :
    Decidable (RationalMarginCertificate R N k) :=
  inferInstanceAs (Decidable (1 ≤ k ∧ 0 < rationalFiniteMargin R N k))

/-- A computable finite check; no unbounded existence proposition is decided here. -/
def checkRationalMargin (R N k : ℕ) : Bool :=
  decide (RationalMarginCertificate R N k)

theorem CHECK_RATIONAL_MARGIN_IFF (R N k : ℕ) :
    checkRationalMargin R N k = true ↔ RationalMarginCertificate R N k := by
  simp [checkRationalMargin]

theorem RATIONAL_CERTIFICATE_IFF_TWIN_IN_WINDOW (R N : ℕ)
    (hR : 2 ≤ R) (hRN : R ≤ N) :
    (∃ k : ℕ, RationalMarginCertificate R N k) ↔
      ∃ n : ℕ, R < n ∧ n ≤ N ∧ TwinAt n := by
  rw [← FINITE_MARGIN_IFF_TWIN_IN_WINDOW canonicalReadout canonicalReadout_exact R N hR hRN]
  constructor
  · rintro ⟨k, hk, hp⟩
    exact ⟨k, hk, (RATIONAL_FINITE_MARGIN_POS_IFF
      canonicalReadout canonicalReadout_exact R N k).mp hp⟩
  · rintro ⟨k, hk, hp⟩
    exact ⟨k, hk, (RATIONAL_FINITE_MARGIN_POS_IFF
      canonicalReadout canonicalReadout_exact R N k).mpr hp⟩

theorem CHECK_RATIONAL_MARGIN_SOUND (R N k : ℕ)
    (hR : 2 ≤ R) (hRN : R ≤ N) (hCheck : checkRationalMargin R N k = true) :
    ∃ n : ℕ, R < n ∧ n ≤ N ∧ TwinAt n :=
  (RATIONAL_CERTIFICATE_IFF_TWIN_IN_WINDOW R N hR hRN).mp
    ⟨k, (CHECK_RATIONAL_MARGIN_IFF R N k).mp hCheck⟩

def CofinalRationalMarginCertificates : Prop :=
  ∀ R : ℕ, 2 ≤ R → ∃ N k : ℕ, R ≤ N ∧ RationalMarginCertificate R N k

theorem COFINAL_RATIONAL_IFF_FINITE_MARGIN (A : ℕ → ℝ) (hA : ExactRatioReadout A) :
    CofinalRationalMarginCertificates ↔ CofinalFiniteMargin A := by
  constructor
  · intro h R hR
    obtain ⟨N, k, hRN, hk, hp⟩ := h R hR
    exact ⟨N, k, hRN, hk, (RATIONAL_FINITE_MARGIN_POS_IFF A hA R N k).mp hp⟩
  · intro h R hR
    obtain ⟨N, k, hRN, hk, hp⟩ := h R hR
    exact ⟨N, k, hRN, hk, (RATIONAL_FINITE_MARGIN_POS_IFF A hA R N k).mpr hp⟩

theorem TPC_IFF_COFINAL_RATIONAL_MARGIN_CERTIFICATES :
    TwinPrimeConjecture ↔ CofinalRationalMarginCertificates :=
  (TPC_IFF_COFINAL_FINITE_MARGIN canonicalReadout canonicalReadout_exact).trans
    (COFINAL_RATIONAL_IFF_FINITE_MARGIN canonicalReadout canonicalReadout_exact).symm

/-- Refutation needs one threshold blocking every later cutoff and every positive exponent. -/
theorem NOT_TPC_IFF_RATIONAL_BARRIER :
    ¬ TwinPrimeConjecture ↔ ∃ R : ℕ, 2 ≤ R ∧
      ∀ N k : ℕ, R ≤ N → 1 ≤ k → rationalFiniteMargin R N k ≤ 0 := by
  classical
  constructor
  · intro hNot
    by_contra hNoBarrier
    have hAll : CofinalRationalMarginCertificates := by
      intro R hR
      by_contra hNone
      apply hNoBarrier
      refine ⟨R, hR, ?_⟩
      intro N k hRN hk
      apply le_of_not_gt
      intro hp
      exact hNone ⟨N, k, hRN, hk, hp⟩
    exact hNot (TPC_IFF_COFINAL_RATIONAL_MARGIN_CERTIFICATES.mpr hAll)
  · rintro ⟨R, hR, hBarrier⟩ hTPC
    obtain ⟨N, k, hRN, hk, hp⟩ :=
      TPC_IFF_COFINAL_RATIONAL_MARGIN_CERTIFICATES.mp hTPC R hR
    exact (not_lt_of_ge (hBarrier N k hRN hk)) hp

/-- A bounded window with the twin 5,7 has a strictly positive rational margin. -/
theorem rationalFiniteMargin_three_five_one :
    rationalFiniteMargin 3 5 1 = (1 / 240 : ℚ) := by decide

/-- A finite negative margin does not assert anything about twins beyond that window. -/
theorem rationalFiniteMargin_five_ten_one :
    rationalFiniteMargin 5 10 1 = (-1 / 60 : ℚ) := by decide

/-!
Further on-paper bound, not a Lean theorem in this module:

For `2 ≤ R ≤ N`, the single exponent `K = R^2 * (N + 2)` suffices in the
finite-window equivalence. Suppose a twin `n` satisfies `R < n ≤ N`.
Write `q = edgeNode R`, `x = edgeNode n`, and `w = 2^(-n)`. Then

* `0 < x` and `0 ≤ q/x ≤ 1 - 1/R^2`;
* `w ≥ 2^(-N)` and the total finite atom weight is at most `2`;
* for `0 ≤ a < 1`, induction gives `(1-a)^m ≤ 1/(1+m*a)`;
* hence `(1-1/R^2)^(R^2) ≤ 1/2` and `(q/x)^K ≤ 2^(-(N+2))`.

Retaining the chosen atom in the positive moment and bounding the entire
negative threshold budget gives

  finiteMargin A R N K
    ≥ x^K * (2^(-N) - 2 * 2^(-(N+2)))
    = x^K * 2^(-(N+1)) > 0.

The converse is already covered by `finiteMargin_nonpos_of_empty_window`.
The exponent calculation is recorded for later formalization; none of the
theorems above depends on it or assumes its conclusion.
-/

end AttackOnTPC.ConjecturalClosure
