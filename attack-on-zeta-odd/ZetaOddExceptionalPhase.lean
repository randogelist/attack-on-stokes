import ZetaOddConditional
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Positivity

/-!
# GRH/AHVRPNT exceptional-phase exclusion for zeta(7)

This is the conditional receiver for the determinant-generated numerator.
GRH mean-square estimates and determinant phase-alignment groundwork are
explicit providers; the new numerator nonconcentration admission is OPEN.
The finite exceptional-set estimate and the irrationality contradiction
are proved below. No global axiom, sorry, or claim of unconditional zeta(7)
irrationality is introduced.

See GRH-Exceptional-Phase-B-Tier.txt for the mathematical providers.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace ZetaOdd.ExceptionalPhase

def modulus (m : ℕ) : ℕ := (ZetaOdd.phase m).den

/-- The actual reduced numerator, represented in the interval [0,q). -/
def selectedNumerator (m : ℕ) : ℕ :=
  ((ZetaOdd.phase m).num % Int.ofNat (modulus m)).toNat

def cutoff (m : ℕ) : ℕ := ((2 : ℕ) ^ m) ^ 11

theorem cutoff_pos (m : ℕ) : 0 < cutoff m := by
  unfold cutoff
  positivity

def residuePhase (q a k : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    ((a : ℂ) / (q : ℂ)) * (k : ℂ))

def residueCorrection (q : ℕ) : ℂ :=
  (ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)

def primeMass (X : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (X + 1), ArithmeticFunction.vonMangoldt k

def residuePrimeSum (q a X : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (X + 1),
    (ArithmeticFunction.vonMangoldt k : ℂ) * residuePhase q a k

def residuePrimeError (q a X : ℕ) : ℂ :=
  residuePrimeSum q a X - residueCorrection q * (X : ℂ)

def normalizedMagnitude (q X a : ℕ) : ℝ :=
  ‖residuePrimeError q a X‖ / (X : ℝ)

def unitResidues (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (fun a => q.Coprime a)

theorem unitResidues_card (q : ℕ) :
    (unitResidues q).card = Nat.totient q := rfl

def exceptionalSet (q X : ℕ) : Finset ℕ := by
  classical
  exact (unitResidues q).filter (fun a => (1 / 2 : ℝ) ≤ normalizedMagnitude q X a)

def residueMeanSquare (q X : ℕ) : ℝ :=
  (∑ a ∈ unitResidues q, normalizedMagnitude q X a ^ 2) / (Nat.totient q : ℝ)

def exceptionalDensity (q X : ℕ) : ℝ :=
  ((exceptionalSet q X).card : ℝ) / (Nat.totient q : ℝ)

theorem mem_exceptionalSet (q X a : ℕ) :
    a ∈ exceptionalSet q X ↔
      a ∈ unitResidues q ∧ (1 / 2 : ℝ) ≤ normalizedMagnitude q X a := by
  classical
  unfold exceptionalSet
  exact Finset.mem_filter

/-- Exact finite Markov inequality, without any analytic hypothesis. -/
theorem exceptional_count_le_four_sum (q X : ℕ) :
    ((exceptionalSet q X).card : ℝ) ≤
      4 * ∑ a ∈ unitResidues q, normalizedMagnitude q X a ^ 2 := by
  classical
  have hsub : exceptionalSet q X ⊆ unitResidues q := by
    intro a ha
    exact ((mem_exceptionalSet q X a).mp ha).1
  have hcell : ∀ a ∈ exceptionalSet q X,
      (1 / 4 : ℝ) ≤ normalizedMagnitude q X a ^ 2 := by
    intro a ha
    have hh := ((mem_exceptionalSet q X a).mp ha).2
    nlinarith [sq_nonneg (normalizedMagnitude q X a - 1 / 2)]
  calc
    ((exceptionalSet q X).card : ℝ) =
        4 * ∑ _a ∈ exceptionalSet q X, (1 / 4 : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ 4 * ∑ a ∈ exceptionalSet q X, normalizedMagnitude q X a ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell) (by norm_num)
    _ ≤ 4 * ∑ a ∈ unitResidues q, normalizedMagnitude q X a ^ 2 :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun a _ _ => sq_nonneg (normalizedMagnitude q X a))) (by norm_num)

theorem exceptionalDensity_le_four_meanSquare (q X : ℕ) :
    exceptionalDensity q X ≤ 4 * residueMeanSquare q X := by
  unfold exceptionalDensity residueMeanSquare
  calc
    _ ≤ (4 * ∑ a ∈ unitResidues q, normalizedMagnitude q X a ^ 2) /
        (Nat.totient q : ℝ) :=
      div_le_div_of_nonneg_right (exceptional_count_le_four_sum q X) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- (m+1)/2^(9m), the determinant specialization of n^(-9) log n.
The harmless +1 also allows the initial index. -/
def envelope (m : ℕ) : ℝ := ((m : ℝ) + 1) / (512 : ℝ) ^ m

/-- B-Tier consequence of GRH characterwise bounds, additive Parseval
and the determinant denominator height bound. Not a proved GRH theorem
in this initial receiver. See the accompanying text. -/
def GRHSpecializedMeanSquare : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
    residueMeanSquare (modulus m) (cutoff m) ≤ C * envelope m

theorem GRH_AHVRPNT_EXCEPTIONAL_DENSITY
    (H : GRHSpecializedMeanSquare) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      exceptionalDensity (modulus m) (cutoff m) ≤ C * envelope m := by
  obtain ⟨C, hC, h⟩ := H
  refine ⟨4 * C, by positivity, ?_⟩
  intro m
  calc
    _ ≤ 4 * residueMeanSquare (modulus m) (cutoff m) :=
      exceptionalDensity_le_four_meanSquare _ _
    _ ≤ 4 * (C * envelope m) :=
      mul_le_mul_of_nonneg_left (h m) (by norm_num)
    _ = _ := by ring

private theorem dyadic_denominator_ge_square (m : ℕ) :
    ((m : ℝ) + 1) ^ 2 ≤ (512 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    simp only [Nat.cast_succ]
    calc
      ((m : ℝ) + 1 + 1) ^ 2 ≤ 512 * ((m : ℝ) + 1) ^ 2 := by
        nlinarith [sq_nonneg (m : ℝ)]
      _ ≤ 512 * (512 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (512 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring

theorem envelope_le_inverse (m : ℕ) :
    envelope m ≤ 1 / ((m : ℝ) + 1) := by
  unfold envelope
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  simpa only [one_mul, pow_two] using dyadic_denominator_ge_square m

/-- These are the exact elementary/arithmetic providers for eventual
rational phase alignment: reduction modulo the rational denominator,
PNT mass, small phase displacement, and vanishing principal correction.
Their derivations are given on paper; no irrationality conclusion is
among the fields. -/
structure CoherenceProviders : Prop where
  selected_unit : ∀ m : ℕ, selectedNumerator m ∈ unitResidues (modulus m)
  selected_readout : ∀ m k : ℕ,
    residuePhase (modulus m) (selectedNumerator m) k = ZetaOdd.additivePhase m k
  prime_mass : ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    (7 / 8 : ℝ) * (cutoff m : ℝ) ≤ primeMass (cutoff m)
  rational_alignment : ∀ r : ℚ, ZetaOdd.zetaSeven = (r : ℝ) →
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ k ∈ Finset.range (cutoff m + 1),
      (3 / 4 : ℝ) ≤ (ZetaOdd.additivePhase m k).re
  rational_centering : ∀ r : ℚ, ZetaOdd.zetaSeven = (r : ℝ) →
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (residueCorrection (modulus m)).re ≤ (1 / 8 : ℝ)

/-- The positive prime weights preserve phase coherence. -/
theorem rationality_eventually_exceptional (P : CoherenceProviders)
    (r : ℚ) (hr : ZetaOdd.zetaSeven = (r : ℝ)) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      selectedNumerator m ∈ exceptionalSet (modulus m) (cutoff m) := by
  obtain ⟨N₀, hmass⟩ := P.prime_mass
  obtain ⟨N₁, halign⟩ := P.rational_alignment r hr
  obtain ⟨N₂, hcenter⟩ := P.rational_centering r hr
  refine ⟨max N₀ (max N₁ N₂), ?_⟩
  intro m hm
  have h₀ : N₀ ≤ m := (le_max_left _ _).trans hm
  have h₁ : N₁ ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have h₂ : N₂ ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  have hX : 0 < (cutoff m : ℝ) := by exact_mod_cast cutoff_pos m
  have hsum : (3 / 4 : ℝ) * primeMass (cutoff m) ≤
      (residuePrimeSum (modulus m) (selectedNumerator m) (cutoff m)).re := by
    unfold primeMass residuePrimeSum
    rw [Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      P.selected_readout m k]
    calc
      (3 / 4 : ℝ) * ArithmeticFunction.vonMangoldt k =
          ArithmeticFunction.vonMangoldt k * (3 / 4 : ℝ) := by ring
      _ ≤ ArithmeticFunction.vonMangoldt k * (ZetaOdd.additivePhase m k).re :=
        mul_le_mul_of_nonneg_left (halign m h₁ k hk) ArithmeticFunction.vonMangoldt_nonneg
  have hc : (residueCorrection (modulus m)).re * (cutoff m : ℝ) ≤
      (1 / 8 : ℝ) * (cutoff m : ℝ) :=
    mul_le_mul_of_nonneg_right (hcenter m h₂) hX.le
  have hreal :
      (1 / 2 : ℝ) * (cutoff m : ℝ) ≤
        (residuePrimeError (modulus m) (selectedNumerator m) (cutoff m)).re := by
    simp only [residuePrimeError, Complex.sub_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, mul_zero, sub_zero]
    linarith [hmass m h₀, hsum, hc, hX.le]
  apply (mem_exceptionalSet _ _ _).2
  refine ⟨P.selected_unit m, ?_⟩
  unfold normalizedMagnitude
  exact (le_div_iff₀ hX).2 (hreal.trans (Complex.re_le_norm _))

/-- The minimal open determinant-specific admission from the B-Tier route. -/
def CofinalExceptionalExclusion : Prop :=
  ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
    selectedNumerator m ∉ exceptionalSet (modulus m) (cutoff m)

/-- A sufficient mixed AHVRPNT input: the actual Gauss direction is
cofinally dominated by a fixed multiple of the unit-residue mean square.
It is not a consequence of GRH sparsity alone. -/
def CofinalMeanSquareDominance : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
    normalizedMagnitude (modulus m) (cutoff m) (selectedNumerator m) ^ 2 ≤
      K * residueMeanSquare (modulus m) (cutoff m)

theorem cofinalExclusion_of_GRH_meanSquare
    (H : GRHSpecializedMeanSquare) (D : CofinalMeanSquareDominance) :
    CofinalExceptionalExclusion := by
  obtain ⟨C, hC, hmean⟩ := H
  obtain ⟨K, hK, hdom⟩ := D
  intro N
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * (K * C))
  obtain ⟨m, hm, hselected⟩ := hdom (max N N₀)
  have hN : N ≤ m := (le_max_left _ _).trans hm
  have hN₀m : N₀ ≤ m := (le_max_right _ _).trans hm
  have hcast : (N₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hN₀m
  have hpos : 0 < (m : ℝ) + 1 := by positivity
  have hsmall : (K * C) / ((m : ℝ) + 1) < (1 / 4 : ℝ) := by
    apply (div_lt_iff₀ hpos).2
    linarith
  have hsquare :
      normalizedMagnitude (modulus m) (cutoff m) (selectedNumerator m) ^ 2 <
        (1 / 4 : ℝ) := by
    calc
      _ ≤ K * residueMeanSquare (modulus m) (cutoff m) := hselected
      _ ≤ K * (C * envelope m) := mul_le_mul_of_nonneg_left (hmean m) hK
      _ = (K * C) * envelope m := by ring
      _ ≤ (K * C) * (1 / ((m : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (envelope_le_inverse m) (mul_nonneg hK hC)
      _ = (K * C) / ((m : ℝ) + 1) := by ring
      _ < _ := hsmall
  refine ⟨m, hN, ?_⟩
  intro hex
  have hx := ((mem_exceptionalSet _ _ _).mp hex).2
  nlinarith [sq_nonneg (normalizedMagnitude (modulus m) (cutoff m) (selectedNumerator m) - 1 / 2)]

/-- Minimal conditional receiver: ordinary PNT/determinant groundwork
plus actual cofinal exclusion implies irrationality. -/
theorem ZETA7_IRRATIONAL_OF_COFINAL_EXCEPTIONAL_EXCLUSION
    (P : CoherenceProviders) (E : CofinalExceptionalExclusion) :
    Irrational ZetaOdd.zetaSeven := by
  classical
  by_contra hirr
  obtain ⟨r, hr⟩ := exists_rat_of_not_irrational hirr
  obtain ⟨N, hN⟩ := rationality_eventually_exceptional P r hr
  obtain ⟨m, hm, hnot⟩ := E N
  exact hnot (hN m hm)

/-- Main Soft-A receiver: GRH's specialized collective mean square
is genuinely used with the explicit new cofinal domination admission. -/
theorem GRH_AHVRPNT_ZETA7_EXCEPTIONAL_PHASE_EXCLUSION
    (P : CoherenceProviders) (H : GRHSpecializedMeanSquare)
    (D : CofinalMeanSquareDominance) :
    Irrational ZetaOdd.zetaSeven :=
  ZETA7_IRRATIONAL_OF_COFINAL_EXCEPTIONAL_EXCLUSION P
    (cofinalExclusion_of_GRH_meanSquare H D)

end ZetaOdd.ExceptionalPhase
