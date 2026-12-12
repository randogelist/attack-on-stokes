import KTheta6N.Spine.KTFamily
import KTheta6N.Spine.KTLedger

/-!
The canonical rational content is the minimum coefficient valuation.
This module proves the bridge for the actual compact family, without a
surrogate polynomial or a new normalization.  The zero-coefficient cases
are explicit because Mathlib assigns valuation zero to the rational zero.

Source prepared without executing Lean.  It requires the matching native
Lean compilation and axiom audit before it is treated as kernel evidence.
-/

namespace KTheta.Stage3.Content

open Polynomial
open scoped BigOperators

noncomputable section

/-- Every primitive integer polynomial has a coefficient prime to p. -/
theorem primitive_exists_unit_coeff (Q : Polynomial ℤ) (hQ : Q.IsPrimitive)
    (p : ℕ) [hp : Fact p.Prime] :
    ∃ i, Q.coeff i ≠ 0 ∧ padicValRat p (Q.coeff i : ℚ) = 0 := by
  classical
  have hex : ∃ i, ¬ (p : ℤ) ∣ Q.coeff i := by
    by_contra! h
    have hd : (p : ℤ) ∣ Q.content :=
      Polynomial.dvd_content_iff_C_dvd.mpr
        ((Polynomial.C_dvd_iff_dvd_coeff (p : ℤ) Q).mpr h)
    rw [hQ.content_eq_one] at hd
    have hd' : p ∣ 1 := by exact_mod_cast hd
    exact hp.out.ne_one (Nat.dvd_one.mp hd')
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, ?_, ?_⟩
  · intro hz
    apply hi
    rw [hz]
    exact dvd_zero _
  · rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hi]
    simp

theorem coeff_factor (f : Polynomial ℚ) (i : ℕ) :
    f.coeff i = Family.ratContent f * (Family.primitive f).coeff i := by
  have h := congrArg (fun g : Polynomial ℚ => g.coeff i) (Family.factor_primitive f)
  have hcast : Int.castRingHom ℚ = algebraMap ℤ ℚ := Subsingleton.elim _ _
  change f.coeff i = Family.ratContent f *
    (Int.castRingHom ℚ) ((Family.primitive f).coeff i)
  rw [hcast]
  simpa only [Polynomial.coeff_C_mul, Polynomial.coeff_map] using h

/-- Content valuation is attained by an actual nonzero coefficient. -/
theorem ratContent_depth_attained (f : Polynomial ℚ) (hf : f ≠ 0)
    (p : ℕ) [Fact p.Prime] :
    ∃ i, f.coeff i ≠ 0 ∧
      padicValRat p (f.coeff i) = padicValRat p (Family.ratContent f) := by
  obtain ⟨i, hi, hv⟩ := primitive_exists_unit_coeff
    (Family.primitive f) (Family.primitive_isPrimitive f) p
  have hc : Family.ratContent f ≠ 0 := (Family.ratContent_pos f hf).ne'
  have hiQ : ((Family.primitive f).coeff i : ℚ) ≠ 0 := by exact_mod_cast hi
  refine ⟨i, ?_, ?_⟩
  · rw [coeff_factor]
    exact mul_ne_zero hc hiQ
  · rw [coeff_factor, padicValRat.mul hc hiQ, hv, add_zero]

/-- Lower bounds on every nonzero coefficient are exactly lower bounds on
the rational content.  This includes negative integer valuation bounds. -/
theorem ratContent_depth_iff (f : Polynomial ℚ) (hf : f ≠ 0)
    (p : ℕ) [Fact p.Prime] (k : ℤ) :
    k ≤ padicValRat p (Family.ratContent f) ↔
      ∀ i, f.coeff i = 0 ∨ k ≤ padicValRat p (f.coeff i) := by
  constructor
  · intro hk i
    by_cases hi : f.coeff i = 0
    · exact Or.inl hi
    · right
      have hc : Family.ratContent f ≠ 0 := (Family.ratContent_pos f hf).ne'
      have hiQ : ((Family.primitive f).coeff i : ℚ) ≠ 0 := by
        intro hz
        apply hi
        rw [coeff_factor, hz, mul_zero]
      rw [coeff_factor, padicValRat.mul hc hiQ, padicValRat.of_int]
      exact hk.trans (le_add_of_nonneg_right (Int.natCast_nonneg _))
  · intro h
    obtain ⟨i, hi, hv⟩ := ratContent_depth_attained f hf p
    simpa only [hv] using (h i).resolve_left hi

theorem contentQ_depth_iff (n p : ℕ) [Fact p.Prime]
    (hn : Family.F n ≠ 0) (k : ℤ) :
    k ≤ padicValRat p (Family.contentQ n) ↔
      ∀ i, (Family.F n).coeff i = 0 ∨
        k ≤ padicValRat p ((Family.F n).coeff i) :=
  ratContent_depth_iff (Family.F n) hn p k

/-- The valuation agrees with the signed numerator/denominator exponent
used by the existing Ledger definitions, including at q=0. -/
theorem padicValRat_eq_factorization (q : ℚ) (p : ℕ) [hp : Fact p.Prime] :
    padicValRat p q = (q.num.natAbs.factorization p : ℤ) -
      (q.den.factorization p : ℤ) := by
  simp only [padicValRat_def, padicValInt,
    Nat.factorization_def _ hp.out]

theorem contentQ_signed_lower_of_coefficients (n p : ℕ) [Fact p.Prime]
    (hn : Family.F n ≠ 0) (k : ℤ)
    (hcoeff : ∀ i, (Family.F n).coeff i = 0 ∨
      k ≤ padicValRat p ((Family.F n).coeff i)) :
    (k : ℝ) ≤ ((Family.contentQ n).num.natAbs.factorization p : ℝ) -
      ((Family.contentQ n).den.factorization p : ℝ) := by
  have hv := (contentQ_depth_iff n p hn k).mpr hcoeff
  rw [padicValRat_eq_factorization] at hv
  exact_mod_cast hv

private theorem natBand_eq_sum_of_support (a : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (s : Finset ℕ)
    (hsP : ∀ p ∈ s, P p)
    (hcover : ∀ p ∈ a.factorization.support, P p → p ∈ s) :
    Ledger.natBand a P =
      ∑ p ∈ s, (a.factorization p : ℝ) * Real.log (p : ℝ) := by
  classical
  unfold Ledger.natBand
  apply Finset.sum_subset
  · intro p hp
    exact hcover p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  · intro p hp hnot
    have hz : a.factorization p = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr
        ⟨Finsupp.mem_support_iff.mpr hne, hsP p hp⟩)
    simp only [hz, Nat.cast_zero, zero_mul]

/-- A finite prime set covering both factorization supports gives the
exact signed Ledger band, with no denominator-only approximation. -/
theorem band_eq_sum_of_support (q : ℚ) (P : ℕ → Prop)
    [DecidablePred P] (s : Finset ℕ)
    (hsPrime : ∀ p ∈ s, p.Prime) (hsP : ∀ p ∈ s, P p)
    (hnum : ∀ p ∈ q.num.natAbs.factorization.support, P p → p ∈ s)
    (hden : ∀ p ∈ q.den.factorization.support, P p → p ∈ s) :
    Ledger.band q P =
      ∑ p ∈ s, (padicValRat p q : ℝ) * Real.log (p : ℝ) := by
  classical
  rw [Ledger.band, natBand_eq_sum_of_support _ P s hsP hnum,
    natBand_eq_sum_of_support _ P s hsP hden, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  letI : Fact p.Prime := ⟨hsPrime p hp⟩
  rw [padicValRat_eq_factorization]
  push_cast
  ring

/-- Coefficientwise local bounds yield a weighted content bound for any
finite prime band.  All support and band obligations are explicit. -/
theorem contentQ_band_lower_of_coefficients (n : ℕ) (hn : Family.F n ≠ 0)
    (P : ℕ → Prop) [DecidablePred P] (s : Finset ℕ) (k : ℕ → ℤ)
    (hsPrime : ∀ p ∈ s, p.Prime) (hsP : ∀ p ∈ s, P p)
    (hnum : ∀ p ∈ (Family.contentQ n).num.natAbs.factorization.support,
      P p → p ∈ s)
    (hden : ∀ p ∈ (Family.contentQ n).den.factorization.support,
      P p → p ∈ s)
    (hcoeff : ∀ p ∈ s, ∀ i, (Family.F n).coeff i = 0 ∨
      k p ≤ padicValRat p ((Family.F n).coeff i)) :
    (∑ p ∈ s, (k p : ℝ) * Real.log (p : ℝ)) ≤
      Ledger.band (Family.contentQ n) P := by
  rw [band_eq_sum_of_support _ P s hsPrime hsP hnum hden]
  apply Finset.sum_le_sum
  intro p hp
  letI : Fact p.Prime := ⟨hsPrime p hp⟩
  have hv := (contentQ_depth_iff n p hn (k p)).mpr (hcoeff p hp)
  apply mul_le_mul_of_nonneg_right (show (k p : ℝ) ≤
    (padicValRat p (Family.contentQ n) : ℝ) by exact_mod_cast hv)
  exact Real.log_nonneg (by exact_mod_cast (hsPrime p hp).one_lt.le)

end

end KTheta.Stage3.Content
