import OddZetaConditional.Spines.Zeta7ToyLeadingValuation

/-!
# Pole-side arithmetic of the fixed-q = 13 toy

This module computes the valuation of the actual product
`∏ c ≠ b, (toyPole c)^2 - (toyPole b)^2` occurring in the derivative
at the pole `-(toyPole b)^2`. Its valuation is 25, except at the pole
169 where it is 24. The proof evaluates only small factors and finite
valuation sums; it does not expand the large derivative product.

The numerator value used below is `(toyGap b)^78`, the positive value
of `(t + 169)^78` at this pole. The polynomial-derivative and moment
identifications with other modules are separate transport steps.

PREPARED_SOURCE: no native elaboration result is attached to this file.
-/

set_option autoImplicit false

namespace AttackOnZeta.Zeta7ToyPoleValuation

open scoped BigOperators
open Zeta7ToyLeadingValuation

private instance thirteenPrime : Fact (Nat.Prime 13) := ⟨by norm_num⟩

def toyPoleSquareDifference (b c : Fin 13) : ℤ :=
  (toyPole c : ℤ) ^ 2 - (toyPole b : ℤ) ^ 2

/-- The product in the derivative formula at `-(toyPole b)^2`. -/
def toyDerivativeProduct (b : Fin 13) : ℤ :=
  ∏ c ∈ Finset.univ.erase b, toyPoleSquareDifference b c

private lemma index_difference_not_dvd (b c : Fin 13) (hcb : c ≠ b) :
    ¬ (13 : ℤ) ∣ ((c.val + 2 : ℕ) : ℤ) - ((b.val + 2 : ℕ) : ℤ) := by
  intro hdiv
  obtain ⟨k, hk⟩ := hdiv
  have hb := b.isLt
  have hc := c.isLt
  have hne : c.val ≠ b.val := by
    intro heq
    exact hcb (Fin.ext heq)
  omega

private lemma index_difference_ne_zero (b c : Fin 13) (hcb : c ≠ b) :
    ((c.val + 2 : ℕ) : ℤ) - ((b.val + 2 : ℕ) : ℤ) ≠ 0 := by
  intro hz
  apply index_difference_not_dvd b c hcb
  rw [hz]
  exact dvd_zero _

private lemma index_sum_ne_zero (b c : Fin 13) :
    ((c.val + 2 : ℕ) : ℤ) + ((b.val + 2 : ℕ) : ℤ) ≠ 0 := by
  positivity

theorem toyPoleSquareDifference_factor (b c : Fin 13) :
    toyPoleSquareDifference b c =
      (13 : ℤ) ^ 2 *
        (((c.val + 2 : ℕ) : ℤ) - ((b.val + 2 : ℕ) : ℤ)) *
        (((c.val + 2 : ℕ) : ℤ) + ((b.val + 2 : ℕ) : ℤ)) := by
  unfold toyPoleSquareDifference toyPole
  push_cast
  ring

theorem toyPoleSquareDifference_ne_zero (b c : Fin 13) (hcb : c ≠ b) :
    toyPoleSquareDifference b c ≠ 0 := by
  rw [toyPoleSquareDifference_factor]
  exact mul_ne_zero
    (mul_ne_zero (by norm_num) (index_difference_ne_zero b c hcb))
    (index_sum_ne_zero b c)

private lemma valuation_small_sum (n : ℕ) (hn4 : 4 ≤ n) (hn28 : n ≤ 28) :
    padicValNat 13 n = if n = 13 ∨ n = 26 then 1 else 0 := by
  by_cases h13 : n = 13
  · rw [if_pos (Or.inl h13), h13, padicValNat_self]
  · by_cases h26 : n = 26
    · rw [if_pos (Or.inr h26), h26]
      change padicValNat 13 (13 * 2) = 1
      rw [padicValNat.mul (by norm_num) (by norm_num), padicValNat_self,
        padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 13 ∣ 2)]
    · rw [if_neg (not_or.mpr ⟨h13, h26⟩)]
      apply padicValNat.eq_zero_of_not_dvd
      interval_cases n <;> norm_num at *

private lemma index_sum_valuation (b c : Fin 13) :
    padicValInt 13
        (((c.val + 2 : ℕ) : ℤ) + ((b.val + 2 : ℕ) : ℤ)) =
      if (c.val + 2) + (b.val + 2) = 13 ∨
          (c.val + 2) + (b.val + 2) = 26 then 1 else 0 := by
  rw [← Nat.cast_add, padicValInt.of_nat]
  apply valuation_small_sum
  · omega
  · have hb := b.isLt
    have hc := c.isLt
    omega

/-- A squared pole difference has valuation two, with one extra factor
when the two unscaled indices add to 13 or 26. -/
theorem toyPoleSquareDifference_valuation (b c : Fin 13) (hcb : c ≠ b) :
    padicValInt 13 (toyPoleSquareDifference b c) =
      2 + (if (c.val + 2) + (b.val + 2) = 13 ∨
          (c.val + 2) + (b.val + 2) = 26 then 1 else 0) := by
  have hpow : padicValInt 13 ((13 : ℤ) ^ 2) = 2 := by
    change padicValNat 13 (13 ^ 2) = 2
    exact padicValNat.prime_pow 2
  have hdiff : padicValInt 13
      (((c.val + 2 : ℕ) : ℤ) - ((b.val + 2 : ℕ) : ℤ)) = 0 :=
    padicValInt.eq_zero_of_not_dvd (index_difference_not_dvd b c hcb)
  rw [toyPoleSquareDifference_factor,
    padicValInt.mul
      (mul_ne_zero (by norm_num) (index_difference_ne_zero b c hcb))
      (index_sum_ne_zero b c),
    padicValInt.mul (by norm_num) (index_difference_ne_zero b c hcb),
    hpow, hdiff, index_sum_valuation]

private lemma val13_int_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValInt 13 (∏ i ∈ s, f i) = ∑ i ∈ s, padicValInt 13 (f i) := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty =>
      intro hf
      simp
  | @insert a s ha ih =>
      intro hf
      have ha0 : f a ≠ 0 := hf a (by simp)
      have hs0 : ∀ i ∈ s, f i ≠ 0 := by
        intro i hi
        exact hf i (Finset.mem_insert_of_mem hi)
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        padicValInt.mul ha0 (Finset.prod_ne_zero_iff.mpr hs0), ih hs0]

theorem toyDerivativeProduct_ne_zero (b : Fin 13) : toyDerivativeProduct b ≠ 0 := by
  unfold toyDerivativeProduct
  exact Finset.prod_ne_zero_iff.mpr fun c hc =>
    toyPoleSquareDifference_ne_zero b c (Finset.mem_erase.mp hc).1

/-- There is one extra collision partner, except at the unscaled index 13. -/
theorem toyDerivativeProduct_valuation (b : Fin 13) :
    padicValInt 13 (toyDerivativeProduct b) =
      if b.val + 2 = 13 then 24 else 25 := by
  unfold toyDerivativeProduct
  rw [val13_int_prod (Finset.univ.erase b) (toyPoleSquareDifference b)
    (fun c hc => toyPoleSquareDifference_ne_zero b c (Finset.mem_erase.mp hc).1)]
  have hsum :
      (∑ c ∈ Finset.univ.erase b, padicValInt 13 (toyPoleSquareDifference b c)) =
      ∑ c : Fin 13, if c = b then 0 else
        2 + (if (c.val + 2) + (b.val + 2) = 13 ∨
            (c.val + 2) + (b.val + 2) = 26 then 1 else 0) := by
    calc
      _ = ∑ c ∈ Finset.univ.erase b, if c = b then 0 else
          2 + (if (c.val + 2) + (b.val + 2) = 13 ∨
              (c.val + 2) + (b.val + 2) = 26 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro c hc
        have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
        rw [if_neg hcb, toyPoleSquareDifference_valuation b c hcb]
      _ = _ := Finset.sum_erase Finset.univ (by simp)
  rw [hsum]
  fin_cases b <;> decide

theorem toyDerivativeProduct_valuation_le (b : Fin 13) :
    padicValInt 13 (toyDerivativeProduct b) ≤ 25 := by
  rw [toyDerivativeProduct_valuation]
  split_ifs <;> norm_num

theorem toyDerivativeProduct_rational_valuation (b : Fin 13) :
    padicValRat 13 (toyDerivativeProduct b : ℚ) =
      if b.val + 2 = 13 then 24 else 25 := by
  rw [padicValRat.of_int, toyDerivativeProduct_valuation]
  split_ifs <;> norm_num

/-- The rational coefficient multiplying the pole moment in partial fractions. -/
def toyResidueScale (b : Fin 13) : ℚ :=
  (toyGap b : ℚ) ^ 78 / (toyDerivativeProduct b : ℚ)

theorem toyResidueScale_ne_zero (b : Fin 13) : toyResidueScale b ≠ 0 := by
  unfold toyResidueScale
  apply div_ne_zero
  · exact pow_ne_zero 78 (by exact_mod_cast (toyGap_pos b).ne')
  · exact_mod_cast toyDerivativeProduct_ne_zero b

/-- The numerator supplies at least 156 factors of 13 and the derivative
costs at most 25, leaving at least 131 before the pole moment. -/
theorem toyResidueScale_valuation_ge (b : Fin 13) :
    131 ≤ padicValRat 13 (toyResidueScale b) := by
  have hgap : (toyGap b : ℚ) ^ 78 ≠ 0 :=
    pow_ne_zero 78 (by exact_mod_cast (toyGap_pos b).ne')
  have hder : (toyDerivativeProduct b : ℚ) ≠ 0 := by
    exact_mod_cast toyDerivativeProduct_ne_zero b
  unfold toyResidueScale
  rw [padicValRat.div hgap hder, padicValRat.pow, padicValRat.of_nat,
    toyGap_valuation, toyDerivativeProduct_rational_valuation]
  split_ifs <;> norm_num

private lemma val13_add_lower (B : ℤ) (hB : B ≤ 0) (x y : ℚ)
    (hx : B ≤ padicValRat 13 x) (hy : B ≤ padicValRat 13 y) :
    B ≤ padicValRat 13 (x + y) := by
  by_cases hxy : x + y = 0
  · simpa only [hxy, padicValRat.zero] using hB
  · exact (le_min hx hy).trans (padicValRat.min_le_padicValRat_add hxy)

private lemma val13_sum_lower {ι : Type*} (B : ℤ) (hB : B ≤ 0)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, B ≤ padicValRat 13 (f i)) :
    B ≤ padicValRat 13 (∑ i ∈ s, f i) := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty =>
      intro hf
      simpa using hB
  | @insert a s ha ih =>
      intro hf
      rw [Finset.sum_insert ha]
      exact val13_add_lower B hB _ _ (hf a (by simp))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma val13_nat_le_two {n : ℕ} (hn0 : 0 < n) (hn182 : n ≤ 182) :
    padicValNat 13 n ≤ 2 := by
  by_contra hv
  have hdvd : 13 ^ 3 ∣ n :=
    (padicValNat_dvd_iff_le (p := 13) hn0.ne').2 (by omega)
  have hlarge := Nat.le_of_dvd hn0 hdvd
  norm_num at hlarge
  omega

def harmonicSeven (j : ℕ) : ℚ :=
  ∑ n ∈ Finset.range j, ((((n + 1 : ℕ) : ℚ) ^ 7)⁻¹)

/-- No denominator index up to 182 contains more than two factors 13. -/
theorem harmonicSeven_valuation_ge (j : ℕ) (hj : j ≤ 182) :
    -14 ≤ padicValRat 13 (harmonicSeven j) := by
  unfold harmonicSeven
  apply val13_sum_lower (-14) (by norm_num)
  intro n hn
  have hnj : n < j := Finset.mem_range.mp hn
  have hv : padicValNat 13 (n + 1) ≤ 2 :=
    val13_nat_le_two (n := n + 1) (by omega) (by omega)
  rw [padicValRat.inv, padicValRat.pow, padicValRat.of_nat]
  omega

theorem toyPole_le_182 (b : Fin 13) : toyPole b ≤ 182 := by
  unfold toyPole
  have hb := b.isLt
  omega

theorem toyPole_valuation_bounds (b : Fin 13) :
    1 ≤ padicValNat 13 (toyPole b) ∧ padicValNat 13 (toyPole b) ≤ 2 := by
  rw [toyPole_valuation]
  split_ifs <;> norm_num

/-- The constant coefficient of the actual pole moment
`j^6 (X-H_j^(7)) + 1/(2j) - 1/6`. -/
def toyPoleMomentConstant (b : Fin 13) : ℚ :=
  -((toyPole b : ℚ) ^ 6) * harmonicSeven (toyPole b) +
    ((2 : ℚ) * (toyPole b : ℚ))⁻¹ - (6 : ℚ)⁻¹

theorem toyPoleMomentConstant_valuation_ge (b : Fin 13) :
    -8 ≤ padicValRat 13 (toyPoleMomentConstant b) := by
  have hj : (toyPole b : ℚ) ≠ 0 := by
    exact_mod_cast (toyPole_pos b).ne'
  have hjlo : (1 : ℤ) ≤ (padicValNat 13 (toyPole b) : ℤ) := by
    exact_mod_cast (toyPole_valuation_bounds b).1
  have hjhi : (padicValNat 13 (toyPole b) : ℤ) ≤ (2 : ℤ) := by
    exact_mod_cast (toyPole_valuation_bounds b).2
  have hH := harmonicSeven_valuation_ge (toyPole b) (toyPole_le_182 b)
  have hmain : -8 ≤ padicValRat 13
      (-((toyPole b : ℚ) ^ 6) * harmonicSeven (toyPole b)) := by
    by_cases hzero : harmonicSeven (toyPole b) = 0
    · simp only [hzero, mul_zero, padicValRat.zero] <;> norm_num
    · rw [padicValRat.mul (neg_ne_zero.mpr (pow_ne_zero 6 hj)) hzero,
        padicValRat.neg, padicValRat.pow, padicValRat.of_nat]
      omega
  have htwo : padicValRat 13 (2 : ℚ) = 0 := by
    have hn : padicValNat 13 2 = 0 :=
      padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 13 ∣ 2)
    simpa only [hn, Nat.cast_ofNat, Nat.cast_zero] using
      (padicValRat.of_nat (p := 13) (n := 2))
  have hend : -2 ≤ padicValRat 13 (((2 : ℚ) * (toyPole b : ℚ))⁻¹) := by
    rw [padicValRat.inv, padicValRat.mul (by norm_num) hj,
      htwo, zero_add, padicValRat.of_nat]
    exact neg_le_neg hjhi
  have h6 : padicValRat 13 (6 : ℚ) = 0 := by
    have hn : padicValNat 13 6 = 0 :=
      padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 13 ∣ 6)
    simpa only [hn, Nat.cast_ofNat, Nat.cast_zero] using
      (padicValRat.of_nat (p := 13) (n := 6))
  have hsix : padicValRat 13 (-((6 : ℚ)⁻¹)) = 0 := by
    rw [padicValRat.neg, padicValRat.inv, h6]
  unfold toyPoleMomentConstant
  rw [sub_eq_add_neg]
  exact val13_add_lower (-8) (by norm_num) _ _
    (val13_add_lower (-8) (by norm_num) _ _ hmain (by omega)) (by rw [hsix]; norm_num)

/-- The constant coefficient of the pole term after multiplying by W/D'. -/
def toyResidueConstant (b : Fin 13) : ℚ :=
  toyResidueScale b * toyPoleMomentConstant b

/-- The coefficient of X in the pole term after multiplying by W/D'. -/
def toyResidueLinear (b : Fin 13) : ℚ :=
  toyResidueScale b * (toyPole b : ℚ) ^ 6

/-- Zero coefficients are stated separately because `padicValRat 13 0 = 0`. -/
theorem toyResidueConstant_zero_or_valuation_ge (b : Fin 13) :
    toyResidueConstant b = 0 ∨ 123 ≤ padicValRat 13 (toyResidueConstant b) := by
  by_cases hzero : toyPoleMomentConstant b = 0
  · left
    simp only [toyResidueConstant, hzero, mul_zero]
  · right
    unfold toyResidueConstant
    rw [padicValRat.mul (toyResidueScale_ne_zero b) hzero]
    have hscale := toyResidueScale_valuation_ge b
    have hpole := toyPoleMomentConstant_valuation_ge b
    omega

theorem toyResidueLinear_valuation_ge (b : Fin 13) :
    137 ≤ padicValRat 13 (toyResidueLinear b) := by
  have hj : (toyPole b : ℚ) ≠ 0 := by
    exact_mod_cast (toyPole_pos b).ne'
  unfold toyResidueLinear
  rw [padicValRat.mul (toyResidueScale_ne_zero b) (pow_ne_zero 6 hj),
    padicValRat.pow, padicValRat.of_nat]
  have hscale := toyResidueScale_valuation_ge b
  have hjlo : (1 : ℤ) ≤ (padicValNat 13 (toyPole b) : ℤ) := by
    exact_mod_cast (toyPole_valuation_bounds b).1
  omega

end AttackOnZeta.Zeta7ToyPoleValuation
