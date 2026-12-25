import BUGEAUD_DURAND.PrimeGoodTail
import Frontdoor.PrefixGridEdge

/-! Prime-only transport of the existing verified Grid donor.
The selected hit law is restricted to prime denominators; no quantitative
prime occupancy premise is asserted here.


Native finite grid geometry for the actual ternary cylinders, using
Mathlib's digit uniqueness and FRONTDOOR's integer-span counting lemma.
Source-only prelean, no CI. -/
namespace BugeaudDurand.PrimeGrid

open Set MeasureTheory Filter
open scoped ENNReal BigOperators
open BugeaudDurand.Prefix BugeaudDurand.Cover BugeaudDurand.Seed
open BugeaudDurand.PrimeHitSeed BugeaudDurand.PrimePrefixLaw BugeaudDurand.PrimeGoodTail

open BugeaudDurand.PrimeHitSandwich

noncomputable section

def zeroExtended {n : ℕ} (a : Word n) (i : ℕ) : Fin 3 :=
  if hi : i < n then (if a ⟨i,hi⟩ then 2 else 0) else 0

theorem BD_zeroExtended_allowed {n : ℕ} (a : Word n) (i : ℕ) :
    zeroExtended a i ≠ 1 := by
  unfold zeroExtended
  split
  · split <;> decide
  · decide

theorem BD_zeroExtended_word {n : ℕ} (a : Word n) :
    wordOfDigits (zeroExtended a) n = a := by
  funext i
  unfold wordOfDigits zeroExtended
  rw [dif_pos i.isLt]
  cases a i <;> decide

theorem BD_zeroExtended_value {n : ℕ} (a : Word n) :
    Real.ofDigits (zeroExtended a) = cylinderAnchor a := by
  rw [Real.ofDigits_eq_sum_add_ofDigits (zeroExtended a) n,
    BD_digit_prefix_sum (zeroExtended a) (BD_zeroExtended_allowed a) n,
    BD_zeroExtended_word]
  have he : (fun i : ℕ => zeroExtended a (i+n)) = fun _ => (0 : Fin 3) := by
    funext i
    unfold zeroExtended
    rw [dif_neg (Nat.not_lt_of_ge (Nat.le_add_left n i))]
  rw [he]
  simp [Real.ofDigits,Real.ofDigitsTerm]

/-- Reuse actual Mathlib's uniqueness for ternary 0/2 digit streams. -/
theorem BD_ternaryNumerator_injective (n : ℕ) :
    Function.Injective (@ternaryNumerator n) := by
  intro a b hab
  have he : Real.ofDigits (zeroExtended a) = Real.ofDigits (zeroExtended b) := by
    rw [BD_zeroExtended_value,BD_zeroExtended_value]
    simp [cylinderAnchor,hab]
  have hu := ofDigits_zero_two_sequence_unique
    (BD_zeroExtended_allowed a) (BD_zeroExtended_allowed b) he
  rw [← BD_zeroExtended_word a, ← BD_zeroExtended_word b, hu]

/-- Simple finite grid radius and its exact reciprocal relation. -/
theorem BD_radius_mul_denominator (n : ℕ) :
    (3 : ℝ)^n * cylinderRadius n = 1 := by
  unfold cylinderRadius
  field_simp

def meetingWords (n : ℕ) (x y : ℝ) : Finset (Word n) := by
  classical
  exact Finset.univ.filter (fun a =>
    (cylinderInterval a ∩ Set.Icc x y).Nonempty)

/-- Integer anchors of every intersecting cylinder lie in one bounded span. -/
theorem BD_meeting_anchor_bounds (n : ℕ) (x y : ℝ) (a : Word n)
    (ha : a ∈ meetingWords n x y) :
    (3 : ℝ)^n * (x-cylinderRadius n) ≤ (ternaryNumerator a : ℝ) ∧
      (ternaryNumerator a : ℝ) ≤ (3 : ℝ)^n * y := by
  classical
  have hh : (cylinderInterval a ∩ Set.Icc x y).Nonempty :=
    (Finset.mem_filter.mp ha).2
  obtain ⟨z,hz,hxy⟩ := hh
  have hM : (0 : ℝ) < (3 : ℝ)^n := by positivity
  have ha0 : x-cylinderRadius n ≤ (ternaryNumerator a : ℝ)/(3 : ℝ)^n := by
    change cylinderAnchor a ≤ z ∧ z ≤ cylinderAnchor a+cylinderRadius n at hz
    unfold cylinderAnchor at hz
    linarith [hz.2,hxy.1]
  have ha1 : (ternaryNumerator a : ℝ)/(3 : ℝ)^n ≤ y := by
    exact hz.1.trans hxy.2
  exact ⟨by linarith [(le_div_iff₀ hM).mp ha0],by simpa only [mul_comm] using (div_le_iff₀ hM).mp ha1⟩

/-- Native finite integer-span argument from Frontdoor.PrefixGridEdge
(the original lemma is private there, so reproduce its proof locally). -/
private theorem BD_nat_finset_card_le_real_span (A : Finset ℕ) (hA : A.Nonempty)
    (L U : ℝ) (hlo : ∀ p ∈ A, L ≤ (p : ℝ)) (hhi : ∀ p ∈ A, (p : ℝ) ≤ U) :
    (A.card : ℝ) ≤ U - L + 1 := by
  let lo : ℕ := A.min' hA
  let hi : ℕ := A.max' hA
  have hlo_mem : lo ∈ A := A.min'_mem hA
  have hhi_mem : hi ∈ A := A.max'_mem hA
  have horder : lo ≤ hi := A.min'_le_max' hA
  have hsubset : A ⊆ Finset.Icc lo hi := by
    intro p hp
    exact Finset.mem_Icc.2 ⟨A.min'_le p hp, A.le_max' p hp⟩
  have hcardN : A.card ≤ hi + 1 - lo := by
    simpa only [Nat.card_Icc] using Finset.card_le_card hsubset
  have hsub : lo ≤ hi + 1 := horder.trans (Nat.le_succ hi)
  have hcardR : (A.card : ℝ) ≤ ((hi + 1 - lo : ℕ) : ℝ) := by
    exact_mod_cast hcardN
  rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_one] at hcardR
  have hlow := hlo lo hlo_mem
  have hhigh := hhi hi hhi_mem
  linarith only [hcardR, hlow, hhigh]

/-- At scale n at most length*3^n+2 words meet the interval. This is the
actual ternary analogue of the native FRONTDOOR grid estimate. -/
theorem BD_meetingWords_card (n : ℕ) (x y : ℝ) (hxy : x ≤ y) :
    ((meetingWords n x y).card : ℝ) ≤ (y-x)*(3 : ℝ)^n+2 := by
  classical
  let W := meetingWords n x y
  let A := W.image (@ternaryNumerator n)
  have hc : A.card = W.card :=
    Finset.card_image_of_injective W (BD_ternaryNumerator_injective n)
  rcases W.eq_empty_or_nonempty with hw | hw
  · change (W.card : ℝ) ≤ _
    rw [hw,Finset.card_empty,Nat.cast_zero]
    positivity
  · have hA : A.Nonempty := by
      obtain ⟨w,hw⟩ := hw
      exact ⟨ternaryNumerator w,Finset.mem_image_of_mem _ hw⟩
    have hlo : ∀ a ∈ A, (3 : ℝ)^n*(x-cylinderRadius n) ≤ (a : ℝ) := by
      intro a ha
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp ha
      exact (BD_meeting_anchor_bounds n x y w hw).1
    have hhi : ∀ a ∈ A, (a : ℝ) ≤ (3 : ℝ)^n*y := by
      intro a ha
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp ha
      exact (BD_meeting_anchor_bounds n x y w hw).2
    have hcount := BD_nat_finset_card_le_real_span A hA
      ((3 : ℝ)^n*(x-cylinderRadius n)) ((3 : ℝ)^n*y) hlo hhi
    rw [hc] at hcount
    change (W.card : ℝ) ≤ _
    nlinarith only [hcount,BD_radius_mul_denominator n]

/-- Actual real seed value is in the cylinder of every finite code prefix. -/
theorem BD_real_mem_codeCylinder (S : HitSchedule)
    (u : SeedSpace (hitPlan S)) (n : ℕ) :
    realValue S u ∈ cylinderInterval (codePrefix S u n) := by
  unfold realValue
  rw [Real.ofDigits_eq_sum_add_ofDigits (digits S u) n,
    BD_digit_prefix_sum (digits S u) (BD_digits_allowed S u) n]
  have h0 := Real.ofDigits_nonneg (fun i : ℕ => digits S u (i+n))
  have h1 := Real.ofDigits_le_one (fun i : ℕ => digits S u (i+n))
  have hR := BD_cylinderRadius_pos n
  change cylinderAnchor (codePrefix S u n) ≤
      cylinderAnchor (codePrefix S u n)+cylinderRadius n*Real.ofDigits (fun i => digits S u (i+n)) ∧ _
  constructor
  · linarith [mul_nonneg hR.le h0]
  · change cylinderAnchor (codePrefix S u n)+cylinderRadius n*Real.ofDigits (fun i => digits S u (i+n)) ≤
      cylinderAnchor (codePrefix S u n)+cylinderRadius n
    linarith [mul_le_mul_of_nonneg_left h1 hR.le]

/-- Push forward the good-tail restriction, before normalization. -/
def restrictedRealLaw (S : HitSchedule) (s : ℝ) (N : ℕ) : Measure ℝ :=
  (restrictedLaw S s N).map (realValue S)

/-- Uniform measure bound at the actual ternary grid. -/
theorem BD_restricted_real_interval_grid (S : HitSchedule) (s : ℝ)
    {N n : ℕ} (hn : N ≤ n) (x y : ℝ) (hxy : x ≤ y) :
    restrictedRealLaw S s N (Set.Icc x y) ≤
      ENNReal.ofReal (((y-x)*(3 : ℝ)^n+2)*threshold s n) := by
  classical
  let W := meetingWords n x y
  have hcover : realValue S ⁻¹' (Set.Icc x y) ⊆
      ⋃ a ∈ W, codeCylinder S n a := by
    intro u hu
    let a := codePrefix S u n
    have ha : a ∈ W := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,⟨realValue S u,BD_real_mem_codeCylinder S u n,hu⟩⟩
    exact Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨ha,rfl⟩⟩
  rw [restrictedRealLaw, Measure.map_apply (BD_measurable_realValue S) measurableSet_Icc]
  calc
    _ ≤ restrictedLaw S s N (⋃ a ∈ W,codeCylinder S n a) := measure_mono hcover
    _ ≤ ∑ a ∈ W, restrictedLaw S s N (codeCylinder S n a) :=
      measure_biUnion_finset_le W _
    _ ≤ ∑ a ∈ W, ENNReal.ofReal (threshold s n) :=
      Finset.sum_le_sum (fun a _ => BD_restricted_cylinder_bound S s hn a)
    _ = ENNReal.ofReal ((W.card : ℝ)*threshold s n) := by
      rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg W.card),
        ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (BD_meetingWords_card n x y hxy) (inv_nonneg.mpr (BugeaudDurand.Contraction.BD_weight_pos 0 n s).le))

#print axioms BD_ternaryNumerator_injective
#print axioms BD_meetingWords_card
#print axioms BD_real_mem_codeCylinder
#print axioms BD_restricted_real_interval_grid

end
end BugeaudDurand.PrimeGrid
