import Frontdoor.PrefixSeparationEdge
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-!
# FRONTDOOR: finite interval counts on the integer prefix grid

Prefix numerators are distinct naturals. A prefix interval meeting `[a,z]`
has its numerator between `q_n * (a - D_n)` and `q_n * z`. A finite set of
natural grid points has cardinality at most its real span plus one, and
the actual width satisfies `D_n * q_n ≤ 2/9`. These facts give the required
count bound `(z-a) * q_n + 2`.

No infinite-code injectivity, probability measure, or research axiom is
used. This is prepared source; native verification remains separate.
-/

noncomputable section

namespace NumberTheory.Frontdoor

def intersectingPrefixes (b : ℕ) (s : ℝ) (n : ℕ) (a z : ℝ) :
    Finset (PrefixDigits b s n) := by
  classical
  exact Finset.univ.filter (fun d =>
    (prefixInterval b s n d ∩ Set.Icc a z).Nonempty)

@[simp]
theorem mem_intersectingPrefixes (b : ℕ) (s : ℝ) (n : ℕ) (a z : ℝ)
    (d : PrefixDigits b s n) :
    d ∈ intersectingPrefixes b s n a z ↔
      (prefixInterval b s n d ∩ Set.Icc a z).Nonempty := by
  classical
  simp only [intersectingPrefixes, Finset.mem_filter, Finset.mem_univ, true_and]

theorem coverWidth_mul_denom_le_two_ninths
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (n : ℕ) :
    coverWidth b s n * (denom b n : ℝ) ≤ (2 / 9 : ℝ) := by
  have hthree : 3 ≤ n + 3 := by omega
  have hsquare : 3 * 3 ≤ (n + 3) * (n + 3) := Nat.mul_le_mul hthree hthree
  have hw9 : 9 ≤ weight b s n := by
    calc
      (9 : ℕ) = 3 * 3 := by decide
      _ ≤ (n + 3) * (n + 3) := hsquare
      _ = (n + 3)^2 := (pow_two _).symm
      _ ≤ weight b s n := cutoff_le_weight b s n (cubic_cutoff b hb n)
  have hw9R : (9 : ℝ) ≤ (weight b s n : ℝ) := by exact_mod_cast hw9
  have hw : (0 : ℝ) < (weight b s n : ℝ) := by linarith only [hw9R]
  have hq : (0 : ℝ) < (denom b n : ℝ) := denom_cast_positive b n
  unfold coverWidth
  calc
    (2 / ((weight b s n : ℝ) * (denom b n : ℝ))) * (denom b n : ℝ) =
        2 / (weight b s n : ℝ) := by
      field_simp [ne_of_gt hw, ne_of_gt hq]
      <;> ring
    _ ≤ (2 / 9 : ℝ) := by
      apply (div_le_div_iff₀ hw (by norm_num : (0 : ℝ) < 9)).2
      nlinarith only [hw9R]

theorem prefixNumerator_bounds_of_intersects
    (b : ℕ) (s : ℝ) (n : ℕ) (a z : ℝ) (d : PrefixDigits b s n)
    (hmeet : (prefixInterval b s n d ∩ Set.Icc a z).Nonempty) :
    (denom b n : ℝ) * (a - coverWidth b s n) ≤ (prefixNumerator b s n d : ℝ) ∧
      (prefixNumerator b s n d : ℝ) ≤ (denom b n : ℝ) * z := by
  rcases hmeet with ⟨x, hxD, hxI⟩
  change finitePrefix b (prefixDigitStream b s n d) n ≤ x ∧
    x ≤ finitePrefix b (prefixDigitStream b s n d) n + coverWidth b s n at hxD
  have hcenterlo : a - coverWidth b s n ≤
      finitePrefix b (prefixDigitStream b s n d) n := by
    linarith only [hxD.2, hxI.1]
  have hcenterhi : finitePrefix b (prefixDigitStream b s n d) n ≤ z :=
    hxD.1.trans hxI.2
  constructor
  · simpa only [prefixNumerator_clearing] using
      mul_le_mul_of_nonneg_left hcenterlo (denom_cast_positive b n).le
  · simpa only [prefixNumerator_clearing] using
      mul_le_mul_of_nonneg_left hcenterhi (denom_cast_positive b n).le

private theorem nat_finset_card_le_real_span (A : Finset ℕ) (hA : A.Nonempty)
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

/-- Number of level-`n` prefix intervals meeting a real closed interval.
The count is over actual digit words; injectivity of their integer
numerators supplies the required grid cardinality estimate. -/
theorem intersectingPrefixes_card_le
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (n : ℕ) (a z : ℝ) (haz : a ≤ z) :
    ((intersectingPrefixes b s n a z).card : ℝ) ≤
      (z - a) * (denom b n : ℝ) + 2 := by
  classical
  let P : Finset (PrefixDigits b s n) := intersectingPrefixes b s n a z
  let A : Finset ℕ := P.image (prefixNumerator b s n)
  have hcard : A.card = P.card :=
    Finset.card_image_of_injective P (prefixNumerator_injective b hb s n)
  rcases P.eq_empty_or_nonempty with hP | hP
  · change (P.card : ℝ) ≤ (z - a) * (denom b n : ℝ) + 2
    rw [hP, Finset.card_empty, Nat.cast_zero]
    have hprod : (0 : ℝ) ≤ (z - a) * (denom b n : ℝ) :=
      mul_nonneg (sub_nonneg.mpr haz) (denom_cast_positive b n).le
    linarith only [hprod]
  · have hA : A.Nonempty := by
      rcases hP with ⟨d, hd⟩
      exact ⟨prefixNumerator b s n d, Finset.mem_image.2 ⟨d, hd, rfl⟩⟩
    have hlo : ∀ p ∈ A,
        (denom b n : ℝ) * (a - coverWidth b s n) ≤ (p : ℝ) := by
      intro p hp
      rcases Finset.mem_image.1 hp with ⟨d, hd, rfl⟩
      exact (prefixNumerator_bounds_of_intersects b s n a z d
        ((mem_intersectingPrefixes b s n a z d).1 hd)).1
    have hhi : ∀ p ∈ A, (p : ℝ) ≤ (denom b n : ℝ) * z := by
      intro p hp
      rcases Finset.mem_image.1 hp with ⟨d, hd, rfl⟩
      exact (prefixNumerator_bounds_of_intersects b s n a z d
        ((mem_intersectingPrefixes b s n a z d).1 hd)).2
    have hcount := nat_finset_card_le_real_span A hA
      ((denom b n : ℝ) * (a - coverWidth b s n)) ((denom b n : ℝ) * z) hlo hhi
    have hcountP : (P.card : ℝ) ≤
        (denom b n : ℝ) * z - (denom b n : ℝ) * (a - coverWidth b s n) + 1 := by
      simpa only [hcard] using hcount
    have hwidth := coverWidth_mul_denom_le_two_ninths b hb s n
    change (P.card : ℝ) ≤ (z - a) * (denom b n : ℝ) + 2
    nlinarith only [hcountP, hwidth]

end NumberTheory.Frontdoor
