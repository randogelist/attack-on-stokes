import KTheta6N.Spine.ActualMesh
import KTheta6N.Spine.LMiddleResidues
import Mathlib.Data.Int.CardIntervalMod

/-!
# Actual ordinary class to the sampled deficit

This module gives candidate exact modular class counts, proves their algebraic
connection to ordinary deficits, and assembles the ordinary-class sum. The
zero class is intentionally excluded because it has a different scale. The
mesh discrepancy and its application to the complete middle-prime rate remain
separate obligations. No Lean compiler or theorem-level audit has checked this
candidate.
-/

open scoped BigOperators
namespace KTheta.RateDiscreteClose
noncomputable section

/-- For a strict half-range residue the actual disjunctive filter is the
disjoint union of the two ordinary congruence classes. Both class counts
are given exactly by floor expressions; all endpoints are included. -/
theorem classCount_two_floor_counts (m p c : ℕ) (hp : 0 < p)
    (hc : 0 < c) (hhalf : 2*c < p) :
    (Normalization.Profile.classCount m p c : ℤ) =
      max ((⌊((m : ℚ)-(c : ℚ))/(p : ℚ)⌋ : ℤ) -
        (⌊((0 : ℚ)-(c : ℚ))/(p : ℚ)⌋ : ℤ)) 0 +
      max ((⌊((m : ℚ)-((p-c : ℕ) : ℚ))/(p : ℚ)⌋ : ℤ) -
        (⌊((0 : ℚ)-((p-c : ℕ) : ℚ))/(p : ℚ)⌋ : ℤ)) 0 := by
  classical
  have hcp : c < p := by omega
  have hpcp : p-c < p := by omega
  have hsub : (((p-c : ℕ) : ZMod p)) = -(c : ZMod p) := by
    rw [Nat.cast_sub (by omega : c ≤ p)]
    simp only [ZMod.natCast_self, zero_sub]
  have hneg (a : ℕ) : a % p = (p-c) % p ↔ (a+c) % p = 0 := by
    have ha := ZMod.natCast_eq_natCast_iff' a (p-c) p
    rw [hsub] at ha
    exact ha.symm.trans (Large.MiddleResidues.cast_eq_neg_iff_mod p a c)
  let A : Finset ℕ := (Finset.Ioc 0 m).filter (fun a => a ≡ c [MOD p])
  let B : Finset ℕ := (Finset.Ioc 0 m).filter (fun a => a ≡ (p-c) [MOD p])
  have hdisj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have ha' : a % p = c := by
      have hv := (Finset.mem_filter.mp ha).2
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hcp] using hv
    have hb' : a % p = p-c := by
      have hv := (Finset.mem_filter.mp hb).2
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hpcp] using hv
    omega
  have hset : (Finset.Icc 1 m).filter
      (fun a : ℕ => a % p = c % p ∨ (a+c) % p = 0) = A ∪ B := by
    ext a
    have hinterval : a ∈ Finset.Icc 1 m ↔ a ∈ Finset.Ioc 0 m := by
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have hleft : (a ≡ c [MOD p]) ↔ a % p = c % p := Iff.rfl
    have hright : (a ≡ p-c [MOD p]) ↔ (a+c) % p = 0 := by
      change a % p = (p-c) % p ↔ (a+c) % p = 0
      exact hneg a
    simp only [A, B, Finset.mem_filter, Finset.mem_union, hinterval, hleft, hright]
    tauto
  have hA := Nat.Ioc_filter_modEq_card 0 m hp c
  have hB := Nat.Ioc_filter_modEq_card 0 m hp (p-c)
  change (A.card : ℤ) = _ at hA
  change (B.card : ℤ) = _ at hB
  unfold Normalization.Profile.classCount
  rw [hset, Finset.card_union_of_disjoint hdisj, Nat.cast_add, hA, hB]
  simp only [Nat.cast_zero]

/-- The two floor counts collapse to the exact ordinary continuum count at
every sampled nonzero strict-half-range class, including discontinuities. -/
theorem classCount_eq_ordinaryCount (m p c : ℕ) (hp : 0 < p)
    (hc : 0 < c) (hhalf : 2*c < p) :
    (Normalization.Profile.classCount m p c : ℤ) =
      NextProof.Rate.ordinaryCount ((m : ℝ)/(p : ℝ)) ((c : ℝ)/(p : ℝ)) := by
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  have hcQ : (0 : ℚ) < c := by exact_mod_cast hc
  have hcp : c < p := by omega
  have hcpQ : (c : ℚ) < p := by exact_mod_cast hcp
  have hpcQ : (0 : ℚ) < (p-c : ℕ) := by
    exact_mod_cast (show 0 < p-c by omega)
  have hpcpQ : ((p-c : ℕ) : ℚ) < p := by
    exact_mod_cast (show p-c < p by omega)
  have hzero1 : (⌊((0 : ℚ)-(c : ℚ))/(p : ℚ)⌋ : ℤ) = -1 := by
    apply Int.floor_eq_iff.mpr
    have hlow : (-1 : ℚ) ≤ ((0 : ℚ)-(c : ℚ))/(p : ℚ) := by
      apply (le_div_iff₀ hpQ).2
      linarith
    have hhigh : ((0 : ℚ)-(c : ℚ))/(p : ℚ) < 0 := by
      apply (div_lt_iff₀ hpQ).2
      linarith
    norm_num only [Int.cast_neg, Int.cast_one, neg_add_cancel]
    exact ⟨hlow, hhigh⟩
  have hzero2 : (⌊((0 : ℚ)-((p-c : ℕ) : ℚ))/(p : ℚ)⌋ : ℤ) = -1 := by
    apply Int.floor_eq_iff.mpr
    have hlow : (-1 : ℚ) ≤ ((0 : ℚ)-((p-c : ℕ) : ℚ))/(p : ℚ) := by
      apply (le_div_iff₀ hpQ).2
      linarith
    have hhigh : ((0 : ℚ)-((p-c : ℕ) : ℚ))/(p : ℚ) < 0 := by
      apply (div_lt_iff₀ hpQ).2
      linarith
    norm_num only [Int.cast_neg, Int.cast_one, neg_add_cancel]
    exact ⟨hlow, hhigh⟩
  have hA : (⌊((0 : ℚ)-(c : ℚ))/(p : ℚ)⌋ : ℤ) ≤
      ⌊((m : ℚ)-(c : ℚ))/(p : ℚ)⌋ := by
    apply Int.floor_mono
    apply div_le_div_of_nonneg_right _ hpQ.le
    have hm : (0 : ℚ) ≤ m := Nat.cast_nonneg m
    linarith
  have hB : (⌊((0 : ℚ)-((p-c : ℕ) : ℚ))/(p : ℚ)⌋ : ℤ) ≤
      ⌊((m : ℚ)-((p-c : ℕ) : ℚ))/(p : ℚ)⌋ := by
    apply Int.floor_mono
    apply div_le_div_of_nonneg_right _ hpQ.le
    have hm : (0 : ℚ) ≤ m := Nat.cast_nonneg m
    linarith
  have hshift : ((m : ℚ)-((p-c : ℕ) : ℚ))/(p : ℚ) =
      ((m : ℚ)+(c : ℚ))/(p : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : c ≤ p)]
    field_simp [hpQ.ne']
    ring
  have hcast1 : (⌊((m : ℝ)/(p : ℝ)) - ((c : ℝ)/(p : ℝ))⌋ : ℤ) =
      (⌊((m : ℚ)-(c : ℚ))/(p : ℚ)⌋ : ℤ) := by
    have h := (Rat.floor_cast (((m : ℚ)-(c : ℚ))/(p : ℚ)) :
      (⌊((((m : ℚ)-(c : ℚ))/(p : ℚ) : ℚ) : ℝ)⌋ : ℤ) =
        (⌊((m : ℚ)-(c : ℚ))/(p : ℚ)⌋ : ℤ))
    push_cast at h
    convert h using 1 <;> congr 1 <;> ring
  have hcast2 : (⌊((m : ℝ)/(p : ℝ)) + ((c : ℝ)/(p : ℝ))⌋ : ℤ) =
      (⌊((m : ℚ)+(c : ℚ))/(p : ℚ)⌋ : ℤ) := by
    have h := (Rat.floor_cast (((m : ℚ)+(c : ℚ))/(p : ℚ)) :
      (⌊((((m : ℚ)+(c : ℚ))/(p : ℚ) : ℚ) : ℝ)⌋ : ℤ) =
        (⌊((m : ℚ)+(c : ℚ))/(p : ℚ)⌋ : ℤ))
    push_cast at h
    convert h using 1 <;> congr 1 <;> ring
  rw [classCount_two_floor_counts m p c hp hc hhalf]
  rw [max_eq_left (sub_nonneg.mpr hA), max_eq_left (sub_nonneg.mpr hB)]
  rw [hzero1, hzero2, hshift, Int.floor_sub_one]
  unfold NextProof.Rate.ordinaryCount
  rw [hcast1, hcast2]
  omega

/-- The real model has precisely the same integer level as the frozen
profile, including at quotient breakpoints. -/
theorem middle_level_eq_model (n p : ℕ) :
    Normalization.Profile.middleLevel n p =
      NextProof.Rate.level ((n : ℝ) / (p : ℝ)) := by
  have hmul : 18 * ((n : ℝ) / (p : ℝ)) =
      (((18*n : ℕ) : ℝ) / (p : ℝ)) := by
    push_cast
    ring
  unfold Normalization.Profile.middleLevel NextProof.Rate.level
  rw [hmul, Int.floor_div_natCast, Int.floor_natCast, ← Int.natCast_ediv]
  simp only [Int.ofNat_eq_natCast]

/-- Once the two actual signed-residue counts have been identified with the
model counts, an ordinary (nonzero) class has exactly the model deficit.
The class-count identifications are explicit premises and are not asserted
by this lemma. -/
theorem ordinary_class_deficit_of_counts (n p c : ℕ) (hc : c ≠ 0)
    (hcount : (Normalization.Profile.classCount n p c : ℤ) =
      NextProof.Rate.ordinaryCount ((n : ℝ)/(p : ℝ)) ((c : ℝ)/(p : ℝ)))
    (hcount8 : (Normalization.Profile.classCount (8*n) p c : ℤ) =
      NextProof.Rate.ordinaryCount (8*((n : ℝ)/(p : ℝ))) ((c : ℝ)/(p : ℝ))) :
    Normalization.Profile.middleDeficit n p c =
      NextProof.Rate.ordinaryDeficit ((n : ℝ)/(p : ℝ)) ((c : ℝ)/(p : ℝ)) := by
  let d : ℤ := NextProof.Rate.level ((n : ℝ)/(p : ℝ)) -
    5 * NextProof.Rate.ordinaryCount ((n : ℝ)/(p : ℝ)) ((c : ℝ)/(p : ℝ)) +
      NextProof.Rate.ordinaryCount (8*((n : ℝ)/(p : ℝ))) ((c : ℝ)/(p : ℝ))
  have hoffset : Normalization.Profile.middleOffset n p c = d := by
    dsimp [d]
    simp only [Normalization.Profile.middleOffset, Normalization.Profile.classScale,
      if_neg hc, one_mul, Normalization.Profile.alpha, Int.ofNat_eq_natCast,
      hcount, hcount8, middle_level_eq_model]
    ring
  have hnum : d + 2 - 1 = d + 1 := by omega
  unfold Normalization.Profile.middleDeficit Normalization.Profile.middleSlotCount
  unfold NextProof.Rate.ordinaryDeficit NextProof.Rate.progressionDeficit
  change (max 0 ((Normalization.Profile.middleOffset n p c +
    2 * Normalization.Profile.classScale c - 1) /
    (2 * Normalization.Profile.classScale c))) *
    Normalization.Profile.middleOffset n p c - Normalization.Profile.classScale c *
    (max 0 ((Normalization.Profile.middleOffset n p c +
    2 * Normalization.Profile.classScale c - 1) /
    (2 * Normalization.Profile.classScale c))) *
    (max 0 ((Normalization.Profile.middleOffset n p c +
    2 * Normalization.Profile.classScale c - 1) /
    (2 * Normalization.Profile.classScale c)) - 1) =
    (max 0 ((d+1)/2))*d - (max 0 ((d+1)/2))*((max 0 ((d+1)/2))-1)
  simp only [Normalization.Profile.classScale, if_neg hc, hoffset,
    mul_one, one_mul]
  rw [hnum]

/-- An entire finite set of ordinary classes can be transferred at once.
The two finite counting identities are still explicit hypotheses. -/
theorem ordinary_classes_deficit_sum_of_counts (n p : ℕ)
    (hcounts : ∀ c ∈ Finset.Ico 1 (p/2+1),
      (Normalization.Profile.classCount n p c : ℤ) =
        NextProof.Rate.ordinaryCount ((n : ℝ)/(p : ℝ)) ((c : ℝ)/(p : ℝ)) ∧
      (Normalization.Profile.classCount (8*n) p c : ℤ) =
        NextProof.Rate.ordinaryCount (8*((n : ℝ)/(p : ℝ))) ((c : ℝ)/(p : ℝ))) :
    (∑ c ∈ Finset.Ico 1 (p/2+1), Normalization.Profile.middleDeficit n p c) =
      ∑ c ∈ Finset.Ico 1 (p/2+1),
        NextProof.Rate.ordinaryDeficit ((n : ℝ)/(p : ℝ)) ((c : ℝ)/(p : ℝ)) := by
  apply Finset.sum_congr rfl
  intro c hc
  have hc0 : c ≠ 0 := by
    have h := (Finset.mem_Ico.mp hc).1
    omega
  exact ordinary_class_deficit_of_counts n p c hc0 (hcounts c hc).1 (hcounts c hc).2

/-- The actual middle deficit at a nonzero strict-half-range class equals
the corresponding sampled continuum deficit. -/
theorem ordinary_class_deficit (n p c : ℕ) (hp : 0 < p)
    (hc : 0 < c) (hhalf : 2*c < p) :
    Normalization.Profile.middleDeficit n p c =
      NextProof.Rate.ordinaryDeficit ((n : ℝ)/(p : ℝ)) ((c : ℝ)/(p : ℝ)) := by
  apply ordinary_class_deficit_of_counts n p c (by omega)
  · exact classCount_eq_ordinaryCount n p c hp hc hhalf
  · have h := classCount_eq_ordinaryCount (8*n) p c hp hc hhalf
    have hscale : (((8*n : ℕ) : ℝ)/(p : ℝ)) =
        8*((n : ℝ)/(p : ℝ)) := by
      push_cast
      ring
    rw [hscale] at h
    exact h

/-- For an odd modulus, the actual sum of all ordinary-class deficits is
exactly the model sum at the nonzero half-range mesh points. -/
theorem ordinary_classes_deficit_sum (n p : ℕ) (hp : 0 < p)
    (hodd : 2*(p/2) < p) :
    (∑ c ∈ Finset.Ico 1 (p/2+1), Normalization.Profile.middleDeficit n p c) =
      ∑ c ∈ Finset.Ico 1 (p/2+1),
        NextProof.Rate.ordinaryDeficit ((n : ℝ)/(p : ℝ)) ((c : ℝ)/(p : ℝ)) := by
  apply Finset.sum_congr rfl
  intro c hc
  have hc1 : 0 < c := by have h := (Finset.mem_Ico.mp hc).1; omega
  have hcle : c ≤ p/2 := by have h := (Finset.mem_Ico.mp hc).2; omega
  have hhalf : 2*c < p := by omega
  exact ordinary_class_deficit n p c hp hc1 hhalf

end
end KTheta.RateDiscreteClose
