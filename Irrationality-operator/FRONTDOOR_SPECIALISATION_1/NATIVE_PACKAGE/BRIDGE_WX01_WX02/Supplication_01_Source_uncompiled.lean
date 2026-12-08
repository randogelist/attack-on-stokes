import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.Core_uncompiled

/-!
WX01.1–WX01.3. Literal weight-seven source and a finite shifted-pole
presentation of its rational part. The shift is new construction data:
at shift zero it recovers precisely the existing two-variable pencil.
No assumed integer relation among zeta values is used.
-/

noncomputable section
open scoped BigOperators
namespace NumberTheory.FrontdoorSpecialisation1.WX01

def gap (r t : ℕ) : ℕ := max r t - min r t

theorem gap_pos {r t : ℕ} (h : r ≠ t) : 0 < gap r t := by
  rcases lt_or_gt_of_ne h with hlt | hlt
  · simp [gap, max_eq_right hlt.le, min_eq_left hlt.le, Nat.sub_pos_of_lt hlt]
  · simp [gap, max_eq_left hlt.le, min_eq_right hlt.le, Nat.sub_pos_of_lt hlt]

theorem gap_le {K r t : ℕ} (hr : r ≤ K) (ht : t ≤ K) : gap r t ≤ K :=
  (Nat.sub_le _ _).trans (max_le hr ht)

/-- The rational monomial pencil, using the existing harmonic definition. -/
def rationalEntry (z : ℚ) (r t : ℕ) : ℚ :=
  if r = t then z - harmonic 7 r
  else (harmonic 6 r - harmonic 6 t) /
    (6 * ((r : ℚ) - (t : ℚ)))

theorem rationalEntry_cast (z : ℚ) (r t : ℕ) :
    (rationalEntry z r t : ℝ) = beukersEntry (z : ℝ) r t := by
  by_cases h : r = t <;>
    simp [rationalEntry, beukersEntry, h, Rat.cast_sub, Rat.cast_div, Rat.cast_mul]

/-- At the pole u = -(n+1), the diagonal term has order seven and
coefficient -1, and the off-diagonal term has order six and coefficient
1/(6 gap). Outside the corresponding harmonic interval it is zero.
The n index is zero based. -/
def shiftedPoleTerm (r t n : ℕ) (u : ℚ) : ℚ :=
  if r = t then
    if n < r then -(1 / (u + ((n+1 : ℕ) : ℚ))^7) else 0
  else
    if min r t ≤ n ∧ n < max r t then
      1 / (6 * (gap r t : ℚ) * (u + ((n+1 : ℕ) : ℚ))^6)
    else 0

def poleTerm (r t n : ℕ) : ℚ := shiftedPoleTerm r t n 0

def shiftedRationalEntry (K r t : ℕ) (u : ℚ) : ℚ :=
  ∑ n ∈ Finset.range K, shiftedPoleTerm r t n u

theorem poleTerm_diag (r n : ℕ) (hn : n < r) :
    poleTerm r r n = -(1 / (((n+1 : ℕ) : ℚ)^7)) := by
  simp [poleTerm, shiftedPoleTerm, hn]

theorem poleTerm_off (r t n : ℕ) (hrt : r ≠ t)
    (hn : min r t ≤ n ∧ n < max r t) :
    poleTerm r t n = 1 / (6 * (gap r t : ℚ) * (((n+1 : ℕ) : ℚ)^6)) := by
  simp [poleTerm, shiftedPoleTerm, hrt, hn]

theorem poleTerm_diag_active {r n : ℕ} (h : poleTerm r r n ≠ 0) : n < r := by
  by_contra hn
  exact h (by simp [poleTerm, shiftedPoleTerm, hn])

theorem poleTerm_off_active {r t n : ℕ} (hrt : r ≠ t)
    (h : poleTerm r t n ≠ 0) : min r t ≤ n ∧ n < max r t := by
  by_contra hn
  exact h (by simp [poleTerm, shiftedPoleTerm, hrt, hn])

def maskedHarmonic (k r n : ℕ) : ℚ :=
  if n < r then 1 / (((n+1 : ℕ) : ℚ)^k) else 0

theorem sum_maskedHarmonic (k r K : ℕ) (hr : r ≤ K) :
    (∑ n ∈ Finset.range K, maskedHarmonic k r n) = harmonic k r := by
  calc
    (∑ n ∈ Finset.range K, maskedHarmonic k r n) =
        ∑ n ∈ Finset.range r, maskedHarmonic k r n := by
      symm
      apply Finset.sum_subset (Finset.range_mono hr)
      intro n _ hn
      have hn' : ¬ n < r := fun h => hn (Finset.mem_range.mpr h)
      simp [maskedHarmonic, hn']
    _ = harmonic k r := by
      unfold harmonic
      apply Finset.sum_congr rfl
      intro n hn
      simp [maskedHarmonic, Finset.mem_range.mp hn]

/-- Expand the source divided difference into its actual finite pole terms. -/
theorem poleTerm_eq_masked (r t n : ℕ) :
    poleTerm r t n =
      if r = t then -maskedHarmonic 7 r n
      else (maskedHarmonic 6 r n - maskedHarmonic 6 t n) /
        (6 * ((r : ℚ) - (t : ℚ))) := by
  by_cases hrt : r = t
  · subst t
    by_cases hn : n < r <;>
      simp [poleTerm, shiftedPoleTerm, maskedHarmonic, hn]
  · have hrtQ : (r : ℚ) ≠ (t : ℚ) := by exact_mod_cast hrt
    have hnQ : (((n+1 : ℕ) : ℚ)) ≠ 0 := by positivity
    rcases lt_or_gt_of_ne hrt with hlt | hlt
    · by_cases hrn : n < r
      · have htn : n < t := hrn.trans hlt
        have hmem : ¬ (r ≤ n ∧ n < t) := by omega
        simp [poleTerm, shiftedPoleTerm, maskedHarmonic, hrt,
          min_eq_left hlt.le, max_eq_right hlt.le, hmem, hrn, htn]
      · by_cases htn : n < t
        · have hmem : r ≤ n ∧ n < t := by omega
          simp only [poleTerm, shiftedPoleTerm, hrt, if_false,
            min_eq_left hlt.le, max_eq_right hlt.le, hmem, if_true,
            zero_add, maskedHarmonic, hrn, htn, zero_sub, gap,
            Nat.cast_sub hlt.le]
          field_simp [sub_ne_zero.mpr hrtQ, sub_ne_zero.mpr hrtQ.symm, hnQ] <;> ring
        · have hmem : ¬ (r ≤ n ∧ n < t) := by omega
          simp [poleTerm, shiftedPoleTerm, maskedHarmonic, hrt,
            min_eq_left hlt.le, max_eq_right hlt.le, hmem, hrn, htn]
    · by_cases htn : n < t
      · have hrn : n < r := htn.trans hlt
        have hmem : ¬ (t ≤ n ∧ n < r) := by omega
        simp [poleTerm, shiftedPoleTerm, maskedHarmonic, hrt,
          min_eq_right hlt.le, max_eq_left hlt.le, hmem, hrn, htn]
      · by_cases hrn : n < r
        · have hmem : t ≤ n ∧ n < r := by omega
          simp only [poleTerm, shiftedPoleTerm, hrt, if_false,
            min_eq_right hlt.le, max_eq_left hlt.le, hmem, if_true,
            zero_add, maskedHarmonic, hrn, htn, sub_zero, gap,
            Nat.cast_sub hlt.le]
          field_simp [sub_ne_zero.mpr hrtQ, sub_ne_zero.mpr hrtQ.symm, hnQ] <;> ring
        · have hmem : ¬ (t ≤ n ∧ n < r) := by omega
          simp [poleTerm, shiftedPoleTerm, maskedHarmonic, hrt,
            min_eq_right hlt.le, max_eq_left hlt.le, hmem, hrn, htn]

theorem sum_poleTerm (K r t : ℕ) (hr : r ≤ K) (ht : t ≤ K) :
    (∑ n ∈ Finset.range K, poleTerm r t n) = rationalEntry 0 r t := by
  simp_rw [poleTerm_eq_masked]
  by_cases hrt : r = t
  · simp only [rationalEntry, hrt, if_true, zero_sub]
    rw [Finset.sum_neg_distrib, sum_maskedHarmonic 7 t K ht]
  · simp only [rationalEntry, hrt, if_false]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib,
      sum_maskedHarmonic 6 r K hr, sum_maskedHarmonic 6 t K ht]

theorem shiftedRationalEntry_zero (K r t : ℕ) (hr : r ≤ K) (ht : t ≤ K) :
    shiftedRationalEntry K r t 0 = rationalEntry 0 r t := by
  exact sum_poleTerm K r t hr ht

/-- Exact source identification with the real pencil, at the rational part. -/
theorem shiftedRationalEntry_cast_zero (K r t : ℕ) (hr : r ≤ K) (ht : t ≤ K) :
    (shiftedRationalEntry K r t 0 : ℝ) = beukersEntry 0 r t := by
  rw [shiftedRationalEntry_zero K r t hr ht]
  simpa using rationalEntry_cast 0 r t

end NumberTheory.FrontdoorSpecialisation1.WX01
