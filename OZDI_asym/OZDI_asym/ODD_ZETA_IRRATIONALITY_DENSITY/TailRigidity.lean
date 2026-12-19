import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.FlexibleRows

/-!
# An exact tail of the even equation suffices

The even operator sees only later sites and its diagonal. Once its tail
is fixed, one of the odd rows determines each missing site in reverse.
-/

noncomputable section

namespace Secondgen.Admission.Anchored

open Filter OZDIAsym.OddDensity

def UnitRows (y : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, HasSum (fun j : ℕ => ((2*j+2).choose (2*m+1) : ℝ) * y j)
      ((1+1/(2:ℝ)^(2*m+2))/2)

theorem UnitRows.bounded {y : ℕ → ℝ} (h : UnitRows y) :
    ∃ B : ℝ, ∀ j, |y j| ≤ B := by
  obtain ⟨B, hb⟩ := (h 0).summable.tendsto_atTop_zero.abs.bddAbove_range
  refine ⟨B, ?_⟩
  intro j
  have hh : |((2*j+2).choose 1 : ℝ) * y j| ≤ B := hb ⟨j, rfl⟩
  rw [Nat.choose_one_right, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hh
  exact le_trans (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast
    (show 1 ≤ 2*j+2 by omega))) hh

theorem P_tail {y z : ℕ → ℝ} {k : ℕ} (h : ∀ j ≥ k, y j = z j) :
    P y k = P z k := by
  have hd : D y k = D z k := by
    apply tsum_congr
    intro j
    by_cases hj : k ≤ j
    · rw [h j hj]
    · have hzero : (2*j+2).choose (2*k+2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [rowWeight, hzero]
  rw [P, P, hd, h k le_rfl]

/-- No hypothesis on the equations below N. -/
theorem even_tail_unique {y : ℕ → ℝ} {N : ℕ} {B : ℝ}
    (hb : ∀ j ≥ N, |y j - centered j| ≤ B)
    (hy : ∀ j ≥ N, y j = forcing j + P y j) :
    ∀ j ≥ N, y j = centered j := by
  let v (j : ℕ) := if N ≤ j then y j else centered j
  let d (j : ℕ) := |v j - centered j|
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb N le_rfl)
  have hbd : BddAbove (Set.range d) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨j, rfl⟩
    by_cases hj : N ≤ j
    · simpa only [d, v, if_pos hj] using hb j hj
    · simpa only [d, v, if_neg hj, sub_self, abs_zero] using hB
  let M := ⨆ j, d j
  have hm (j : ℕ) : |v j - centered j| ≤ M := le_ciSup hbd j
  have hM : 0 ≤ M := (abs_nonneg _).trans (hm N)
  have hc : M ≤ (139/216:ℝ) * M := by
    apply ciSup_le
    intro j
    change |v j - centered j| ≤ _
    by_cases hj : N ≤ j
    · have ht : P v j = P y j :=
        P_tail fun i hi => if_pos (hj.trans hi)
      have hd : v j - centered j = P v j - P centered j := by
        rw [ht, show v j = y j from if_pos hj, hy j hj, centered_fixed j]
        ring
      rw [hd]
      exact P_contraction hm j
    · rw [show v j = centered j from if_neg hj, sub_self, abs_zero]
      exact mul_nonneg (by norm_num) hM
  intro j hj
  have hz : |v j - centered j| ≤ 0 := (hm j).trans (by linarith only [hc])
  rw [show v j = y j from if_pos hj] at hz
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))

theorem odd_step {y : ℕ → ℝ} (hy : UnitRows y) (k : ℕ)
    (ht : ∀ j ≥ k+1, y j = centered j) : y k = centered k := by
  let b (j : ℕ) := ((2*j+2).choose (2*k+1) : ℝ)
  let f (j : ℕ) := b j * y j - b j * centered j
  have hs : HasSum f 0 := by
    have hh := (hy k).sub (full_centered k)
    rw [sub_self] at hh
    exact hh
  have hd : HasSum f (f k) := by
    apply hasSum_single k
    intro j hj
    rcases lt_or_gt_of_ne hj with h | h
    · have hz : (2*j+2).choose (2*k+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [f, b, hz]
    · simp [f, ht j h]
  have hb : 0 < b k := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  exact mul_left_cancel₀ hb.ne' (sub_eq_zero.mp (hd.unique hs))

theorem odd_even_rigidity {y : ℕ → ℝ} (ho : UnitRows y)
    (hb : ∃ B : ℝ, ∀ j, |y j - centered j| ≤ B)
    (he : ∀ᶠ j in atTop, y j = forcing j + P y j) : y = centered := by
  obtain ⟨B, hB⟩ := hb
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  have tail := even_tail_unique (fun j _ => hB j) hN
  clear hN
  induction N with
  | zero => exact funext fun j => tail j (Nat.zero_le _)
  | succ n ih =>
    apply ih
    intro j hj
    rcases hj.eq_or_lt with rfl | h
    · exact odd_step ho _ tail
    · exact tail j h

/-- Only one odd scale is needed. There is no separate boundedness condition. -/
theorem unit_eventual_unique {y : ℕ → ℝ} (ho : UnitRows y)
    (he : ∀ᶠ j in atTop, y j = forcing j + P y j) : y = centered := by
  obtain ⟨B, hB⟩ := ho.bounded
  obtain ⟨C, hC⟩ := UnitRows.bounded (y := centered) full_centered
  exact odd_even_rigidity ho
    ⟨B + C, fun j => (abs_sub _ _).trans (add_le_add (hB j) (hC j))⟩ he

/-- An arithmetic target involving real sequences and rational
coefficients only. The odd rows and eventual even equation select the
actual sequence. The exclusion of a rational coordinate is still required. -/
theorem fixed_iff_no_rational_model (k : ℕ) :
    OutsideQ (Z k) ↔
      ∀ y : ℕ → ℝ, UnitRows y →
        (∀ᶠ j in atTop, y j = forcing j + P y j) →
        ∀ q : ℚ, 1 + y k ≠ (q : ℝ) := by
  have hz : Z k = ((1 + centered k : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_one, centered_Z, add_sub_cancel]
  constructor
  · intro hout y ho he q hq
    have hy := unit_eventual_unique ho he
    apply hout q
    rw [hz, ← hy, hq, Complex.ofReal_ratCast]
  · intro h q hq
    apply h centered full_centered (Eventually.of_forall centered_fixed) q
    apply Complex.ofReal_injective
    rw [← hz, hq, Complex.ofReal_ratCast]

#print axioms odd_even_rigidity
#print axioms fixed_iff_no_rational_model

end Secondgen.Admission.Anchored

end
