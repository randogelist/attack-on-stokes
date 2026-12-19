import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.FlexibleRows

/-!
# An exact tail of the even equation suffices

The even operator sees only later sites and its diagonal. Once its tail
is fixed, one of the odd rows determines each missing site in reverse.
-/

noncomputable section

namespace Secondgen.Admission.Anchored

open Filter OZDIAsym.OddDensity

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

theorem odd_step {y : ℕ → ℝ} (hy : OddRows y) (k : ℕ)
    (ht : ∀ j ≥ k+1, y j = centered j) : y k = centered k := by
  let b (j : ℕ) := ((2*j+2).choose (2*k+1) : ℝ)
  let f (j : ℕ) := b j * y j - b j * centered j
  have hs : HasSum f 0 := by
    have hh := (hy k).2.sub (full_centered k)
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

theorem odd_even_rigidity {y : ℕ → ℝ} (ho : OddRows y)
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

/-- An arithmetic target involving bounded real sequences and rational
coefficients only. The odd rows and eventual even equation select the
actual sequence. The exclusion of a rational coordinate is still required. -/
theorem fixed_iff_no_rational_model (k : ℕ) :
    OutsideQ (Z k) ↔
      ∀ y : ℕ → ℝ, OddRows y → (∃ B : ℝ, ∀ j, |y j| ≤ B) →
        (∀ᶠ j in atTop, y j = forcing j + P y j) →
        ∀ q : ℚ, 1 + y k ≠ (q : ℝ) := by
  have hc (j : ℕ) : |centered j| ≤ centered 0 := by
    simpa [iterateRow] using iterateRow_error 0 j
  have hz : Z k = ((1 + centered k : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_one, centered_Z, add_sub_cancel]
  constructor
  · rintro hout y ho ⟨B, hb⟩ he q hq
    have hy := odd_even_rigidity ho
      ⟨B + centered 0, fun j => (abs_sub _ _).trans (add_le_add (hb j) (hc j))⟩ he
    apply hout q
    rw [hz, ← hy, hq, Complex.ofReal_ratCast]
  · intro h q hq
    apply h centered (fun m => ⟨dyadic_centered m, full_centered m⟩)
      ⟨_, hc⟩ (Eventually.of_forall centered_fixed) q
    apply Complex.ofReal_injective
    rw [← hz, hq, Complex.ofReal_ratCast]

#print axioms odd_even_rigidity
#print axioms fixed_iff_no_rational_model

end Secondgen.Admission.Anchored

end
