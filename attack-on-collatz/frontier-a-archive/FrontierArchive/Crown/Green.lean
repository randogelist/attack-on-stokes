import FrontierArchive.Crown.Trees

/-!
Finite and all-depth half-height Green bounds for actual shortcut predecessors.
The all-depth quantity is the supremum of its finite-depth partial sums.
-/

open scoped BigOperators

noncomputable section

namespace CollatzHalfHeight

theorem invOp_smul (c : ℝ) (f : ℕ → ℝ) (m : ℕ) :
    invOp (fun n => c * f n) m = c * invOp f m := by
  unfold invOp
  split_ifs <;> ring

theorem treeMass_nonneg (t m : ℕ) : 0 ≤ treeMass t m := by
  induction t generalizing m with
  | zero => rw [treeMass_zero]; exact Real.sqrt_nonneg _
  | succ t ih =>
      rw [treeMass_succ]
      unfold invOp
      split_ifs
      · exact add_nonneg (ih _) (ih _)
      · simpa only [add_zero] using ih (2 * m)

theorem treeMass_le (t m : ℕ) :
    treeMass t m ≤ (40 / 21 : ℝ) ^ t * W m := by
  induction t generalizing m with
  | zero => simpa only [treeMass_zero, pow_zero, one_mul] using sqrt_le_W m
  | succ t ih =>
      have hc : invOp W m ≤ (40 / 21 : ℝ) * W m := by
        have h := HALF_HEIGHT_CONTRACTION m
        linarith
      calc
        treeMass (t + 1) m = invOp (treeMass t) m := treeMass_succ t m
        _ ≤ invOp (fun n => (40 / 21 : ℝ) ^ t * W n) m := invOp_mono ih m
        _ = (40 / 21 : ℝ) ^ t * invOp W m := invOp_smul _ _ _
        _ ≤ (40 / 21 : ℝ) ^ t * ((40 / 21 : ℝ) * W m) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
        _ = (40 / 21 : ℝ) ^ (t + 1) * W m := by rw [pow_succ]; ring

theorem discounted_treeMass_le (t m : ℕ) :
    (1 / 2 : ℝ) ^ t * treeMass t m ≤ (20 / 21 : ℝ) ^ t * W m := by
  calc
    (1 / 2 : ℝ) ^ t * treeMass t m ≤
        (1 / 2 : ℝ) ^ t * ((40 / 21 : ℝ) ^ t * W m) :=
      mul_le_mul_of_nonneg_left (treeMass_le t m) (by positivity)
    _ = (20 / 21 : ℝ) ^ t * W m := by
      rw [← mul_assoc, ← mul_pow]
      norm_num

/-- Sum of discounted inverse-fibre masses at depths strictly below `N`. -/
def green (N m : ℕ) : ℝ :=
  ∑ t ∈ Finset.range N, (1 / 2 : ℝ) ^ t * treeMass t m

theorem green_nonneg (N m : ℕ) : 0 ≤ green N m := by
  unfold green
  exact Finset.sum_nonneg (fun t _ => mul_nonneg (by positivity) (treeMass_nonneg t m))

/-- The finite geometric remainder is retained explicitly. -/
theorem green_le_geometric (N m : ℕ) :
    green N m ≤ 21 * (1 - (20 / 21 : ℝ) ^ N) * W m := by
  induction N with
  | zero => simp [green]
  | succ N ih =>
      have hstep : green (N + 1) m =
          green N m + (1 / 2 : ℝ) ^ N * treeMass N m := by
        exact Finset.sum_range_succ _ _
      rw [hstep]
      calc
        green N m + (1 / 2 : ℝ) ^ N * treeMass N m ≤
            21 * (1 - (20 / 21 : ℝ) ^ N) * W m +
              (20 / 21 : ℝ) ^ N * W m :=
          add_le_add ih (discounted_treeMass_le N m)
        _ = 21 * (1 - (20 / 21 : ℝ) ^ (N + 1)) * W m := by
          rw [pow_succ]
          ring

theorem green_le_twentyOne_W (N m : ℕ) : green N m ≤ 21 * W m := by
  have h := green_le_geometric N m
  have hprod : 0 ≤ (20 / 21 : ℝ) ^ N * W m :=
    mul_nonneg (by positivity) (W_nonneg m)
  nlinarith

theorem green_le_eightyFour_sqrt (N m : ℕ) :
    green N m ≤ 84 * Real.sqrt (m : ℝ) := by
  have h := green_le_twentyOne_W N m
  have hw := W_le_four_sqrt m
  linarith

theorem green_mono (m : ℕ) : Monotone (fun N => green N m) := by
  apply monotone_nat_of_le_succ
  intro N
  have hstep : green (N + 1) m =
      green N m + (1 / 2 : ℝ) ^ N * treeMass N m :=
    Finset.sum_range_succ _ _
  rw [hstep]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (treeMass_nonneg N m))

/-- All depths, defined as the supremum of nonnegative finite partial sums. -/
def allDepthGreen (m : ℕ) : ℝ := ⨆ N : ℕ, green N m

theorem green_le_allDepthGreen (N m : ℕ) : green N m ≤ allDepthGreen m := by
  have hb : BddAbove (Set.range (fun K : ℕ => green K m)) :=
    ⟨84 * Real.sqrt (m : ℝ), by
    rintro _ ⟨K, rfl⟩
    exact green_le_eightyFour_sqrt K m⟩
  exact le_ciSup hb N

theorem HALF_HEIGHT_GREEN_BOUND (m : ℕ) :
    allDepthGreen m ≤ 84 * Real.sqrt (m : ℝ) := by
  exact ciSup_le (fun N => green_le_eightyFour_sqrt N m)

theorem HALF_HEIGHT_NORMALIZED_GREEN_BOUND {m : ℕ} (hm : 0 < m) :
    allDepthGreen m / Real.sqrt (m : ℝ) ≤ 84 := by
  have hs : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  exact (div_le_iff₀ hs).mpr (HALF_HEIGHT_GREEN_BOUND m)

end CollatzHalfHeight
