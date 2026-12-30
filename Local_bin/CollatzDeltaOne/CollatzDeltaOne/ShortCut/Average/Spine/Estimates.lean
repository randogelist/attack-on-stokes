import CollatzDeltaOne.ShortCut.Average.Spine.Reduction
import CollatzDeltaOne.ShortCut.Average.Spine.ProjectionSum

/-! Both finite budgets are proved. The pointwise estimates on stopped
averages and the existence of the initial finite set remain explicit. -/
namespace CollatzDeltaOne.ShortCut.Average
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

def testCost (j : ℕ) : ℝ := 6020 * width (grid j) / ((grid j : ℝ)^11)

private theorem test_comparison (r z : ℝ) (hz : 100 ≤ z) (hr : z ≤ r) :
    6020 * Real.sqrt (r * Real.log r) / r^11 ≤ 1/z - 1/(z+1) := by
  have hp : 0 < r := by linarith
  have hpz : 0 < z := by linarith
  have hw : Real.sqrt (r * Real.log r) ≤ r := by
    have hh : Real.log r ≤ r := by linarith [Real.log_le_sub_one_of_pos hp]
    exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hh hp.le)).trans
      (by rw [← sq, Real.sqrt_sq hp.le])
  have hc : (12040:ℝ) ≤ r^8 := by
    exact le_trans (by norm_num : (12040:ℝ) ≤ 100^8)
      (pow_le_pow_left₀ (by norm_num) (hz.trans hr) 8)
  have he : z * (z+1) ≤ r * (2*r) :=
    mul_le_mul hr (by linarith) (by linarith) hp.le
  rw [show (1:ℝ)/z - 1/(z+1) = 1/(z*(z+1)) by field_simp <;> ring]
  rw [div_le_div_iff₀ (by positivity : (0:ℝ) < r^11)
    (by positivity : 0 < z*(z+1))]
  calc
    _ ≤ 6020 * r * (r * (2*r)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num)) he
        (by positivity) (by positivity)
    _ = 12040 * r^3 := by ring
    _ ≤ r^8 * r^3 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

theorem test_sum (n : ℕ) :
    (∑ j ∈ Finset.range n, testCost j) ≤ (1:ℝ)/100 := by
  have hg : ∀ j, 100+j ≤ grid j := by
    intro j
    induction j with
    | zero => exact grid_large 0
    | succ j ih => have := grid_strict j; omega
  have hs : (∑ j ∈ Finset.range n, testCost j) ≤
      (1:ℝ)/100 - 1/(100+(n:ℝ)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc]
      have hp : 100+(n:ℝ) ≤ grid n := by exact_mod_cast hg n
      have hh : testCost n ≤ 1/(100+(n:ℝ)) - 1/(100+(n:ℝ)+1) :=
        test_comparison (grid n : ℝ) (100+(n:ℝ))
          (le_add_of_nonneg_right (Nat.cast_nonneg _)) hp
      linarith only [ih, hh]
  exact hs.trans (sub_le_self _ (by positivity))

def G (Y : Finset ℕ) := stopped cutDepth Y grid stopRank

/-- Only the concrete estimates needed after choosing one site per
residue. This structure records the remaining hypotheses. -/
structure Estimates (Y : Finset ℕ) : Prop where
  base : (59:ℝ)/100 ≤ G Y 0 firstRank ∧ G Y 0 firstRank ≤ 1
  early : ∀ j, stopRank j ≤ firstRank → G Y j (stopRank j) ≤ 1
  projection : ∀ j, G Y j (stopRank j) ≤ 2 →
    ∀ i, grid j ≤ i → i ≤ grid (j+1) → |G Y j i - G Y j (grid j)| ≤ projectionCost j
  increment : ∀ j, G Y j (grid (j+1)) - G Y (j+1) (grid (j+1)) ≤ testCost j

/-- Positive base mass precludes the empty set, even with totalized division. -/
theorem Estimates.sites {Y : Finset ℕ} (H : Estimates Y) : Y.Nonempty := by
  by_contra he
  have hz : Y = ∅ := by
    ext y
    have hn : y ∉ Y := fun hy => he ⟨y,hy⟩
    simp [hn]
  have hu : G Y 0 firstRank ≤ 0 := by
    rw [hz]
    unfold G stopped
    apply csSup_le (Set.range_nonempty _)
    rintro z ⟨m,rfl⟩
    simp [meanThrough]
  exact (not_le_of_gt (show (0:ℝ) < 59/100 by norm_num)) (H.base.1.trans hu)

theorem strips_of_estimates {Y : Finset ℕ} (H : Estimates Y) :
    StripBound cutDepth firstRank := by
  have hs : CheckpointBounds grid stopRank
      (fun j => G Y j (stopRank j)) (fun j => G Y j (grid j))
      (G Y) projectionCost testCost := by
    refine ⟨grid_strict, stop_before, fun _ => rfl, fun _ => rfl,
      H.base, H.early, ?_, H.projection, ?_, projection_sum, test_sum⟩
    · intro a j haj ha _
      have h6 : 6 ≤ stopRank j := (show 6 ≤ grid a by have := grid_large a; omega).trans ha
      exact drop_tests cutDepth Y H.sites grid stopRank haj.le h6
    · intro j
      refine ⟨sub_nonneg.mpr ?_, H.increment j⟩
      have h6 : 6 ≤ grid (j+1) := by have := grid_large (j+1); omega
      exact drop_tests cutDepth Y H.sites grid stopRank (Nat.le_succ j) h6
  exact concrete_strips (s := cutDepth) (k₀ := firstRank) (Y := Y)
    (r := grid) (h := stopRank) (b := projectionCost) (c := testCost)
    H.sites (show grid 0 ≤ firstRank from le_rfl)
    (by unfold firstRank; norm_num) hs

end
end CollatzDeltaOne.ShortCut.Average
