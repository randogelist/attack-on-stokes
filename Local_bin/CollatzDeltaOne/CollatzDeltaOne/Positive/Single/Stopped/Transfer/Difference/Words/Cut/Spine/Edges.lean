import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Cut.Spine.Payment
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Cut.Spine.AssembleCut

/-!
Only the first-hit tails remain in the comparison between a direct
word total and a stopped mass. The terms at the two boundary lengths
carry the full terminal legality and safety tests.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
open Finset CollatzUniformPrefixBound CollatzDeltaOne.Positive.Single.Steering
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Filter

def leftEdge (r : ℕ) := 2*(805*r/1000 - radius r)
def rightEdge (r : ℕ) := 2*(805*r/1000 + radius r)

def missed (r j y N : ℕ) :=
  (∑ ℓ ∈ Ioc 0 (leftEdge r), newly (805*r/1000) j y N ℓ) +
    boundary (805*r/1000) j y N (rightEdge r)

theorem missed_nonneg (r j y N : ℕ) : 0 ≤ missed r j y N :=
  add_nonneg (sum_nonneg fun _ _ => newly_nonneg _ _ _ _ _) (boundary_nonneg _ _ _ _ _)

/-- The weighted sum of early first hits plus the weight still below
the required count at the late edge, for each of the two test ranks. -/
def EdgeBound (y : ℕ) : Prop :=
  ∀ r t : ℕ, Nearby r t → ∀ᶠ N : ℕ in atTop,
    missed r t y N ≤ 2 * Real.exp (-5*Real.log r) ∧
    missed r r y N ≤ 2 * Real.exp (-5*Real.log r)

variable {r t N : ℕ}

private theorem sums_to_window (H : Nearby r t) (hN : rightEdge r ≤ N) (j y : ℕ) :
    (∑ i, newly (805*r/1000) j y N (atLength r i)) =
      exactMass j y N - missed r j y N := by
  have hr := (scale_info H.start H.lt.le H.upper).1
  have hs : 0 < 805*r/1000 := by omega
  have hL : leftEdge r ≤ rightEdge r := by unfold leftEdge rightEdge; omega
  have hi : univ.image (atLength r) = Ioc (leftEdge r) (rightEdge r) :=
    (lengths r).image_orderEmbOfFin_univ rfl
  rw [← sum_image (f := newly (805*r/1000) j y N) (atLength r).injective.injOn,hi,
    boundary_sum hL hN, missed, boundary_sum (Nat.zero_le _) (hL.trans hN),boundary_zero hs]
  ring

private theorem down_same {q : ℕ} (z : Fin (3^q)) : downTo q z = z :=
  Fin.ext (Nat.mod_eq_of_lt z.isLt)

theorem window_totals (H : Nearby r t) (y : ℕ) :
    ∀ᶠ N : ℕ in atTop, highTotal H y N = exactMass t y N - missed r t y N ∧
      lowTotal H y N = exactMass r y N - missed r r y N := by
  have hf : ∀ᶠ N : ℕ in atTop, ∀ i, origin r t (atLength r i) ≤ N :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  have ht : 805*r/1000 + remaining r t = t := by
    have := H.lt
    unfold remaining
    omega
  have hr : 805*r/1000 + remaining r r = r := by unfold remaining; omega
  filter_upwards [hf,eventually_ge_atTop (rightEdge r)] with N h hN
  constructor
  · rw [highTotal,← sums_to_window H hN]
    refine sum_congr rfl fun i _ => ?_
    have he := price_first_hit (plan H i) (h i) (le_refl (remaining r t)) y
    simp only [down_same,ht] at he
    exact he
  · rw [lowTotal,← sums_to_window H hN]
    refine sum_congr rfl fun i _ => ?_
    have hq : remaining r r ≤ remaining r t := Nat.sub_le_sub_right H.lt.le _
    have he := price_first_hit (plan H i) (h i) hq y
    rw [hr] at he
    exact he

theorem early_at_left {s L : ℕ} (hs : 0 < s) (hL : L ≤ N) (j y : ℕ) :
    (∑ ℓ ∈ Ioc 0 L, newly s j y N ℓ) =
    ∑ w : Word L, if s ≤ wt w then grow j y (N-L) w else 0 := by
  have he : exactMass j y N = ∑ w : Word L, grow j y (N-L) w := by
    rw [grow_total,Nat.add_sub_of_le hL]
  rw [boundary_sum (Nat.zero_le _) hL,boundary_zero hs,he,boundary,← sum_sub_distrib]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : s ≤ wt w
  · rw [if_neg (not_lt.mpr h),if_pos h,sub_zero]
  · rw [if_pos (lt_of_not_ge h),if_neg h,sub_self]

/-- At each edge only the one-sided tail towards the first hit is needed. -/
def EdgeCounts (y : ℕ) : Prop :=
  ∀ r t : ℕ, Nearby r t → ∀ j : ℕ, (j = r ∨ j = t) →
    ∀ᶠ N : ℕ in atTop,
      (∑ w : Word (leftEdge r),
        if 805*r/1000 ≤ wt w then grow j y (N-leftEdge r) w else 0) ≤
          Real.exp (-5*Real.log r) ∧
      (∑ w : Word (rightEdge r),
        if wt w < 805*r/1000 then grow j y (N-rightEdge r) w else 0) ≤
          Real.exp (-5*Real.log r)

theorem edges_of_counts {y : ℕ} (hw : EdgeCounts y) : EdgeBound y := by
  intro r t H
  have hr := (scale_info H.start H.lt.le H.upper).1
  have hs : 0 < 805*r/1000 := by omega
  filter_upwards [hw r t H t (.inr rfl),hw r t H r (.inl rfl),
    eventually_ge_atTop (leftEdge r)] with N ht hr' hN
  simp only [missed,early_at_left hs hN,two_mul]
  exact ⟨add_le_add ht.1 ht.2,add_le_add hr'.1 hr'.2⟩

private theorem close_exact (r j y : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      |exactMass j y N - stopped y j| ≤ Real.exp (-5*Real.log r) := by
  filter_upwards [Metric.tendsto_nhds.mp (exact_limit j y) _
    (Real.exp_pos (-5*Real.log r))] with N hn
  rw [Real.dist_eq] at hn
  exact hn.le

/-- Two nonnegative omissions enter with opposite signs. Their difference
costs at most two units even when each one has a two-unit allowance. -/
theorem error_of_edges {y : ℕ} (hw : EdgeBound y) (H : Nearby r t) :
    ∀ᶠ N : ℕ in atTop,
      |stopped y t - stopped y r - (highTotal H y N - lowTotal H y N)| ≤
        4 * Real.exp (-5*Real.log r) := by
  filter_upwards [hw r t H, window_totals H y, close_exact r t y, close_exact r r y]
    with N he hw' ht hr
  rw [hw'.1,hw'.2]
  obtain ⟨htl,htu⟩ := abs_le.mp ht
  obtain ⟨hrl,hru⟩ := abs_le.mp hr
  exact abs_le.mpr ⟨by linarith only [htu,hrl,he.2,missed_nonneg r t y N],
    by linarith only [htl,hru,he.1,missed_nonneg r r y N]⟩

theorem cuts_of_edges {y : ℕ} (hd : NC111) (hw : EdgeBound y) : Cuts (stopped y) :=
  fun _ _ hr hlt ht => cutAt_of_error hd ⟨hr,hlt,ht⟩ (error_of_edges hw ⟨hr,hlt,ht⟩)

#print axioms window_totals
#print axioms early_at_left
#print axioms error_of_edges
#print axioms cuts_of_edges
end CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
end
