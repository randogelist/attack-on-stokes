import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Cut.Spine.NC113
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.main
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Cut.Spine.Coarsen
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Cut.Spine.RowsAt

/-!
Comparison at one fixed site. Both levels read the very same words
of one finite horizon N. The coarse term reduces their offsets and
weights the fibers with the coarser normalizing constant.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
open Finset CollatzUniformPrefixBound CollatzDeltaOne.Positive.Single.Steering
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Filter Topology

structure Nearby (r t : ℕ) : Prop where
  start : Real.exp shifted ≤ (r:ℝ)
  lt : r < t
  upper : 100*t ≤ 101*r

def atLength (r : ℕ) : Fin (lengths r).card ↪o ℕ := (lengths r).orderEmbOfFin rfl

variable {r t : ℕ}

theorem length_min (H : Nearby r t) (i : Fin (lengths r).card) :
    321*r ≤ 200 * atLength r i :=
  window_lower H.start ((lengths r).orderEmbOfFin_mem rfl i)

def plan (H : Nearby r t) (i : Fin (lengths r).card) : Aligned r t (atLength r i) :=
  aligned H.start H.lt.le H.upper _

def beyond (r t N : ℕ) (i : Fin (lengths r).card) :=
  N - origin r t (atLength r i)

def weightsAt (r t y N : ℕ) (i : Fin (lengths r).card) :=
  outerAt r t y (atLength r i) (beyond r t N i)

theorem weight_range (H : Nearby r t) (y N : ℕ) (i : Fin (lengths r).card)
    (z : Fin (3^(remaining r t))) :
    0 ≤ weightsAt r t y N i z ∧ weightsAt r t y N i z ≤ 8 :=
  outer_bound (s := 805*r/1000) (q := remaining r t) (y := y)
    (firstHit (ℓ := atLength r i) (805*r/1000)) (fun _ => 1)
    (fun _ => ⟨zero_le_one,le_rfl⟩) (outer_length H.lt.le H.upper (length_min H i))
    ((phasePerm (remaining r t)
      (beyond r t N i + rowBits r t (atLength r i))).symm z)

theorem weight_total (H : Nearby r t) (y N : ℕ) :
    (∑ i, residueMean (weightsAt r t y N i)) ≤ 1001/1000 * stopped y (805*r/1000) := by
  have hr : 2000 ≤ r := le_trans (by decide : 2000 ≤ 100000)
    (scale_info H.start H.lt.le H.upper).1
  refine le_trans (le_of_eq ?_) (outer_sum (q := remaining r t) (y := y) hr
    (atLength r) (atLength r).injective (length_min H)
    (fun i => firstHit (ℓ := atLength r i) (805*r/1000)) (fun _ _ _ h => h)
    (fun _ _ => 1) (fun _ _ => le_rfl))
  refine sum_congr rfl fun i _ => ?_
  unfold residueMean weightsAt outerAt
  rw [Equiv.sum_comp]

def highTotal (H : Nearby r t) (y N : ℕ) : ℝ :=
  ∑ i, residueMean (fun z => weightsAt r t y N i z *
    densityAt (plan H i) (beyond r t N i) (remaining r t) z)

def lowTotal (H : Nearby r t) (y N : ℕ) : ℝ :=
  ∑ i, residueMean (fun z => weightsAt r t y N i z *
    densityAt (plan H i) (beyond r t N i) (remaining r r) (cutMap r t H.lt.le z))

theorem window_difference (H : Nearby r t) (y N : ℕ) :
    highTotal H y N - lowTotal H y N =
    ∑ i, residueMean (fun z => weightsAt r t y N i z *
      mask (cutSubgroup r t H.lt.le) (fun u =>
        lawDensity (alpha r t (atLength r i) (beyond r t N i))
          (beta r t (atLength r i) (beyond r t N i)) u +
          loss (plan H i) (beyond r t N i) u) z) := by
  unfold highTotal lowTotal
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← density_split (plan H i) (beyond r t N i)]
  unfold residueMean
  rw [← sub_div,← sum_sub_distrib]
  refine congrArg (fun x : ℝ => x / ((3^(remaining r t) : ℕ):ℝ)) ?_
  refine sum_congr rfl fun z _ => ?_
  unfold densityAt
  rw [raw_mask, mul_sub]

/-- At fixed ranks the retained lengths, characters and counts form
finite sets. One common horizon works for every row of the cut. -/
theorem simultaneous_decay (hd : NC111) (H : Nearby r t) :
    ∀ᶠ N : ℕ in atTop, ∀ i, ∀ χ, passes (cutSubgroup r t H.lt.le) χ → ∀ b,
      ‖spectrum (beta r t (atLength r i) (beyond r t N i) b) χ‖ ≤
        Real.exp (-Reserve.a (Real.log r)) := by
  apply eventually_all.mpr
  intro i
  have ht : Tendsto (fun N => beyond r t N i) atTop atTop := by
    refine tendsto_atTop.2 fun D => ?_
    filter_upwards [eventually_ge_atTop (D + origin r t (atLength r i))] with N hN
    unfold beyond
    omega
  exact ht.eventually (row_decay hd H.start H.lt.le H.upper (plan H i))

/-- The outstanding length comparison. Both completed masses use
the same threshold t. A margin of half a unit per level is left for
taking the finite-horizon limits. This also requires identifying
the retained first-hit payments with the direct word sums above. -/
def WindowEstimate (y : ℕ) : Prop :=
  ∀ r t : ℕ, ∀ H : Nearby r t, ∀ᶠ N : ℕ in atTop,
    |completedMass t t y N - highTotal H y N| ≤ 3/2 * Real.exp (-5*Real.log r) ∧
    |completedMass t r y N - lowTotal H y N| ≤ 3/2 * Real.exp (-5*Real.log r)

private theorem half_unit {j : ℕ} (hj : j ≤ t) (r y : ℕ) :
    ∀ᶠ N : ℕ in atTop, |completedMass t j y N - stopped y j| ≤
      Real.exp (-5*Real.log r)/2 := by
  have he : 0 < Real.exp (-5*Real.log r) / 2 := by positivity
  filter_upwards [Metric.tendsto_nhds.mp (completed_limit hj y) _ he] with N hN
  rw [Real.dist_eq] at hN
  exact hN.le

theorem window_error {y : ℕ} (hw : WindowEstimate y) (H : Nearby r t) :
    ∀ᶠ N : ℕ in atTop,
      |stopped y t - stopped y r - (highTotal H y N - lowTotal H y N)| ≤
        4 * Real.exp (-5*Real.log r) := by
  filter_upwards [hw r t H, half_unit (le_refl t) r y, half_unit H.lt.le r y]
    with N hn ht hr
  obtain ⟨hl,hu⟩ := abs_le.mp hn.1
  obtain ⟨hl',hu'⟩ := abs_le.mp hn.2
  obtain ⟨htl,htu⟩ := abs_le.mp ht
  obtain ⟨hrl,hru⟩ := abs_le.mp hr
  exact abs_le.mpr ⟨by linarith only [hl,hu',htu,hrl],by linarith only [hu,hl',htl,hru]⟩

theorem cutAt_of_error {y : ℕ} (hd : NC111) (H : Nearby r t)
    (hw : ∀ᶠ N : ℕ in atTop,
      |stopped y t - stopped y r - (highTotal H y N - lowTotal H y N)| ≤
        4 * Real.exp (-5*Real.log r)) :
    CutAt r t (stopped y) := by
  obtain ⟨N,hs,he⟩ := ((simultaneous_decay hd H).and hw).exists
  rw [window_difference H y N] at he
  refine ⟨(lengths r).card,keys r t,cutSubgroup r t H.lt.le,weightsAt r t y N,
    fun i => loss (plan H i) (beyond r t N i),
    fun i => alpha r t (atLength r i) (beyond r t N i),
    fun i => beta r t (atLength r i) (beyond r t N i),
    window_card H.start,weight_range H y N,weight_total H y N,
    fun i => prefix_actual H.start H.lt.le H.upper (plan H i) (beyond r t N i),
    hs,?_,?_,he⟩
  · exact fun i => (loss_actual H.start H.lt.le H.upper (plan H i) (beyond r t N i)).1
  · exact fun i => (loss_actual H.start H.lt.le H.upper (plan H i) (beyond r t N i)).2

theorem cutAt_of_estimates {y : ℕ} (hd : NC111) (hw : WindowEstimate y) (H : Nearby r t) :
    CutAt r t (stopped y) :=
  cutAt_of_error hd H (window_error hw H)

theorem cuts_of_estimates {y : ℕ} (hd : NC111) (hw : WindowEstimate y) :
    Cuts (stopped y) :=
  fun _ _ hr hlt ht => cutAt_of_estimates hd hw ⟨hr,hlt,ht⟩

theorem nc113_of_cuts {y : ℕ} (h : Cuts (stopped y)) : NC113 (stopped y) :=
  nc113_of_local (local_of_pairing (stopped_nonneg y)
    (pairing_of_fourier (fourier_of_masked (masked_of_cuts (stopped_nonneg y) h))))

#print axioms nc113_of_cuts
#print axioms weight_total
#print axioms window_difference
#print axioms simultaneous_decay
#print axioms cuts_of_estimates
end CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
end
