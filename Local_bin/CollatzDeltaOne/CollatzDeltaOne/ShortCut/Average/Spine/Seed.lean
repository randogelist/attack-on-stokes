import CollatzDeltaOne.ShortCut.Average.Spine.WordMass
import CollatzDeltaOne.ShortCut.Average.Spine.Grid

/-! A sufficient base inequality using just a finite count with integer tests.
The truncation is strict at 8q. The time radius 2^25 is smaller than the
initial allowed real radius, and the offset test is exact. -/
namespace CollatzDeltaOne.ShortCut.Average
open Finset CollatzAP CollatzUniformPrefixBound
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

def radius : ℕ := 2^25

def integerTest (b t a : ℕ) : Prop :=
  ∃ p ∈ range (t+1), b ≤ reverseCount t a p ∧
    (∀ d ∈ range p, reverseCount t a d < b) ∧
    p ≤ 2*b + radius ∧ 2*b ≤ p + radius ∧
    offset (parityWord p (orbit (t-p) a)) ≤ 8 * 2^p

def seedWords (b k t : ℕ) : Finset (Word t) :=
  (hitWords t k).filter (fun w => ∃ a ∈ range (2^t),
    parityWord t a = w ∧ integerTest b t a)

/-- Each first hit of length t has 2^(m-t) continuations through length m. -/
def seedWeight (b k m : ℕ) : ℕ :=
  ∑ t ∈ Ico k m, (seedWords b k t).card * 2^(m-t)

def SeedCount : Prop :=
  59 * 2^(8*firstRank) ≤ 100 * seedWeight (stopRank 0) firstRank (8*firstRank)

private theorem radius_le : (radius : ℝ) ≤ 100 * width (grid 0) := by
  have hh : (1:ℝ) ≤ Real.log (firstRank : ℝ) := by linarith only [log_firstRank]
  have hl : (firstRank : ℝ) ≤ (firstRank : ℝ) * Real.log (firstRank : ℝ) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) hh
  change (radius : ℝ) ≤ 100 * Real.sqrt ((firstRank : ℝ) * Real.log (firstRank : ℝ))
  have hs : (radius : ℝ) / 100 ≤ Real.sqrt (firstRank : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    norm_num [firstRank, radius]
  have he := hs.trans (Real.sqrt_le_sqrt hl)
  linarith only [he]

private theorem integerTest_passes {t a : ℕ} (ht : integerTest (stopRank 0) t a) :
    tests grid stopRank 0 t a := by
  obtain ⟨p,hp,hb,hmin,hu,hl,hz⟩ := ht
  have hpt : p ≤ t := Nat.lt_succ_iff.mp (mem_range.mp hp)
  have he : stop t a (stopRank 0) = p := by
    let S := {i : ℕ | i ≤ t ∧ stopRank 0 ≤ reverseCount t a i}
    have hm : p ∈ S := ⟨hpt,hb⟩
    change sInf S = p
    refine le_antisymm (Nat.sInf_le hm) ?_
    have hi : sInf S ∈ S := Nat.sInf_mem (show S.Nonempty from ⟨p,hm⟩)
    exact le_of_not_gt fun h => (not_lt_of_ge hi.2) (hmin _ (mem_range.mpr h))
  unfold tests
  rw [he]
  refine ⟨?_,?_,fun i hi => (Nat.not_lt_zero i hi).elim⟩
  · refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (2:ℝ)^p)
    rw [translation_scaled a hpt]
    exact_mod_cast hz
  · have hu' : (p : ℝ) ≤ 2*(stopRank 0 : ℝ) + (radius : ℝ) := by exact_mod_cast hu
    have hl' : 2*(stopRank 0 : ℝ) ≤ (p : ℝ) + (radius : ℝ) := by exact_mod_cast hl
    refine le_trans (abs_le.mpr ?_) radius_le
    constructor <;> linarith only [hl',hu']

theorem seed_subset (k t : ℕ) :
    seedWords (stopRank 0) k t ⊆ testedHits grid stopRank 0 k t := by
  intro w hw
  obtain ⟨hm,a,ha,he,hpass⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨hm,a,ha,he,integerTest_passes hpass⟩

private theorem seed_scale (b k m : ℕ) :
    (seedWeight b k m : ℝ) / (2:ℝ)^m =
      ∑ t ∈ Ico k m, ((seedWords b k t).card : ℝ) / (2:ℝ)^t := by
  unfold seedWeight
  rw [Nat.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun t ht => ?_
  have hp : (2:ℝ)^m = 2^(m-t) * 2^t := by
    rw [← pow_add, Nat.sub_add_cancel (mem_Ico.mp ht).2.le]
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hp]
  field_simp <;> ring

private theorem tested_lower (k m : ℕ)
    (hb : 59 * 2^m ≤ 100 * seedWeight (stopRank 0) k m) :
    (59:ℝ)/100 ≤ ∑ t ∈ Ico k m, ((testedHits grid stopRank 0 k t).card : ℝ) / 2^t := by
  have hc : (59:ℝ) * 2^m ≤ 100 * (seedWeight (stopRank 0) k m : ℝ) := by
    exact_mod_cast hb
  calc
    _ ≤ (seedWeight (stopRank 0) k m : ℝ) / (2:ℝ)^m := by
      rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 100) (by positivity), mul_comm _ (100:ℝ)]
      exact hc
    _ = _ := seed_scale _ _ _
    _ ≤ _ := by
      refine sum_le_sum fun t _ => div_le_div_of_nonneg_right ?_ (by positivity)
      exact Nat.cast_le.mpr (card_le_card (seed_subset k t))

theorem firstRank_pos : 0 < firstRank := by unfold firstRank; norm_num

theorem Representatives.base_bounds {Y : Finset ℕ} {s : ℕ}
    (H : Representatives Y firstRank) (hs : Y ⊆ Inverse.layer s) (hb : SeedCount) :
    (59:ℝ)/100 ≤ stopped s Y grid stopRank 0 firstRank ∧
      stopped s Y grid stopRank 0 firstRank ≤ 1 := by
  have hu := H.stopped_bounds s grid stopRank 0 firstRank firstRank_pos le_rfl
  refine ⟨le_trans ?_ (hu.1 (8*firstRank)),hu.2⟩
  rw [H.mean_tested hs firstRank_pos]
  exact tested_lower firstRank (8*firstRank) hb

end
end CollatzDeltaOne.ShortCut.Average
