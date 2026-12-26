import HLChan.Composite194.Spine.CrossingTest
import HLChan.Composite194.Spine.PrimePowers
import HLChan.Composite194.Spine.RoughDomination
import HLChan.Composite194.Spine.CrossingSize

/-!
Restrict the crossing sum to starts admitting a composite entry with
at least two distinct prime divisors. The smooth centering sum and the
finite Euler product are unchanged. Each start is counted only once.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.Composite194

open ChanEndpoints

def eligible (s : Finset ℕ) (n : ℕ) : Finset ℕ :=
  s.filter (fun i => 2 ≤ (n + 1 + i).primeFactors.card)

def selectedAnchor (s : Finset ℕ) (n : ℕ) : ℕ := n + 1 + leastOf (eligible s n)

def crossingTerm (k x : ℕ) (s : Finset ℕ) (n : ℕ) : ℚ :=
  ratWeight (rowPrecision k x) s x n * ratCrossing (cut x) (tupleProduct s n)

def compositeTerm (k x : ℕ) (s : Finset ℕ) (n : ℕ) : ℚ :=
  if (eligible s n).Nonempty then crossingTerm k x s n else 0

def compositeResidual (k x : ℕ) (s : Finset ℕ) : ℚ :=
  (∑ n ∈ Finset.Icc 1 x, compositeTerm k x s n) -
    (∑ n ∈ Finset.Icc 1 x, ratWeight (rowPrecision k x) s x n) * ratSmallMain s x +
      (x : ℚ) * ratLocalMain s x

def discarded (k x : ℕ) (s : Finset ℕ) (n : ℕ) : ℚ :=
  crossingTerm k x s n - compositeTerm k x s n

theorem composite_support {k x n : ℕ} {s : Finset ℕ}
    (h : compositeTerm k x s n ≠ 0) :
    cut x < n ∧ leastOf (eligible s n) ∈ s ∧ 2 ≤ (selectedAnchor s n).primeFactors.card := by
  have hn : cut x < n := by
    by_contra hn
    apply h
    simp [compositeTerm, crossingTerm, ratWeight, hn]
  have he : (eligible s n).Nonempty := by
    by_contra he
    exact h (if_neg he)
  have hi : leastOf (eligible s n) ∈ eligible s n := by
    rw [leastOf, dif_pos he]
    exact Finset.min'_mem _ _
  exact ⟨hn, Finset.mem_filter.mp hi⟩

theorem composite_difference (k x : ℕ) (s : Finset ℕ) :
    ratResidual k x s - compositeResidual k x s =
      ∑ n ∈ Finset.Icc 1 x, discarded k x s n := by
  unfold ratResidual compositeResidual discarded crossingTerm
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- Charge an omitted term to the nonnegative difference already bounded
by the project's prime-power estimate. This also covers several powers
in the same tuple without counting the tuple more than once. -/
private theorem discarded_point {k x n : ℕ} {s : Finset ℕ} {U : ℝ}
    (hs : s ∈ box k x) (hn : n ∈ Finset.Icc 1 x)
    (hu : |(crossingTerm k x s n : ℝ)| ≤ U) :
    gain k * |(discarded k x s n : ℝ)| ≤
      ((ShiftPattern.mk s).toAffineSystem.mangoldtProduct (n + 1) - roughWeight s x n) * U := by
  have hnneg := mul_nonneg (sub_nonneg.mpr (rough_dominated hs hn))
    ((abs_nonneg _).trans hu)
  by_cases he : (eligible s n).Nonempty
  · simpa only [discarded, compositeTerm, if_pos he, sub_self, Rat.cast_zero, abs_zero,
      mul_zero] using hnneg
  have hsmall : ∀ i ∈ s, (n + 1 + i).primeFactors.card < 2 := by
    intro i hi
    exact lt_of_not_ge (fun h => he ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩⟩)
  rw [discarded, compositeTerm, if_neg he, sub_zero]
  by_cases hr : roughWeight s x n = 0
  · rw [hr, sub_zero]
    have hlow := product_lower_of_single (Finset.mem_Icc.mp hn).1
      (Finset.mem_powersetCard.mp hs).2 hsmall
    exact mul_le_mul hlow hu (abs_nonneg _) ((gain_pos k).le.trans hlow)
  · rw [crossingTerm, crossing_vanishes_on_rough s x n hr, mul_zero,
      Rat.cast_zero, abs_zero, mul_zero]
    exact hnneg

private theorem discarded_sum {k x : ℕ} {s : Finset ℕ} {U : ℝ}
    (hs : s ∈ box k x) (hu : ∀ n ∈ Finset.Icc 1 x, |(crossingTerm k x s n : ℝ)| ≤ U) :
    gain k * |(ratResidual k x s : ℝ) - (compositeResidual k x s : ℝ)| ≤
      ((∑ n ∈ Finset.Icc 1 x, (ShiftPattern.mk s).toAffineSystem.mangoldtProduct (n + 1)) -
       (∑ n ∈ Finset.Icc 1 x, roughWeight s x n)) * U := by
  have hc : ((∑ n ∈ Finset.Icc 1 x, discarded k x s n : ℚ) : ℝ) =
      ∑ n ∈ Finset.Icc 1 x, (discarded k x s n : ℝ) :=
    map_sum (Rat.castHom ℝ) (discarded k x s) _
  rw [← Rat.cast_sub, composite_difference, hc]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (gain_pos k).le).trans ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_le_sum fun n hn => discarded_point hs hn (hu n hn)

theorem discarded_uniform (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ s ∈ box k x,
      ((ratResidual k x s : ℝ) - (compositeResidual k x s : ℝ)) ^ 2 ≤
        (1 / gain k ^ 2) * (x : ℝ) ^ (1 + ε) := by
  let δ := ε / 4
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [crossing_size_uniform k hk δ hd, rough_uniform k hk δ hd,
    eventually_ge_atTop (1 : ℕ)] with x hc hr hx
  intro s hs
  have hx0 : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x from hx)
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
  have h := (discarded_sum hs (hc s hs)).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hr s hsub hcard))
      (Real.rpow_nonneg hx0.le δ))
  rw [← Real.rpow_add hx0] at h
  have hg := gain_pos k
  have h2 := pow_le_pow_left₀ (mul_nonneg hg.le (abs_nonneg _)) h 2
  rw [mul_pow, sq_abs, ← Real.rpow_mul_natCast hx0.le,
    show ((1 / 2 : ℝ) + δ + δ) * ((2 : ℕ) : ℝ) = 1 + ε by
      unfold δ; push_cast; ring] at h2
  rw [one_div, inv_mul_eq_div]
  exact (le_div_iff₀ (pow_pos hg 2)).mpr (by rw [mul_comm]; exact h2)

def compositeValues (k : ℕ) : CellValues := fun t _ z =>
  -compositeResidual k (t ^ 2) (representative t z)

def CompositeAt (k : ℕ) : Prop := QuotientBound k (cellEnergy k (compositeValues k))

/-- The selected entry can depend on the start and the tuple. -/
def COMPOSITE_CROSSING : Prop := ∀ k : ℕ, 2 ≤ k → CompositeAt k

theorem removal_transfer {k : ℕ} (hk : 2 ≤ k) :
    GridAt k (diff (extendQ k (crossingValues k)) (extendQ k (compositeValues k))) := by
  have hg := gain_pos k
  refine grid_of_pointwise (D := 1 / gain k ^ 2) (by positivity) ?_
  intro ε he
  filter_upwards [eventual_squares (discarded_uniform k hk ε he)] with t hu
  intro B _ hb s _
  unfold diff extendQ
  by_cases hm : s ∈ (tickets k t B).image (pack t)
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hm
    have hu' := hu _ (box_mono k hb (representative_mem hk hw))
    rw [Nat.cast_pow] at hu'
    rw [spread_pack _ hw, spread_pack _ hw, crossingValues, compositeValues,
      Rat.cast_neg, Rat.cast_neg]
    exact le_trans (le_of_eq (by ring)) hu'
  · rw [spread_outside _ hm, spread_outside _ hm, sub_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity

theorem composite_iff_crossing_order {k : ℕ} (hk : 2 ≤ k) :
    CompositeAt k ↔ CrossingAt k :=
  (cell_quotient hk (compositeValues k)).trans
    ((grid_iff_of_diff (removal_transfer hk)).symm.trans (cell_quotient hk (crossingValues k)).symm)

theorem composite_iff_crossing : COMPOSITE_CROSSING ↔ CROSSING_GRID :=
  ⟨fun h k hk => (composite_iff_crossing_order hk).mp (h k hk),
   fun h k hk => (composite_iff_crossing_order hk).mpr (h k hk)⟩

theorem composite_iff_chan_order {k : ℕ} (hk : 2 ≤ k) :
    CompositeAt k ↔ ChanAt k :=
  (composite_iff_crossing_order hk).trans (crossing_iff_chan_order hk)

theorem composite_transfer {k : ℕ} (hk : 2 ≤ k) :
    GridAt k (diff squareRaw (extendQ k (compositeValues k))) :=
  grid_chain (crossing_transfer hk) (removal_transfer hk)

theorem CROSSING_GRID_IFF_WX01 : CROSSING_GRID ↔ ChanEndpoints.WX01 :=
  crossing_iff_chan.trans ChanEndpoints.CX_CHAN_MS_IFF_WX01

/-- All arithmetic tests in this statement use only finite rational sums,
natural powers and cleared denominators. -/
theorem COMPOSITE_CROSSING_IFF_WX01 : COMPOSITE_CROSSING ↔ ChanEndpoints.WX01 :=
  composite_iff_crossing.trans CROSSING_GRID_IFF_WX01

/-- A single arithmetic premise, with a start-dependent composite anchor. -/
theorem HARDY_LITTLEWOOD_OF_COMPOSITE_CROSSING (h : COMPOSITE_CROSSING) :
    ShiftPattern.HardyLittlewoodFixedShiftConjecture ∧ PrimeTupleAsymptotic :=
  ChanEndpoints.HARDY_LITTLEWOOD_OF_WX01 (COMPOSITE_CROSSING_IFF_WX01.mp h)

#print axioms COMPOSITE_CROSSING_IFF_WX01
#print axioms HARDY_LITTLEWOOD_OF_COMPOSITE_CROSSING

end MasterPackage.HardyLittlewood.Composite194
