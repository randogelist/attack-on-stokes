import HLChan.Composite194.Spine.Representative
import HLChan.Composite194.Spine.RationalRow
import HLChan.Composite194.Spine.Quotient

/-!
The unrestricted crossing residual gives a second, purely arithmetic
test. Its comparison with Chan's moment uses only the native uniform
defect estimate and the preceding elementary approximation lemmas.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.Composite194

def crossingValues (k : ℕ) : CellValues := fun t _ z =>
  -ratResidual k (t ^ 2) (representative t z)

def CrossingAt (k : ℕ) : Prop := QuotientBound k (cellEnergy k (crossingValues k))

def CROSSING_GRID : Prop := ∀ k : ℕ, 2 ≤ k → CrossingAt k

variable {k : ℕ}

theorem cell_quotient (hk : 2 ≤ k) (U : CellValues) :
    QuotientBound k (cellEnergy k U) ↔ GridAt k (extendQ k U) :=
  quotient_iff_grid _ _ (fun t B _ _ => cellEnergy_cast hk U t B)

theorem one_le_length {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (he : 0 < ε) :
    1 ≤ ((t : ℝ) ^ 2) ^ (1 + ε) := by
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  exact Real.one_le_rpow (one_le_pow₀ ht') (by positivity)

private theorem round_defect {a b c L : ℝ} (hl : 1 ≤ L)
    (h : (a + b) ^ 2 ≤ 36 * L) (e : |c - b| ≤ 1) :
    (a - -c) ^ 2 ≤ 74 * L := by
  have hsq : (c - b) ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) e 2
  nlinarith only [hl, h, hsq, sq_nonneg ((a + b) - (c - b))]

theorem crossing_at_representatives (hk : 2 ≤ k) :
    GridAt k (diff (repRaw k) (extendQ k (crossingValues k))) := by
  refine grid_of_pointwise (D := 74) (by norm_num) ?_
  intro ε he
  filter_upwards [eventual_squares (ChanEndpoints.uniform_bounds k hk ε he),
    eventually_ge_atTop (2 : ℕ)] with t hu ht
  intro B _ hb s _
  unfold diff repRaw extendQ
  by_cases hm : s ∈ (tickets k t B).image (pack t)
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hm
    have hm' := box_mono k hb (representative_mem hk hw)
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hm'
    have hdef := (hu _ hsub hcard).1
    unfold ChanEndpoints.squareDefect ChanEndpoints.defect at hdef
    rw [Nat.cast_pow] at hdef
    rw [spread_pack _ hw, spread_pack _ hw, crossingValues, Rat.cast_neg]
    exact round_defect (one_le_length ht he) hdef (ratResidual_error hk (by nlinarith) hm')
  · rw [spread_outside _ hm, spread_outside _ hm, sub_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity

theorem grid_chain {u v w : ArrayRow}
    (hu : GridAt k (diff u v)) (hv : GridAt k (diff v w)) : GridAt k (diff u w) := by
  refine grid_combine hu hv ?_
  intro t B s _
  unfold diff
  nlinarith only [sq_nonneg ((u t B s - v t B s) - (v t B s - w t B s))]

theorem crossing_transfer (hk : 2 ≤ k) :
    GridAt k (diff squareRaw (extendQ k (crossingValues k))) :=
  grid_chain (representative_transfer hk) (crossing_at_representatives hk)

theorem crossing_iff_chan_order (hk : 2 ≤ k) : CrossingAt k ↔ ChanAt k :=
  (cell_quotient hk (crossingValues k)).trans
    ((grid_iff_of_diff (crossing_transfer hk)).symm.trans (grid_iff_chan hk))

/-- This equivalence has no auxiliary analytic parameters. -/
theorem crossing_iff_chan : CROSSING_GRID ↔ CX_CHAN_MS := by
  constructor
  · intro h k hk
    exact (crossing_iff_chan_order hk).mp (h k hk)
  · intro h k hk
    exact (crossing_iff_chan_order hk).mpr (h k hk)

end MasterPackage.HardyLittlewood.Composite194
