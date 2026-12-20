import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.TailEstimate

/-! Finite tests for the Hardy defect. An upper energy bound is enough
for sufficiency. Exact scalar energy supplies the reverse approximation. -/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge

open Filter
open scoped Topology

def basePrefix (L : ℕ) : ℝ := ∑ k ∈ Finset.range L, ‖baseCoeff k‖ ^ 2

def BaseBound (B : ℝ) : Prop := ∀ L : ℕ, basePrefix L ≤ B

def BaseEnergy (B : ℝ) : Prop := HasSum (fun k => ‖baseCoeff k‖ ^ 2) B

variable {B E b : ℝ} {d : ℕ} {q : Fin d → ℝ}

theorem BaseEnergy.bound (h : BaseEnergy B) : BaseBound B :=
  fun L => sum_le_hasSum (Finset.range L) (fun _ _ => sq_nonneg _) h

theorem BaseBound.energy_le (h : BaseBound B) :
    ∃ A : ℝ, BaseEnergy A ∧ A ≤ B := by
  have hs : Summable (fun k => ‖baseCoeff k‖^2) :=
    summable_of_sum_range_le (fun _ => sq_nonneg _) h
  exact ⟨_, hs.hasSum, le_of_tendsto' hs.hasSum.tendsto_sum_nat h⟩

def trialCoeff (q : Fin d → ℝ) (k : ℕ) : ℂ :=
  (if k = 0 then (1 : ℂ) else 0) -
    ∑ i : Fin d, (q i : ℂ) * shiftCoeff baseCoeff i.val k

/-- Only indices up to L+d of the one fixed base series occur. -/
def finiteCost (B : ℝ) (q : Fin d → ℝ) (L : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (L+d+1), ‖trialCoeff q k‖ ^ 2) +
    (d:ℝ) * coeffMass q * (B - basePrefix L)

def SmallCosts (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (d : ℕ) (q : Fin d → ℝ) (L : ℕ), finiteCost B q L < ε

theorem trialCoeff_eq (q : Fin d → ℝ) (k : ℕ) :
    trialCoeff q k = errorCoeff q k := (errorCoeff_formula q k).symm

theorem finiteCost_prefix (hb : BaseBound B) (q : Fin d → ℝ) (L : ℕ) :
    PrefixBound q (finiteCost B q L) := by
  intro M
  simp only [finiteCost, trialCoeff_eq, basePrefix]
  exact prefix_tail_le q hb L M

theorem finiteCost_residual (hb : BaseBound B) (q : Fin d → ℝ) (L : ℕ) :
    ∃ E : ℝ, Residual q E ∧ E ≤ finiteCost B q L :=
  prefixBound_iff_residual.mp (finiteCost_prefix hb q L)

theorem hardyDefect_le_finiteCost (hb : BaseBound B) (q : Fin d → ℝ) (L : ℕ) :
    hardyDefect ≤ finiteCost B q L := by
  obtain ⟨e, he, hle⟩ := finiteCost_residual hb q L
  exact he.defect_le.trans hle

theorem finiteCost_tendsto (hb : BaseEnergy B) (he : Residual q E) :
    Tendsto (finiteCost B q) atTop (𝓝 E) := by
  have hidx : Tendsto (fun L : ℕ => L + d + 1) atTop atTop := by
    refine tendsto_atTop.mpr ?_
    intro k
    filter_upwards [eventually_ge_atTop k] with L hL
    omega
  have hp := (residual_iff_energy.mp he).tendsto_sum_nat.comp hidx
  have hb' : Tendsto basePrefix atTop (𝓝 B) := HasSum.tendsto_sum_nat hb
  have ht := ((tendsto_const_nhds (x := B)).sub hb').const_mul ((d:ℝ) * coeffMass q)
  unfold finiteCost
  simpa only [trialCoeff_eq, Function.comp_def, sub_self, mul_zero,
    add_zero] using hp.add ht

/-- Exact strict thresholds without any inverse matrix or row witness. -/
theorem finiteCost_lt_iff (hb : BaseEnergy B) (b : ℝ) :
    (∃ (d : ℕ) (q : Fin d → ℝ) (L : ℕ), finiteCost B q L < b) ↔ hardyDefect < b := by
  constructor
  · rintro ⟨n, x, L, hlt⟩
    exact (hardyDefect_le_finiteCost hb.bound x L).trans_lt hlt
  · intro h
    obtain ⟨n, x, E, he, hlt⟩ := exists_residual_lt h
    obtain ⟨L, hL⟩ := ((finiteCost_tendsto hb he).eventually (gt_mem_nhds hlt)).exists
    exact ⟨n, x, L, hL⟩

theorem smallPrefixes_of_costs (hb : BaseBound B) (hs : SmallCosts B) :
    SmallPrefixes := by
  intro ε hε
  obtain ⟨n, x, L, hL⟩ := hs ε hε
  exact ⟨n, x, fun M => (finiteCost_prefix hb x L M).trans hL.le⟩

theorem smallCosts_iff_prefixes (hb : BaseEnergy B) :
    SmallCosts B ↔ SmallPrefixes := by
  refine ⟨smallPrefixes_of_costs hb.bound, ?_⟩
  intro h ε hε
  exact (finiteCost_lt_iff hb ε).mpr ((smallPrefixes_iff_defect_zero.mp h).trans_lt hε)

theorem smallCosts_iff_defect_zero (hb : BaseEnergy B) :
    SmallCosts B ↔ hardyDefect = 0 :=
  (smallCosts_iff_prefixes hb).trans smallPrefixes_iff_defect_zero

end PrimeRadialHeatIsometry.PrincipalBridge

end
