import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.Comparison
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Basic

/-! Conditional on the row identities alone, the finite inverse entry
converges to the squared Hardy distance. No vanishing assumption is used
for this convergence. -/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge

open Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem tendsto_defect (h : Realizes H) :
    Tendsto defect atTop (𝓝 hardyDefect) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    obtain ⟨U, V, hu⟩ := h n hn
    exact ha.trans_le hu.hardyDefect_le
  · intro b hb
    obtain ⟨d, q, E, hr, hE⟩ := exists_residual_lt hb
    have hlim : Tendsto (fun n : ℕ => E + (204/35) * (coeffMass q / (n:ℝ)))
        atTop (𝓝 E) := by
      simpa only [mul_zero, add_zero] using
        (((tendsto_const_div_atTop_nhds_zero_nat (coeffMass q)).const_mul
          (204/35:ℝ)).const_add E)
    filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_ge_atTop d,
      hlim.eventually (gt_mem_nhds hE)] with n hn hd he
    obtain ⟨U, V, hu⟩ := h n hn
    exact (hu.compare_residual hr hd).trans_lt he

/-- A direct transfer from one finite certificate to every cutoff in a tail. -/
theorem defect_tail (h : Realizes H) {n : ℕ} (hn : 0 < n) :
    ∀ m : ℕ, 34*n ≤ m → defect m ≤ defect n := by
  intro m hm
  obtain ⟨u, v, hu⟩ := h n hn
  obtain ⟨u', v', hv⟩ := h m (by omega)
  exact defect_transfer_34 hu hv hm

theorem smallGrams_iff_limit (h : Realizes H) :
    SmallGrams ↔ Tendsto defect atTop (𝓝 0) := by
  refine ⟨?_, smallGrams_of_limit⟩
  intro hs
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    obtain ⟨u, v, hu⟩ := h m hm
    exact ha.trans hu.defect_pos
  · intro b hb
    obtain ⟨n, hn, he⟩ := hs b hb
    filter_upwards [eventually_ge_atTop (34*n)] with m hm
    exact (defect_tail h hn m hm).trans_lt he

theorem smallPrefixes_iff_limit (h : Realizes H) :
    SmallPrefixes ↔ Tendsto defect atTop (𝓝 0) := by
  rw [smallPrefixes_iff_defect_zero]
  constructor
  · intro he
    simpa only [he] using tendsto_defect h
  · exact fun hz => tendsto_nhds_unique (tendsto_defect h) hz

theorem smallPrefixes_iff_trials (h : Realizes H) :
    SmallPrefixes ↔ SmallTrials :=
  (smallPrefixes_iff_limit h).trans
    ((smallGrams_iff_limit h).symm.trans (smallTrials_iff_smallGrams h).symm)

theorem smallHardy_iff_smallGrams (h : Realizes H) :
    SmallHardy ↔ SmallGrams :=
  smallPrefixes_iff_smallHardy.symm.trans
    ((smallPrefixes_iff_limit h).trans (smallGrams_iff_limit h).symm)

end PrimeRadialHeatIsometry.PrincipalBridge

end
