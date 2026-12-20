import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.MovingCost
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Choose

/-! A sequence of finite inequalities involving rational trial polynomials.
The scalar bound is tested along the same cofinal sequence. No separate
energy, Gram or summability premise is needed in the forward implication. -/
set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge

open Filter
open scoped Topology

def realTrial {d : ℕ} (q : Fin d → ℚ) (i : Fin d) : ℝ := q i

def tolerance (K : ℕ) : ℝ := 1 / ((K+1:ℕ):ℝ)

def CertificateAt (K : ℕ) : Prop :=
  ∃ (L : ℕ) (d : ℕ) (q : Fin d → ℚ),
    K ≤ L ∧ d ≤ L ∧ basePrefix L < upperMass L + tolerance L ∧
    movingCost (realTrial q) L < tolerance K

def CofinalCertificates : Prop := ∀ K : ℕ, CertificateAt K

theorem tolerance_pos (K : ℕ) : 0 < tolerance K :=
  div_pos zero_lt_one (Nat.cast_pos.mpr (Nat.succ_pos K))

theorem tolerance_tendsto : Tendsto tolerance atTop (𝓝 0) :=
  (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 1)

theorem basePrefix_mono : Monotone basePrefix := by
  intro i j hij
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
    (fun _ _ _ => sq_nonneg _)

theorem movingCost_continuous (d L : ℕ) :
    Continuous (fun q : Fin d → ℝ => movingCost q L) := by
  unfold movingCost finiteCost trialCoeff coeffMass
  fun_prop

theorem exists_rat_trial {d L : ℕ} {q : Fin d → ℝ} {b : ℝ}
    (h : movingCost q L < b) :
    ∃ r : Fin d → ℚ, movingCost (realTrial r) L < b := by
  have ha (i : Fin d) : ∃ f : ℕ → ℚ,
      Tendsto (fun n => (f n : ℝ)) atTop (𝓝 (q i)) := by
    obtain ⟨f, _, _, hf⟩ := Real.exists_seq_rat_strictMono_tendsto (q i)
    exact ⟨f, hf⟩
  choose f hf using ha
  have ht : Tendsto (fun n => realTrial (fun i => f i n)) atTop (𝓝 q) :=
    tendsto_pi_nhds.mpr hf
  have hc := ((movingCost_continuous d L).tendsto q).comp ht
  obtain ⟨n, hn⟩ := (hc.eventually (gt_mem_nhds h)).exists
  exact ⟨fun i => f i n, hn⟩

theorem CofinalCertificates.bound (h : CofinalCertificates) : BaseBound exactMass := by
  intro M
  apply le_of_not_gt
  intro hlt
  have hgLim : Tendsto (fun L => upperMass L + tolerance L) atTop (𝓝 exactMass) := by
    simpa only [add_zero] using upperMass_tendsto.add tolerance_tendsto
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hgLim.eventually (gt_mem_nhds hlt))
  obtain ⟨L, d, q, hL, _, hg, _⟩ := h (max K M)
  have he := (basePrefix_mono ((le_max_right K M).trans hL)).trans_lt hg
  exact (not_lt_of_ge he.le) (hK L ((le_max_left K M).trans hL))

theorem CofinalCertificates.small (h : CofinalCertificates) : SmallMovingCosts := by
  intro ε hε
  obtain ⟨K, hK⟩ := (tolerance_tendsto.eventually (gt_mem_nhds hε)).exists
  obtain ⟨L, d, q, _, _, _, hc⟩ := h K
  exact ⟨d, realTrial q, L, hc.trans hK⟩

theorem certificates_of_energy_zero (ha : BaseEnergy exactMass) (hz : hardyDefect = 0) :
    CofinalCertificates := by
  intro K
  obtain ⟨d, q, E, hr, hlt⟩ := exists_residual_lt (hz.trans_lt (tolerance_pos K))
  have hs := (movingCost_tendsto ha hr).eventually (gt_mem_nhds hlt)
  obtain ⟨L, hL, hc⟩ := ((eventually_ge_atTop (max K d)).and hs).exists
  obtain ⟨r, hr'⟩ := exists_rat_trial (q := q) (L := L) (b := tolerance K) hc
  exact ⟨L, d, r, (le_max_left K d).trans hL, (le_max_right K d).trans hL,
    ((ha.bound L).trans (exactMass_le_upperMass L)).trans_lt
      (lt_add_of_pos_right _ (tolerance_pos L)), hr'⟩

theorem certificates_iff :
    CofinalCertificates ↔ BaseEnergy exactMass ∧ hardyDefect = 0 :=
  ⟨fun h => (moving_iff_energy_and_zero h.bound).mp h.small,
    fun h => certificates_of_energy_zero h.1 h.2⟩

theorem CofinalCertificates.prefixes (h : CofinalCertificates) : SmallPrefixes :=
  smallPrefixes_of_costs h.bound (smallCosts_of_moving h.small)

theorem certificates_iff_prefixes (ha : BaseEnergy exactMass) :
    CofinalCertificates ↔ SmallPrefixes :=
  ⟨fun h => h.prefixes, fun h => certificates_of_energy_zero ha
    (smallPrefixes_iff_defect_zero.mp h)⟩

end PrimeRadialHeatIsometry.PrincipalBridge

end
