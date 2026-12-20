import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.main
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Individual thresholds for the rational certificates

The equivalence (108) uses the base energy. The finite trial in §53.2
uses only the specified bounds at its single cutoff.
-/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

open Filter
open scoped Topology

theorem certificateAt_iff (ha : BaseEnergy exactMass) (K : ℕ) :
    CertificateAt K ↔ hardyDefect < tolerance K := by
  constructor
  · rintro ⟨L, d, q, _, _, _, hc⟩
    exact (movingCost_lt_iff ha (tolerance K)).mp ⟨d, realTrial q, L, hc⟩
  · intro hd
    obtain ⟨d, q, E, hr, hlt⟩ := exists_residual_lt hd
    have hs := (movingCost_tendsto ha hr).eventually (gt_mem_nhds hlt)
    obtain ⟨L, hL, hc⟩ := ((eventually_ge_atTop (max K d)).and hs).exists
    obtain ⟨r, hr'⟩ := exists_rat_trial (q := q) (L := L) (b := tolerance K) hc
    exact ⟨L, d, r, (le_max_left K d).trans hL, (le_max_right K d).trans hL,
      ((ha.bound L).trans (exactMass_le_upperMass L)).trans_lt
        (lt_add_of_pos_right _ (tolerance_pos L)), hr'⟩

/-- The same polynomial and cutoff work at every smaller order. -/
theorem certificateAt_antitone : Antitone CertificateAt := by
  intro j k hjk
  change CertificateAt k → CertificateAt j
  rintro ⟨L, d, q, hk, hd, hp, hc⟩
  have hj : 0 < ((j+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
  have ht : tolerance k ≤ tolerance j :=
    one_div_le_one_div_of_le hj (Nat.cast_le.mpr (Nat.succ_le_succ hjk))
  exact ⟨L, d, q, hjk.trans hk, hd, hp, hc.trans_le ht⟩

def trialSix (i : Fin 2) : ℚ := if i = 0 then 17 / 20 else 1 / 4

/-- The 1027 residual coefficients used by the trial at L = 1024. -/
def trialSixPrefix : ℝ :=
  ∑ k ∈ Finset.range 1027, ‖trialCoeff (realTrial trialSix) k‖ ^ 2

theorem trialSix_mass : ((2 : ℕ) : ℝ) * coeffMass (realTrial trialSix) = 157 / 100 := by
  have h0 : trialSix 0 = 17 / 20 := by rw [trialSix, if_pos rfl]
  have h1 : trialSix 1 = 1 / 4 := by
    rw [trialSix, if_neg (show (1 : Fin 2) ≠ 0 from
      fun h => Nat.succ_ne_zero 0 (congrArg Fin.val h))]
  rw [coeffMass, Fin.sum_univ_two]
  norm_num [realTrial, h0, h1]

theorem movingCost_six_formula :
    movingCost (realTrial trialSix) 1024 =
      trialSixPrefix + (157 / 100) * (upperMass 1024 - basePrefix 1024) := by
  change trialSixPrefix + ((2 : ℕ) : ℝ) * coeffMass (realTrial trialSix) *
    (upperMass 1024 - basePrefix 1024) = _
  rw [trialSix_mass]

private theorem six_margin {P U R : ℝ}
    (hp : 12329689151 / 10000000000 ≤ P)
    (hu : U ≤ 12613118874 / 10000000000)
    (hr : R ≤ 969277214 / 10000000000) :
    R + (157 / 100) * (U - P) < 1 / 7 := by
  linarith only [hp, hu, hr]

theorem movingCost_six_lt
    (hp : 12329689151 / 10000000000 ≤ basePrefix 1024)
    (hu : upperMass 1024 ≤ 12613118874 / 10000000000)
    (hr : trialSixPrefix ≤ 969277214 / 10000000000) :
    movingCost (realTrial trialSix) 1024 < tolerance 6 := by
  rw [movingCost_six_formula, show tolerance 6 = 1 / 7 by norm_num [tolerance]]
  exact six_margin hp hu hr

theorem certificateAt_le_six
    (hp : 12329689151 / 10000000000 ≤ basePrefix 1024)
    (hu : upperMass 1024 ≤ 12613118874 / 10000000000)
    (hr : trialSixPrefix ≤ 969277214 / 10000000000)
    (hpu : basePrefix 1024 ≤ upperMass 1024)
    {K : ℕ} (hK : K ≤ 6) : CertificateAt K := by
  have hs : CertificateAt 6 :=
    ⟨1024, 2, trialSix, by norm_num, by norm_num,
      hpu.trans_lt (lt_add_of_pos_right _ (tolerance_pos 1024)), movingCost_six_lt hp hu hr⟩
  exact certificateAt_antitone hK hs

/-- The separate defect estimate from §53.3 is an explicit hypothesis. -/
theorem certificateAt_le_forty_two (ha : BaseEnergy exactMass)
    (hd : hardyDefect < 1 / 43) {K : ℕ} (hK : K ≤ 42) : CertificateAt K := by
  have h42 : CertificateAt 42 := (certificateAt_iff ha 42).mpr (by
    rw [show tolerance 42 = 1 / 43 by norm_num [tolerance]]
    exact hd)
  exact certificateAt_antitone hK h42

end PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

end
