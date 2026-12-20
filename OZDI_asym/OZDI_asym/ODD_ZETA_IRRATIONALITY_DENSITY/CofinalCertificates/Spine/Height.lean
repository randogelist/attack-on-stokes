import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.Detection
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.Threshold

/-! # From finite tests to rational trials
WindowLower is the analytic bound (115). DefectSplit expresses the separate
low and high zero estimates of §51.3. Neither estimate is assumed globally. -/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

open OverflowResidueRH

def heightCost (m j : ℕ) : ℝ :=
  2 / (43 * (j : ℝ)) + (2 + (m : ℝ)/2) / ((2 : ℝ)^m - 1)

def DefectSplit : Prop :=
  ∀ m j : ℕ, 1 ≤ m → 1 ≤ j → LowZeros m j → hardyDefect ≤ heightCost m j

theorem certificateAt_of_test (ha : BaseEnergy exactMass)
    (hl : WindowLower) (hd : DefectSplit) {m j k K : ℕ}
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hk : 2 ≤ k) (ht : HeightTest m j k)
    (hc : heightCost m j < tolerance K) : CertificateAt K :=
  (certificateAt_iff ha K).mpr ((hd m j hm hj (lowZeros_of_test hl hj hk ht)).trans_lt hc)

private theorem square_le_two_pow {j : ℕ} (hj : 4 ≤ j) : (j : ℝ)^2 ≤ (2 : ℝ)^j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_add, Nat.cast_one, pow_succ (2 : ℝ) n]
    nlinarith only [ih, hn', sq_nonneg ((n : ℝ) - 2)]

theorem heightCost_le {j : ℕ} (hj : 4 ≤ j) : heightCost j j ≤ 3 / (j : ℝ) := by
  have hj' : (4 : ℝ) ≤ j := by exact_mod_cast hj
  have hp : (0 : ℝ) < j := by linarith
  have hs := square_le_two_pow hj
  have hb : 0 < (2 : ℝ)^j - 1 := by nlinarith only [hs, hj']
  have h1 : 2 / (43 * (j : ℝ)) ≤ 1 / (j : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hp]
    linarith only [hp]
  have h2 : (2 + (j : ℝ)/2) / ((2 : ℝ)^j - 1) ≤ 2 / (j : ℝ) := by
    rw [div_le_div_iff₀ hb hp]
    nlinarith only [hj', hs, sq_nonneg ((j : ℝ) - 2)]
  unfold heightCost
  refine (add_le_add h1 h2).trans_eq ?_
  ring

theorem heightCost_lt (K : ℕ) : heightCost (4*(K+1)) (4*(K+1)) < tolerance K := by
  refine (heightCost_le (by omega)).trans_lt ?_
  unfold tolerance
  rw [Nat.cast_mul, Nat.cast_ofNat]
  have hk : 0 < ((K+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K)
  rw [div_lt_div_iff₀ (by positivity) hk]
  linarith only [hk]

theorem certificates_of_sparse (ha : BaseEnergy exactMass)
    (hl : WindowLower) (hd : DefectSplit) (h : SparseBound) : CofinalCertificates := by
  intro K
  let j := 4 * (K + 1)
  have hj : 1 ≤ j := by unfold j; omega
  obtain ⟨k, hk, ht⟩ := heightTest_of_sparse h j j 0 hj
  exact certificateAt_of_test ha hl hd hj hj ((le_max_left _ _).trans hk) ht (heightCost_lt K)

/-- The nonvanishing implication does not need the defect or energy formula. -/
theorem right_of_sparse (hl : WindowLower) (h : SparseBound) :
    ∀ s : ℂ, 1/2 < s.re → entireRiemannXi s ≠ 0 := by
  intro s hs hz
  have hd : 0 < 2*s.re - 1 := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (max |s.im| (1 / (2*s.re - 1)))
  let j := n + 4
  have hj : 4 ≤ j := by unfold j; omega
  have hnj : (n : ℝ) ≤ j := Nat.cast_le.mpr (by unfold j; omega)
  have hj' : (4 : ℝ) ≤ j := by exact_mod_cast hj
  have hH : (j : ℝ) ≤ (2 : ℝ)^j :=
    le_trans (by nlinarith only [hj']) (square_le_two_pow hj)
  have hi := ((le_max_left _ _).trans hn.le).trans (hnj.trans hH)
  have hd' := ((le_max_right _ _).trans_lt hn).trans_le hnj
  rw [div_lt_iff₀ hd] at hd'
  have he := lowZeros_of_sparse hl h j j (by omega) s hs hz hi
  rw [le_div_iff₀ (show (0 : ℝ) < j by linarith), mul_comm] at he
  exact (not_le_of_gt hd') he

end PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

end
