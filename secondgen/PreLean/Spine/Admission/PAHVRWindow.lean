import AHVRPrimeMoments
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Tactic.Linarith

/-!
# Compact windows for the principal AHVR spectrum

The cutoff is one on [-R,R] and decreases linearly to zero at distance
R + 1 from the origin. Every ordinate is eventually in the inner interval.
-/

noncomputable section

namespace Secondgen.Admission

open Filter AHVR.PrimeReconstruction
open scoped Topology CompactlySupported

def ahvrWindow (k : ℝ → ℝ) (hk : Continuous k) (R : ℕ) : C_c(ℝ, ℝ) where
  toFun t := min 1 (max 0 ((R : ℝ) + 1 - |t|)) * k t
  continuous_toFun := by fun_prop
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc : IsCompact (Set.Icc (-((R : ℝ) + 1)) ((R : ℝ) + 1))) ?_
    intro t ht
    change min 1 (max 0 ((R : ℝ) + 1 - |t|)) * k t ≠ 0 at ht
    apply abs_le.mp
    by_contra h
    exact ht (by rw [max_eq_left (sub_nonpos.mpr (lt_of_not_ge h).le),
      min_eq_right zero_le_one, zero_mul])

theorem ahvrWindow_eq (k : ℝ → ℝ) (hk : Continuous k) (R : ℕ) (t : ℝ)
    (ht : |t| ≤ (R : ℝ)) : ahvrWindow k hk R t = k t := by
  change min 1 (max 0 ((R : ℝ) + 1 - |t|)) * k t = k t
  rw [min_eq_left (le_max_of_le_right (by linarith : 1 ≤ (R : ℝ) + 1 - |t|)), one_mul]

theorem ahvrWindow_norm_le (k : ℝ → ℝ) (hk : Continuous k) (R : ℕ) (t : ℝ) :
    ‖ahvrWindow k hk R t‖ ≤ ‖k t‖ := by
  change ‖min 1 (max 0 ((R : ℝ) + 1 - |t|)) * k t‖ ≤ ‖k t‖
  rw [norm_mul, Real.norm_of_nonneg (le_min zero_le_one (le_max_left _ _))]
  exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)

/-- Pass from the compact test statistic to the absolutely summable test
on the full spectrum, retaining the witness's occurrence multiplicities. -/
theorem ahvrWindow_limit (k : ℝ → ℝ) (hk : Continuous k)
    (hs : Summable (fun j => ‖k (AHVR.xiOrdinate j)‖)) :
    Tendsto (fun R : ℕ => zeroStatistic (1 : DirichletCharacter ℂ 1) (ahvrWindow k hk R))
      atTop (𝓝 (∑' j, k (AHVR.xiOrdinate j))) := by
  simp_rw [← spectrumStatistic_eq_zeroStatistic AHVR.principal_character_ahvr]
  refine tendsto_tsum_of_dominated_convergence
    (f := fun R j => ahvrWindow k hk R (AHVR.xiOrdinate j))
    (g := fun j => k (AHVR.xiOrdinate j)) hs ?_ ?_
  · intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop |AHVR.xiOrdinate j|)] with R hR
    exact (ahvrWindow_eq k hk R _ hR).symm
  · exact Eventually.of_forall fun R j => ahvrWindow_norm_le k hk R _

end Secondgen.Admission
