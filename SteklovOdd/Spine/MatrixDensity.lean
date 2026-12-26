import Spine.RationalVectors
import Spine.MatrixCurvature
import Spine.BandContinuity
import Spine.TwoMode

/-! Any strict lower bound on the reciprocal profile can be witnessed by
one finite vector with rational coordinates. -/

namespace SteklovOdd

open Filter

private theorem rational_ratio_of_vector {M : ℕ} {t b : ℝ} (v : Fin M → ℝ)
    (hv : b < matrixRatio t v) :
    ∃ u : Fin M → ℚ, b < matrixRatio t (fun i => (u i : ℝ)) := by
  by_cases he : matrixEnergy v = 0
  · rw [matrixRatio, he, div_zero] at hv
    refine ⟨fun _ => 0, ?_⟩
    simpa [matrixRatio, matrixEnergy] using hv
  let w (i : ℕ) := if hi : i < M then v ⟨i, hi⟩ else 0
  obtain ⟨a, _, ha⟩ := finiteRatVec_limit M w
  have hl : Tendsto (fun n (i : Fin M) => (a n i : ℝ)) atTop (nhds v) := by
    refine tendsto_pi_nhds.mpr ?_
    intro i
    simpa only [finiteRatVec, w, dif_pos i.isLt, if_pos i.isLt] using
      (tendsto_pi_nhds.mp ha i.val)
  have hc : Continuous (fun z : Fin M → ℝ => matrixMass t z) := by
    unfold matrixMass
    refine continuous_finsetSum _ ?_
    intro i _
    refine continuous_finsetSum _ ?_
    intro j _
    exact ((continuous_apply i).mul (continuous_apply j)).mul continuous_const
  have hd : Continuous (fun z : Fin M → ℝ => matrixEnergy z) := by
    unfold matrixEnergy
    exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((continuous_apply i).pow 2))
  have hr : Tendsto (fun n => matrixRatio t (fun i => (a n i : ℝ))) atTop
      (nhds (matrixRatio t v)) :=
    ((hc.tendsto v).comp hl).div ((hd.tendsto v).comp hl) he
  obtain ⟨n, hn⟩ := ((tendsto_order.mp hr).1 b hv).exists
  exact ⟨a n, hn⟩

theorem exists_rational_ratio {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {b : ℝ}
    (hb : b < oddCosRecip t) :
    ∃ (M : ℕ) (u : Fin M → ℚ), b < matrixRatio t (fun i => (u i : ℝ)) := by
  obtain ⟨M, hM⟩ := ((tendsto_order.mp (tendsto_bandProfile ht)).1 b hb).exists
  change b < bandProfile M t at hM
  rw [bandProfile_eq_matrixProfile M ht, matrixProfile] at hM
  have hne : (Set.range (matrixRatio (N := M) t)).Nonempty :=
    ⟨matrixRatio t (fun _ : Fin M => 0), fun _ => 0, rfl⟩
  obtain ⟨q, ⟨v, rfl⟩, hv⟩ := exists_lt_of_lt_csSup hne hM
  exact ⟨M, rational_ratio_of_vector v hv⟩

end SteklovOdd
