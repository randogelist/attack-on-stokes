import PreLean.Spine.Admission.PAHVRKernel
import PreLean.Spine.Admission.PAHVRWindow

/-!
# A common truncation bound for the principal Poisson kernels

The reference tail counts each occurrence beyond the inner radius of the
window. Only the prefactor depends on derivative order and evaluation point.
-/

noncomputable section

namespace Secondgen.Admission

open Filter AHVR.PrimeReconstruction
open scoped Topology

def ahvrTailWeight (R : ℕ) (t : ℝ) : ℝ :=
  if |t| ≤ (R : ℝ) then 0 else 1 / (1 + t ^ 2)

def ahvrReferenceTail (R : ℕ) : ℝ :=
  ∑' j, ahvrTailWeight R (AHVR.xiOrdinate j)

private theorem tailWeight_bounds (R : ℕ) (t : ℝ) :
    0 ≤ ahvrTailWeight R t ∧ ahvrTailWeight R t ≤ 1 / (1 + t ^ 2) := by
  unfold ahvrTailWeight
  split
  · exact ⟨le_rfl, by positivity⟩
  · exact ⟨by positivity, le_rfl⟩

private theorem tailWeight_summable (R : ℕ) :
    Summable (fun j => ahvrTailWeight R (AHVR.xiOrdinate j)) :=
  Summable.of_nonneg_of_le (fun _ => (tailWeight_bounds R _).1)
    (fun _ => (tailWeight_bounds R _).2) AHVR.principal_character_ahvr.referenceSummable

theorem ahvrReferenceTail_nonneg (R : ℕ) : 0 ≤ ahvrReferenceTail R :=
  tsum_nonneg fun _ => (tailWeight_bounds R _).1

theorem ahvrReferenceTail_tendsto : Tendsto ahvrReferenceTail atTop (𝓝 0) := by
  have hlim (j) : Tendsto (fun R => ahvrTailWeight R (AHVR.xiOrdinate j)) atTop
      (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop |AHVR.xiOrdinate j|)] with R hR
    rw [ahvrTailWeight, if_pos hR]
  have hb : ∀ᶠ R in (atTop : Filter ℕ), ∀ j,
      ‖ahvrTailWeight R (AHVR.xiOrdinate j)‖ ≤ 1 / (1 + AHVR.xiOrdinate j ^ 2) := by
    refine Eventually.of_forall fun R j => ?_
    obtain ⟨h0, h1⟩ := tailWeight_bounds R (AHVR.xiOrdinate j)
    rwa [Real.norm_of_nonneg h0]
  unfold ahvrReferenceTail
  simpa only [tsum_zero] using
    tendsto_tsum_of_dominated_convergence
      (f := fun R j => ahvrTailWeight R (AHVR.xiOrdinate j)) (g := fun _ => (0 : ℝ))
      AHVR.principal_character_ahvr.referenceSummable hlim hb

def ahvrKernelBound (m : ℕ) (x : ℝ) : ℝ :=
  match m with
  | 0 => x - 1 / 2
  | n + 1 => ((n + 1).factorial : ℝ)

theorem ahvrKernelBound_nonneg (m : ℕ) {x : ℝ} (hx : 3 / 2 < x) :
    0 ≤ ahvrKernelBound m x := by
  cases m with
  | zero => change 0 ≤ x - 1 / 2; linarith
  | succ n => exact Nat.cast_nonneg _

theorem ahvrKernel_bound (m : ℕ) {x : ℝ} (hx : 3 / 2 < x) (t : ℝ) :
    ‖ahvrKernel m x t‖ ≤ ahvrKernelBound m x * (1 / (1 + t ^ 2)) := by
  cases m with
  | zero =>
    have h : 0 ≤ x - 1 / 2 := by linarith
    have hs : 1 ≤ (x - 1 / 2) ^ 2 := one_le_pow₀ (by linarith)
    rw [ahvrKernel_zero, Real.norm_of_nonneg (by positivity), ahvrKernelBound,
      ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_left h (by positivity) (by linarith)
  | succ n => exact ahvrKernel_succ_bound n hx t

private theorem window_sub_norm_le (k : ℝ → ℝ) (hk : Continuous k) (R : ℕ) (t : ℝ) :
    ‖ahvrWindow k hk R t - k t‖ ≤ ‖k t‖ := by
  let a := min 1 (max 0 ((R : ℝ) + 1 - |t|))
  have h0 : 0 ≤ a := le_min zero_le_one (le_max_left _ _)
  have h1 : a ≤ 1 := min_le_left _ _
  change ‖a * k t - k t‖ ≤ ‖k t‖
  rw [← sub_one_mul, norm_mul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h1)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

/-- Every derivative order uses the same tail of the principal witness. -/
theorem ahvrWindow_error (m : ℕ) {x : ℝ} (hx : 3 / 2 < x) (R : ℕ) :
    ‖zeroStatistic (1 : DirichletCharacter ℂ 1)
        (ahvrWindow (ahvrKernel m x) (ahvrKernel_continuous m hx) R) -
      ∑' j, ahvrKernel m x (AHVR.xiOrdinate j)‖ ≤
      ahvrKernelBound m x * ahvrReferenceTail R := by
  rw [← spectrumStatistic_eq_zeroStatistic AHVR.principal_character_ahvr]
  have hs := ahvrKernel_summable AHVR.principal_character_ahvr m hx
  have hw : Summable (fun j => ahvrWindow (ahvrKernel m x) (ahvrKernel_continuous m hx)
      R (AHVR.xiOrdinate j)) :=
    Summable.of_norm_bounded
      (AHVR.principal_character_ahvr.referenceSummable.mul_left (ahvrKernelBound m x))
      (fun j => (ahvrWindow_norm_le (ahvrKernel m x) (ahvrKernel_continuous m hx)
        R (AHVR.xiOrdinate j)).trans (ahvrKernel_bound m hx _))
  refine (hw.hasSum.sub hs.hasSum).norm_le_of_bounded
    ((tailWeight_summable R).hasSum.mul_left (ahvrKernelBound m x)) ?_
  intro j
  by_cases hj : |AHVR.xiOrdinate j| ≤ (R : ℝ)
  · simp only [ahvrWindow_eq (ahvrKernel m x) (ahvrKernel_continuous m hx) R _ hj,
      sub_self, norm_zero, ahvrTailWeight, if_pos hj, mul_zero, le_refl]
  · rw [ahvrTailWeight, if_neg hj]
    exact (window_sub_norm_le (ahvrKernel m x) (ahvrKernel_continuous m hx)
      R (AHVR.xiOrdinate j)).trans (ahvrKernel_bound m hx _)

end Secondgen.Admission
