import PreLean.Spine.Admission.PAtoms
import PreLean.Foundations.A7HausdorffMoments
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.ContinuousMap.Compact

/-!
A7 on the GP support. Point evaluations are bounded in the supremum norm.
Each atom can be isolated by a continuous test, even though the support
accumulates at zero. No representation theorem for general measures is needed.
-/
noncomputable section

namespace Secondgen.Admission
open Secondgen.Foundations.A7

def gpPoint (n : ℕ) : Set.Icc (0 : ℝ) 1 := ⟨point n, point_mem n⟩

private theorem isolation (n : ℕ) :
    ∃ f : TestSpace, f (gpPoint n) ≠ 0 ∧ ∀ m : ℕ, m ≠ n → f (gpPoint m) = 0 := by
  obtain ⟨u, hnu, hu⟩ : ∃ u : ℝ, point n < u ∧ ∀ m < n, u ≤ point m := by
    cases n with
    | zero =>
      exact ⟨2, lt_of_le_of_lt (point_mem 0).2 (by norm_num), fun m h => (Nat.not_lt_zero m h).elim⟩
    | succ k =>
      exact ⟨point k, point_strictAnti (Nat.lt_succ_self k),
        fun m h => point_strictAnti.antitone (Nat.le_of_lt_succ h)⟩
  let f : TestSpace := ⟨fun x =>
    ((max ((x : ℝ) - point (n + 1)) 0 * max (u - (x : ℝ)) 0 : ℝ) : ℂ), by fun_prop⟩
  refine ⟨f, ?_, ?_⟩
  · have hl := sub_pos.mpr (point_strictAnti (Nat.lt_succ_self n))
    have hr := sub_pos.mpr hnu
    exact Complex.ofReal_ne_zero.mpr (mul_pos (lt_max_of_lt_left hl)
      (lt_max_of_lt_left hr)).ne'
  · intro m hm
    change ((max (point m - point (n + 1)) 0 * max (u - point m) 0 : ℝ) : ℂ) = 0
    rcases lt_or_gt_of_ne hm with h | h
    · rw [max_eq_right (sub_nonpos.mpr (hu m h)), mul_zero, Complex.ofReal_zero]
    · rw [max_eq_right (sub_nonpos.mpr (point_strictAnti.antitone h)), zero_mul,
        Complex.ofReal_zero]

/-- Moment determinacy for absolutely summable complex weights on the GP atoms. -/
theorem gp_moment_unique (b : ℕ → ℂ) (hb : Summable (fun n => ‖b n‖))
    (hm : ∀ r : ℕ, (∑' n : ℕ, b n * (point n : ℂ) ^ r) = 0) :
    ∀ n : ℕ, b n = 0 := by
  have bound (f : TestSpace) (n : ℕ) : ‖b n * f (gpPoint n)‖ ≤ ‖b n‖ * ‖f‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)
  have hs (f : TestSpace) : Summable (fun n => b n * f (gpPoint n)) :=
    Summable.of_norm_bounded (hb.mul_right ‖f‖) (bound f)
  let T : TestSpace →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∑' n, b n * f (gpPoint n)
      map_add' := by
        intro f g
        simp only [ContinuousMap.add_apply, mul_add, (hs f).tsum_add (hs g)]
      map_smul' := by
        intro a f
        simp only [RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul]
        rw [← tsum_mul_left]
        exact tsum_congr fun n => mul_left_comm _ _ _ }
  let L : TestFunctional := T.mkContinuous (∑' n, ‖b n‖) fun f =>
    tsum_of_norm_bounded (hb.hasSum.mul_right ‖f‖) (bound f)
  have happ (f : TestSpace) : L f = ∑' n, b n * f (gpPoint n) := rfl
  have hL : VanishesOnMonomials L := by
    intro r
    rw [happ]
    exact hm r
  intro n
  obtain ⟨f, hn, hf⟩ := isolation n
  have hz := hausdorff_unique L hL f
  rw [happ, tsum_eq_single n (fun m h => by rw [hf m h, mul_zero])] at hz
  exact (mul_eq_zero.mp hz).resolve_right hn

end Secondgen.Admission
