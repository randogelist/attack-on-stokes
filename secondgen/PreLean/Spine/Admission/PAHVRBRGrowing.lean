import PreLean.Spine.Admission.PAHVRBRExtraction
import PreLean.Spine.Admission.PAHVRBRShiftBound
import PreLean.Spine.Admission.PAHVRBRSublinear

/-!
# Subexponential growth for a growing number of shifts

Fix a prefix first. Every sufficiently large order removes this same
prefix and the operator costs at most 4^d on its remainder. Sublinear
order makes this cost negligible on the logarithmic scale. The prefix
may then be chosen as long as needed for a prescribed rate.
-/

namespace Secondgen.Admission

open Filter
open scoped Topology

private theorem brBase_log_limit :
    Tendsto (fun m => Real.log (1 + point m)) atTop (𝓝 0) := by
  have hn : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have ht : Tendsto point atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hn)
  simpa only [add_zero, Real.log_one] using (ht.const_add 1).log (by norm_num)

/-- A bound simultaneous in the stage and the shift order. Only the chosen
prefix length M enters the constants and the starting stage. -/
theorem brShift_uniform_bound (p : Poly) (u : ℕ → ℂ) (M : ℕ)
    (ht : Tendsto (fun N => (u N - (8 / 27 : ℂ) * brPrefix p M N) / brBase M ^ N)
      atTop (𝓝 ((8 / 27 : ℂ) * mangoldtBeta p.vars p M))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ d : ℕ, M ≤ d →
      ‖brShift d u N‖ ≤ C * 4 ^ d * (1 + point M) ^ N := by
  have ho : (fun N => u N - (8 / 27 : ℂ) * brPrefix p M N) =O[atTop]
      (fun N => brBase M ^ N) := by
    refine Asymptotics.isBigO_of_div_tendsto_nhds ?_ _ ht
    exact Eventually.of_forall fun N hz => (pow_ne_zero N (brBase_ne M) hz).elim
  obtain ⟨C, hC, h⟩ := ho.exists_nonneg
  obtain ⟨B, hB⟩ := eventually_atTop.mp h.bound
  have ha : 1 + point M ≤ 2 := by linarith [(point_mem M).2]
  have hb (N : ℕ) (hN : B ≤ N) :
      ‖u N - (8 / 27 : ℂ) * brPrefix p M N‖ ≤ C * (1 + point M) ^ N := by
    simpa only [norm_pow, brBase, Complex.norm_of_nonneg
      (add_nonneg zero_le_one (point_mem M).1)] using hB N hN
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop B] with N hN
  intro d hd
  have he := brShift_bound (fun i => u i - (8 / 27 : ℂ) * brPrefix p M i)
    C (1 + point M) ha B hb d N hN
  rw [brShift_sub, brShift_prefix_zero p d M N (by intros; omega), sub_zero] at he
  exact he

theorem brShift_subexponential_of_expansion (p : Poly) (u : ℕ → ℂ)
    (ht : ∀ M : ℕ, Tendsto (fun N => (u N - (8 / 27 : ℂ) * brPrefix p M N) / brBase M ^ N)
      atTop (𝓝 ((8 / 27 : ℂ) * mangoldtBeta p.vars p M)))
    (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (hs : Tendsto (fun N => (d N : ℝ) / (N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N => Real.log (1 + ‖brShift (d N) u N‖) / (N : ℝ)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun r hr => ?_, fun r hr => ?_⟩
  · exact Eventually.of_forall fun N => hr.trans_le
      (div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (norm_nonneg _))) (Nat.cast_nonneg N))
  obtain ⟨M, hM⟩ := (brBase_log_limit.eventually (gt_mem_nhds hr)).exists
  obtain ⟨C, hC, hb⟩ := brShift_uniform_bound p u M (ht M)
  have ha : 1 ≤ 1 + point M := le_add_of_nonneg_right (point_mem M).1
  have hlim := brSublinear_log_bound d hs C (1 + point M) hC ha
  filter_upwards [hb, hd.eventually_ge_atTop M, hlim.eventually (gt_mem_nhds hM)]
    with N hN hdN hrN
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_)
    (Nat.cast_nonneg N)) hrN
  calc
    _ ≤ 4 ^ d N * (1 + point M) ^ N + C * 4 ^ d N * (1 + point M) ^ N :=
      add_le_add (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ ha))
        (hN (d N) hdN)
    _ = _ := by ring

variable (p : Poly) (k l : ℕ → ℕ) (hk : ∀ᶠ N in atTop, N ≤ k N) (hl : ∀ᶠ N in atTop, k N < l N)

include hk hl

/-- This conclusion applies to every fixed polynomial, including those
with nonzero gradient. The shift order tends to infinity with N. -/
theorem brAdjusted_sublinear_shifts (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (hs : Tendsto (fun N => (d N : ℝ) / (N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N => Real.log (1 + ‖brShift (d N) (brAdjusted p k l) N‖) / (N : ℝ))
      atTop (𝓝 0) :=
  brShift_subexponential_of_expansion p _ (brAdjusted_tail_limit p k l hk hl) d hd hs

theorem brAdjusted_sqrt_shifts :
    Tendsto (fun N => Real.log (1 + ‖brShift (Nat.sqrt N) (brAdjusted p k l) N‖) / (N : ℝ))
      atTop (𝓝 0) :=
  brAdjusted_sublinear_shifts p k l hk hl Nat.sqrt brSqrt_sublinear.1 brSqrt_sublinear.2

theorem brDifference_sublinear_shifts (hp : Relation p) (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (hs : Tendsto (fun N => (d N : ℝ) / (N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N => Real.log (1 + ‖brShift (d N) (brDifference p k l) N‖) / (N : ℝ))
      atTop (𝓝 0) :=
  brShift_subexponential_of_expansion p _ (brDifference_tail_limit p k l hk hl hp) d hd hs

end Secondgen.Admission
