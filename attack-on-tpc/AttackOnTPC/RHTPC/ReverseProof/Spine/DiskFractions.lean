import AttackOnTPC.RHTPC.ReverseProof.Spine.UnitContinuation
import AttackOnTPC.RHTPC.Spine.MellinRates
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Coefficients of a finite partial fraction expansion

The rational terms are subtracted only on a neighborhood of zero.
The remaining holomorphic part continues across the closed unit disk.
No restriction on the moduli of the other pole parameters is needed.
-/

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology NNReal

namespace AttackOnTPC.RHTPC

def DiskFractions (v : ℕ → ℂ) : Prop :=
  ∃ (T : Finset ℂ) (A : ℂ → ℂ) (c : ℂ), 1 ∉ T ∧ c ≠ 0 ∧
    ∃ (f : ℂ → ℂ) (R : ℝ≥0), 1 < R ∧
      DifferentiableOn ℂ f (Metric.closedBall 0 (R : ℝ)) ∧
      ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n : ℕ => z ^ n * v n)
        (f z + c / (1 - z) + ∑ p ∈ T, A p / (1 - p*z))

private theorem disk_geometric (p a : ℂ) :
    ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n : ℕ => z ^ n * (a * p ^ n))
      (a / (1 - p*z)) := by
  have hc : Continuous (fun z : ℂ => p*z) := by fun_prop
  have ht : Tendsto (fun z : ℂ => p*z) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using hc.tendsto 0
  filter_upwards [(tendsto_order.1 ht.norm).2 1 (by simp)] with z hz
  change ‖p*z‖ < 1 at hz
  rw [div_eq_mul_inv]
  refine ((hasSum_geometric_of_norm_lt_one hz).mul_left a).congr_fun ?_
  intro n
  rw [mul_pow]
  ring

private theorem disk_geometric_sum (T : Finset ℂ) (A : ℂ → ℂ) :
    ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n : ℕ => z ^ n * (∑ p ∈ T, A p * p ^ n))
      (∑ p ∈ T, A p / (1 - p*z)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    filter_upwards with z
    simp only [Finset.sum_empty, mul_zero]
    exact hasSum_zero
  | @insert p T hp ih =>
    filter_upwards [disk_geometric p (A p), ih] with z hz hT
    simp only [Finset.sum_insert hp, mul_add]
    exact hz.add hT

theorem DiskFractions.expansion {v : ℕ → ℂ} (h : DiskFractions v) :
    ∃ (T : Finset ℂ) (A : ℂ → ℂ) (c : ℂ), 1 ∉ T ∧ c ≠ 0 ∧
      Tendsto (fun n : ℕ => v n - ∑ p ∈ T, A p * p^n) atTop (𝓝 c) := by
  obtain ⟨T, A, c, hT, hc, f, R, hR, hd, hv⟩ := h
  refine ⟨T, A, c, hT, hc, ?_⟩
  have hunit : ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n : ℕ => z ^ n * c) (c / (1 - z)) := by
    simpa only [one_mul, one_pow, mul_one] using disk_geometric 1 c
  have hu : UnitContinuation (fun n : ℕ => v n - (∑ p ∈ T, A p * p^n) - c) := by
    refine ⟨f, R, hR, hd, ?_⟩
    filter_upwards [hv, disk_geometric_sum T A, hunit] with z hz hs h1
    simpa only [mul_sub, add_sub_cancel_right] using (hz.sub hs).sub h1
  have hconst : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
  simpa only [sub_add_cancel, zero_add] using hu.summable.tendsto_atTop_zero.add hconst

end AttackOnTPC.RHTPC
