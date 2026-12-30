import CollatzDeltaOne.Positive.Single.Stopped.Spine.NC

/-!
The one-site, intercept-zero conclusion in the range needed here.
The limit is obtained from a shrinking diameter, followed by the two
uniform estimates. No convergence premise is imposed on the masses.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Filter Topology

def NC113 (g : ℕ → ℝ) : Prop :=
  ∃ Γ : ℝ, Tendsto g atTop (𝓝 Γ) ∧
    ∀ x E : ℝ, Reserve.x₀ ≤ x → 0 ≤ E →
    (∀ i : ℕ, Real.exp (x-11/50) ≤ (i:ℝ) → g i ≤ E) →
    ∀ r : ℕ, Real.exp x ≤ (r:ℝ) →
      |g r - Γ| ≤ min (Reserve.coarse x) (Reserve.fine x * Real.sqrt E) + 1/10^30

theorem nc113_of_local {g : ℕ → ℝ} (h : LocalEstimates g) : NC113 g := by
  let C := (Reserve.coarse shifted + 50 * stepLoss shifted) * Real.exp shifted
  have hc : CauchySeq g := by
    refine Metric.cauchySeq_iff'.mpr ?_
    intro ε hε
    obtain ⟨N,hN⟩ := exists_nat_gt (max (Real.exp shifted) (C/ε))
    have hr := (le_max_left _ _).trans hN.le
    have hr₀ := (Real.exp_pos shifted).trans_le hr
    have hb : C/ε < (N:ℝ) := (le_max_right _ _).trans_lt hN
    refine ⟨N,?_⟩
    intro n hn
    rw [Real.dist_eq]
    refine (nc113_rate h hr n hn).trans_lt ?_
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ hr₀).mpr (by
      change C < ε * (N:ℝ)
      rw [mul_comm]
      exact (div_lt_iff₀ hε).mp hb)
  obtain ⟨Γ,hΓ⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨Γ,hΓ,?_⟩
  intro x E hx hE he r hr
  rw [abs_sub_comm]
  have hl : Tendsto (fun j => |g j - g r|) atTop (𝓝 |Γ - g r|) :=
    (hΓ.sub tendsto_const_nhds).abs
  exact le_of_tendsto hl ((eventually_ge_atTop r).mono fun j hj =>
    nc113_pair h x E hx hE he r hr j hj)

#print axioms nc113_of_local
end CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
end
