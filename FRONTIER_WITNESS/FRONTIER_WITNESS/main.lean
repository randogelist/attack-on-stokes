import FRONTIER_WITNESS.Finite
import FRONTIER_WITNESS.Moving

/-! FRONTIER_WITNESS. The three conclusions are available together below,
and separately in the finite and moving modules. -/
noncomputable section
namespace FrontierWitness
open Filter
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder

def RequestedStatements : Prop :=
  MovingFrame ∧ FiniteArithmetic ∧ Loewner16 V16 ∧ JetBounds C16

theorem FRONTIER_WITNESS (sw : UniformThetaSaving) (sv : TwoFormSieve) :
    RequestedStatements :=
  ⟨FRONTIER_WITNESS_MOVING sw sv, FRONTIER_WITNESS_FINITE⟩

/-- All three matrix estimates hold on the very same 16 points, eventually
at every scale, for every admissible progression. -/
theorem FRONTIER_WITNESS_MOVING_16 (sw : UniformThetaSaving) (sv : TwoFormSieve)
    (M : ℕ) (hM : 0 < M) (h4 : 4 ∣ M) (A D : ℝ) (ha : 0 ≤ A) (hd : 0 < D) :
    ∀ᶠ X : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → ((M^k : ℕ) : ℝ) ≤ (Real.log X)^A →
      ∃ r : Fin 16 → ℕ, StrictMono r ∧
        (∀ j, X < (r j : ℝ) ∧ (r j : ℝ) ≤ 2 * X) ∧
        (∀ j, good (M^k) (r j)) ∧ FineCells X r ∧
        ‖(frame X r)ᴴ * frame X r - 1‖ ≤ 16 / (Real.log X)^D ∧
        Loewner16 (frame X r) ∧ JetBounds (centeredJet X r) := by
  have large (a : ℝ) (h : 0 < a) :
      ∀ᶠ X : ℝ in atTop, (16384 : ℝ) ≤ (Real.log X)^a :=
    ((tendsto_rpow_atTop h).comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop (16384 : ℝ))
  filter_upwards [FRONTIER_WITNESS_MOVING sw sv M hM h4 A 1 D ha zero_lt_one hd,
    large 1 zero_lt_one, large (1+D) (add_pos zero_lt_one hd)] with X hx hdim hcell
  intro k hk hq
  have h16 : ((16 : ℕ) : ℝ) ≤ (Real.log X)^(1:ℝ) :=
    le_trans (by norm_num : ((16 : ℕ) : ℝ) ≤ 16384) hdim
  obtain ⟨r, hr, hloc, harith, hc, hg⟩ := hx k 16 hk (by decide) hq h16
  have fine : FineCells X r := fun j =>
    ⟨(hc j).1, (hc j).2.trans (add_le_add le_rfl
      (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 16384) hcell))⟩
  exact ⟨r, hr, hloc, harith, fine, hg, FRONTIER_WITNESS_GRID fine⟩

end FrontierWitness
end
