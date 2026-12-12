import OddZeta.Uniform10r3.Spine.CostLoss
import OddZeta.Uniform10r3.Spine.CostMain
import OddZeta.Uniform10r3.Spine.SampleBound
import OddZeta.Uniform10r3.Spine.FiniteUpper

/-! A scalar upper criterion for all of the Hankel minors simultaneously.
The majorant may depend on the scale. Only polynomial growth of the total
majorant is needed. -/
noncomputable section
namespace UniformOddZeta.Sampling
open Filter

def WeightEstimate (r : ℕ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t : ℕ in atTop, ∃ b : ℕ → ℝ, (∀ m, 0 ≤ b m) ∧
    (∀ m, circleWeight r t m (b m)) ∧
    ∀ N : ℕ, (∑ m ∈ Finset.range N, b m) ≤ Real.exp (B * Real.log (M t))

theorem log_cost (r t : ℕ) (ht : 1 ≤ t) (hk : 1 ≤ size r t) :
    Real.log (scaledCost r t) =
      Fourier.circleCost (size r t) (M t) ((r:ℝ) * M t) (ratio r) +
        2 * (size r t:ℝ) * (defect r:ℝ)^2 * Real.log 2 -
        2 * (size r t:ℝ) * ((size r t:ℝ)-1) * Real.log (M t) := by
  have hm : 0 < (M t:ℝ) := by exact_mod_cast (show 0 < M t by unfold M; omega)
  unfold scaledCost
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp]
  simp only [Real.log_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hk, Nat.cast_ofNat,
    Nat.cast_one]
  ring

theorem finite_upper_of_weight (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r)
    (hw : WeightEstimate r) : FiniteUpper r := by
  obtain ⟨B,hB,h⟩ := hw
  refine ⟨(2 + 3*(r:ℝ) + B)*r + loss r (defect r) (ratio r), ?_⟩
  filter_upwards [h, eventually_ge_atTop r] with t ht htr
  obtain ⟨b,hb,hc,hs⟩ := ht
  have ht1 : 1 ≤ t := by omega
  obtain ⟨hm,hk,hkn,hn,hdef,hk2⟩ := cost_sizes r t hr h3 htr
  have hm' : 4 ≤ M t := by exact_mod_cast hm
  have hk' : 1 ≤ size r t := by exact_mod_cast hk
  have hp : (0:ℝ) < M t := by linarith only [hm]
  have hsc : 0 < scaledCost r t := by unfold scaledCost; positivity
  have he := cost_loss _ _ _ _ (defect r) (ratio r) hm hk hkn hn
    (Nat.cast_nonneg _) hdef (halfDegree_eq r t hr h3)
  rw [← log_cost r t ht1 hk'] at he
  have he' := (Real.log_le_iff_le_exp hsc).mp he
  intro I J
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hsum : 0 ≤ ∑ m ∈ Finset.range N, b m := Finset.sum_nonneg fun m _ => hb m
  have hf := cost_main (size r t) (M t) r B _ hk2 (hkn.trans hn) hm' hsum hB (hs N)
  refine (determinant_from_weight r t hr h3 ht1 I J N hN b hb hc).trans ?_
  refine (mul_le_mul hf he' hsc.le (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (le_of_eq (by ring))

#print axioms UniformOddZeta.Sampling.finite_upper_of_weight
end UniformOddZeta.Sampling
