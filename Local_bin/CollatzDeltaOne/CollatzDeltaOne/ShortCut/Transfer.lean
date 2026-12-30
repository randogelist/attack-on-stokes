import CollatzDeltaOne.ShortCut.Score
import CollatzDeltaOne.ShortCut.Lift
import CollatzDeltaOne.ShortCut.Scaling
import CollatzDeltaOne.Prefix

/-! The quantitative saving from using just one inverse branch.
The arithmetic operations on L are kept symbolic. -/
namespace CollatzDeltaOne.ShortCut
open Filter Finset Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem kappa_le : kappa ≤ (1/1000 : ℝ) / 2^cutDepth :=
  Scaling.at_power slots Q (2^34) (by unfold slots Q; norm_num)

def credit (d : ℕ) : ℝ := (1/1000 : ℝ) / 2^d

theorem single_branch {d y t : ℕ} (hy : y ∈ Inverse.layer d)
    (ht : (1:ℝ)/1000 ≤ Inverse.atNode t y) :
    credit d ≤ Inverse.weight (d+t) := by
  have nn (n : ℕ) : 0 ≤ Inverse.atNode t n := by
    unfold Inverse.atNode
    exact sum_nonneg fun z _ => Inverse.factor_nonneg _ z
  have hpow : (1:ℝ) ≤ 3^(Inverse.odds d y) := one_le_pow₀ (by norm_num)
  have hfac : (1:ℝ) / 2^d ≤ Inverse.factor d y :=
    div_le_div_of_nonneg_right hpow (by positivity)
  rw [Inverse.cut]
  calc
    credit d = (1/2^d : ℝ)*(1/1000) := by unfold credit; ring
    _ ≤ Inverse.factor d y * Inverse.atNode t y :=
      mul_le_mul hfac ht (by norm_num) (Inverse.factor_nonneg _ _)
    _ ≤ _ := single_le_sum (f := fun n => Inverse.factor d n * Inverse.atNode t n)
      (fun n _ => mul_nonneg (Inverse.factor_nonneg _ _) (nn n)) hy

theorem frequent_credit {d y : ℕ} (hy : y ∈ Inverse.layer d)
    (h : ∃ᶠ t : ℕ in atTop, (1:ℝ)/1000 ≤ Inverse.atNode t y) :
    ∃ᶠ t : ℕ in atTop, credit d ≤ Inverse.weight t := by
  refine frequently_atTop.2 ?_
  intro N
  obtain ⟨t,ht,ht'⟩ := frequently_atTop.1 h N
  exact ⟨d+t, ht.trans (Nat.le_add_left _ _), single_branch hy ht'⟩

/-- This conclusion bounds the actual density at the original normalization. -/
theorem improved {d : ℕ} (h : ∃ᶠ t : ℕ in atTop, credit d ≤ Inverse.weight t) :
    ∃ δ : ℝ, credit d / (4*drift) ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨A,ha,_,hu,ht⟩ := density_limit
  have hc : credit d ≤ 4*A := by
    apply Inverse.lower_of_frequent ha
    intro ε he
    exact h.mono (fun _ hw => (sub_le_self _ he.le).trans hw)
  refine ⟨A / drift, ?_, hu, ht⟩
  rw [div_le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 4) drift_pos) drift_pos]
  exact (mul_le_mul_of_nonneg_right hc drift_pos.le).trans_eq (by ring)

private theorem explicit_at {d : ℕ} (hk : kappa ≤ credit d)
    (h : ∃ᶠ t : ℕ in atTop, credit d ≤ Inverse.weight t) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY := by
  have hw : CofinalWeight := by
    intro ε he
    exact h.mono (fun _ ht => (sub_le_self _ he.le).trans (hk.trans ht))
  exact of_shell_and_weight shell_mix hw

theorem explicit_of_credit
    (h : ∃ᶠ t : ℕ in atTop, credit cutDepth ≤ Inverse.weight t) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY :=
  explicit_at (d := cutDepth) kappa_le h

end
end CollatzDeltaOne.ShortCut
