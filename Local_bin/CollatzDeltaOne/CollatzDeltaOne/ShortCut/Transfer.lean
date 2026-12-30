import CollatzDeltaOne.ShortCut.Score
import CollatzDeltaOne.ShortCut.Lift
import CollatzDeltaOne.Prefix

/-! The quantitative saving from using just one inverse branch.
The arithmetic operations on L are kept symbolic. -/
namespace CollatzDeltaOne.ShortCut
open Filter Finset Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem lin_pow (l : ℕ) (hl : 1 ≤ l) :
    2 * (l : ℝ) ≤ (2:ℝ)^l := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases h : l = 0
    · subst l
      norm_num
    have hu := ih (by omega)
    have ht : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
    rw [pow_succ, Nat.cast_succ]
    linarith

private theorem reserve_le (q l d : ℕ) (hl : 1 ≤ l) (hd : d+7 ≤ q*l) :
    99/1000 * ((2*(l:ℝ))^q / 4^(q*l)) ≤ (1/1000 : ℝ) / 2^d := by
  have hn : (2*(l:ℝ))^q ≤ (2:ℝ)^(q*l) := by
    rw [Nat.mul_comm q l, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (lin_pow l hl) q
  have hs : (99:ℝ)*2^d ≤ 2^(q*l) := by
    calc
      _ ≤ (2:ℝ)^d * 2^7 := by
        rw [mul_comm (99:ℝ)]
        exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (2:ℝ)^(d+7) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hd
  have he : (2:ℝ)^(q*l) * 2^(q*l) = 4^(q*l) := by
    rw [← mul_pow]
    norm_num
  have hc := (mul_le_mul hn hs (by positivity) (by positivity)).trans_eq he
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity : 0 < (4:ℝ)^(q*l))
    (by positivity : 0 < (2:ℝ)^d)]
  linarith only [hc]

private theorem depth_le (s q l : ℕ) (hl : 1 ≤ l) (hq : 2*s+7 ≤ q) :
    2*(s*l)+7 ≤ q*l := by
  calc
    _ ≤ (2*s)*l + 7*l := by rw [← Nat.mul_assoc]; omega
    _ = (2*s + 7)*l := (Nat.add_mul _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hq

theorem kappa_le : kappa ≤ (1/1000 : ℝ) / 2^cutDepth := by
  have hl : 1 ≤ L := pow_pos (by decide : 0 < (3:ℕ)) _
  have hq : 2*slots+7 ≤ Q := by unfold slots Q; norm_num
  exact reserve_le Q L cutDepth hl (depth_le slots Q L hl hq)

def credit (d : ℕ) : ℝ := (1/1000 : ℝ) / 2^d

theorem single_branch {d y t : ℕ} (hy : y ∈ Inverse.layer d)
    (ht : (1:ℝ)/1000 ≤ Inverse.atNode t y) :
    credit d ≤ Inverse.weight (d+t) := by
  have nn (n : ℕ) : 0 ≤ Inverse.atNode t n := by
    unfold Inverse.atNode
    exact sum_nonneg fun z _ => Inverse.factor_nonneg _ z
  have hfac : (1:ℝ) / 2^d ≤ Inverse.factor d y :=
    div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3)) (by positivity)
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
  rw [div_le_div_iff₀ (mul_pos (by norm_num) drift_pos) drift_pos]
  exact (mul_le_mul_of_nonneg_right hc drift_pos.le).trans_eq (by ring)

theorem explicit_of_credit
    (h : ∃ᶠ t : ℕ in atTop, credit cutDepth ≤ Inverse.weight t) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY := by
  have hw : CofinalWeight := by
    intro ε he
    exact h.mono (fun _ ht => (sub_le_self _ he.le).trans (kappa_le.trans ht))
  exact of_shell_and_weight shell_mix hw

end
end CollatzDeltaOne.ShortCut
