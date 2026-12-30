import CollatzDeltaOne.GoodPaths.Core
import CollatzDeltaOne.main

/-!
One node of the scheduled inverse layer suffices for the explicit r7
bound. The comparison is proved at variable exponents before the large
schedule is substituted. Existence of the node is a separate premise.
-/
namespace CollatzDeltaOne.GoodPaths.Schedule
open Filter
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable def q : ℕ := 2 ^ 38
noncomputable def s : ℕ := 2 * q * L

def Witness : Prop :=
  ∃ y ∈ Inverse.layer s, ∃ᶠ t : ℕ in atTop, (1:ℝ) / 150 ≤ W t y

private theorem double_le_pow (l : ℕ) : 2 * (l:ℝ) ≤ (2:ℝ)^l := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    rw [Nat.cast_succ, pow_succ]
    by_cases h : l = 0
    · subst l; norm_num
    have hl : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
    linarith only [ih, hl]

private theorem budget (b l d : ℕ) (hg : d + 4 ≤ b * l) :
    (99/1000:ℝ) * ((2*(l:ℝ))^b / 4^(b*l)) ≤ 1 / (2:ℝ)^d * (1/150) := by
  have hp : (2*(l:ℝ))^b ≤ (2:ℝ)^(b*l) := by
    rw [Nat.mul_comm b l, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (double_le_pow l) b
  have hc : (2:ℝ)^(d+4) ≤ 2^(b*l) := pow_le_pow_right₀ (by norm_num) hg
  have hs : (4:ℝ)^(b*l) = (2:ℝ)^(b*l) * 2^(b*l) := by
    rw [← mul_pow, show (2:ℝ)*2 = 4 by norm_num]
  have hr : (2*(l:ℝ))^b / 4^(b*l) ≤ 1 / (2:ℝ)^(b*l) := by
    rw [hs, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact mul_le_mul_of_nonneg_right hp (by positivity)
  have he : 1 / (2:ℝ)^(d+4) = 1 / (2:ℝ)^d * (1/2^4) := by
    rw [pow_add, div_mul_div_comm, one_mul]
  calc
    _ ≤ (99/1000:ℝ) * (1 / (2:ℝ)^(b*l)) :=
      mul_le_mul_of_nonneg_left hr (by norm_num)
    _ ≤ (99/1000:ℝ) * (1 / (2:ℝ)^(d+4)) :=
      mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hc) (by norm_num)
    _ = 1 / (2:ℝ)^d * ((99/1000:ℝ) * (1/2^4)) := by rw [he, mul_left_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)

private theorem scale_gap (a b l : ℕ) (he : b = 4*a) (ha : 2 ≤ a) (hl : 1 ≤ l) :
    2*a*l + 4 ≤ b*l := by
  have h := Nat.mul_le_mul_right l ha
  rw [he, Nat.mul_assoc 4 a l, Nat.mul_assoc 2 a l]
  omega

theorem Q_eq : Q = 4 * q := by
  change (2:ℕ)^(2+38) = 2^2 * 2^38
  exact pow_add _ _ _

theorem kappa_le : kappa ≤ (1:ℝ) / 2^s * (1/150) := by
  have hq : 2 ≤ q :=
    show (2:ℕ)^1 ≤ 2^38 from
      Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by decide : 1 ≤ (38:ℕ))
  have hl : 1 ≤ L := pow_pos (by decide : 0 < (3:ℕ)) (2^34 : ℕ)
  exact budget Q L s (scale_gap q Q L Q_eq hq hl)

private theorem node_eq (t y : ℕ) : Inverse.atNode t y = W t y := by
  simp only [Inverse.atNode, W, op, fiber, mul_one]

private theorem from_node {d t y : ℕ} (hy : y ∈ Inverse.layer d)
    (hw : (1:ℝ) / 150 ≤ W t y) :
    (1:ℝ) / 2^d * (1/150) ≤ Inverse.weight (d+t) := by
  have hp : (1:ℝ) / 2^d ≤ Inverse.factor d y := by
    unfold Inverse.factor
    exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)
  rw [Inverse.cut]
  calc
    _ ≤ Inverse.factor d y * Inverse.atNode t y := by
      rw [node_eq]
      exact mul_le_mul hp hw (by norm_num) (Inverse.factor_nonneg _ _)
    _ ≤ _ := by
      refine Finset.single_le_sum (f := fun n => Inverse.factor d n * Inverse.atNode t n)
        (fun n _ => mul_nonneg (Inverse.factor_nonneg d n) ?_) hy
      rw [node_eq]
      exact op_nonneg t (f := fun _ => 1) (fun _ _ => zero_le_one) n

theorem cofinal_of_cut (d : ℕ) (hk : kappa ≤ (1:ℝ) / 2^d * (1/150))
    (h : ∃ y ∈ Inverse.layer d, ∃ᶠ t : ℕ in atTop, (1:ℝ) / 150 ≤ W t y) :
    CofinalWeight := by
  obtain ⟨y, hy, hw⟩ := h
  intro ε hε
  refine frequently_atTop.2 ?_
  intro N
  obtain ⟨t, ht, hw'⟩ := frequently_atTop.1 hw N
  exact ⟨d+t, by omega, (sub_le_self kappa hε.le).trans (hk.trans (from_node hy hw'))⟩

theorem cofinal (h : Witness) : CofinalWeight :=
  cofinal_of_cut s kappa_le h

theorem main (h : Witness) : CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY :=
  CollatzDeltaOne.of_cofinal_weight (cofinal h)

#print axioms CollatzDeltaOne.GoodPaths.Schedule.main

end
end CollatzDeltaOne.GoodPaths.Schedule
