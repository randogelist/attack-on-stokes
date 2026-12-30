import CollatzDeltaOne.Single.Prefix.Spine.Paths.Core

/-! Continuity estimates are reduced to two comparisons on finite fibers.
The unrestricted increment is taken after the first cut. Any paths
lost beyond that cut violate a translated test after an earlier cut. -/
namespace CollatzDeltaOne.Single.Prefix.Spine.Paths
open CollatzAP Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

def D (t : ℕ) := K t (fun _ => 1)
def jump (t : ℕ) (y : ℕ) := |W (t+1) y - W t y|

theorem Per.mul_shift {q : ℕ} {f : ℕ → ℝ} (h : Per q f)
    (n a : ℕ) (hn : 0 < n) : f (n + a * 3^q) = f n := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc,
      h (n + a*3^q) (hn.trans_le (Nat.le_add_right _ _)), ih]

theorem per_W (t : ℕ) : Per t (W t) := by
  induction t with
  | zero =>
    intro n hn
    rw [W,op_zero _ (show 0 < n + 3^0 by positivity),op_zero _ hn]
  | succ t ih =>
    intro n hn
    have e : W (t+1) = op 1 (W t) := by
      unfold W
      rw [Nat.add_comm t 1, op_add]
    have hp : 0 < n + 3^(t+1) := hn.trans_le (Nat.le_add_right _ _)
    rw [e, op_one _ hp, op_one _ hn, pow_succ]
    have he : 2 * (n + 3^t*3) = 2*n + 6*3^t := by omega
    rw [he, ih.mul_shift (2*n) 6 (by positivity)]
    by_cases h : n%3 = 2
    · have h' : (n+3^t*3)%3 = 2 := by omega
      have ho : (2*n+6*3^t-1)/3 = (2*n-1)/3 + 2*3^t := by omega
      rw [if_pos h', if_pos h, ho, ih.mul_shift ((2*n-1)/3) 2 (by omega)]
    · rw [if_neg (show (n+3^t*3)%3 ≠ 2 by omega), if_neg h]

theorem per_jump (t : ℕ) : Per (t+1) (jump t) := by
  intro n hn
  unfold jump
  rw [per_W (t+1) n hn, pow_succ', (per_W t).mul_shift n 3 hn]

theorem D_loss (t y : ℕ) : D t y + loss 0 t y = W t y := by
  have he (n : ℕ) : Bad 0 t n ↔ ¬Good t n := by
    unfold Good Bad
    push Not
    simp
  unfold D K W loss op
  rw [sum_filter, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro n _
  by_cases h : Good t n <;> simp [he n, h]

theorem per_D {t : ℕ} (h : Per t (loss 0 t)) : Per t (D t) := by
  intro n hn
  have e := D_loss t (n+3^t)
  rw [h n hn,per_W t n hn] at e
  exact add_right_cancel (e.trans (D_loss t n).symm)

theorem loss_nonneg (l t y : ℕ) : 0 ≤ loss l t y := by
  apply op_nonneg
  intro n _
  split <;> norm_num

private theorem earlier {s t n : ℕ} (h : Good (s+t) n) :
    Good s (orbit t n) := by
  intro j hj
  rw [← orbit_add, show s-j+t = s+t-j by omega]
  exact h j (by omega)

private theorem omitted {m b l n : ℕ} (h : Good (m+l) (orbit b n))
    (hf : ¬ Good (m+(l+b)) n) : Bad l (l+b) n := by
  unfold Good at hf
  push Not at hf
  obtain ⟨j,hj,hv⟩ := hf
  have hj' : m+l < j := by
    by_contra! hle
    have hh := h j hle
    rw [← orbit_add,show m+l-j+b = m+(l+b)-j by omega] at hh
    omega
  have hh := h m (by omega)
  rw [← orbit_add,show m+l-m+b = l+b by omega] at hh
  let k := j-m
  have hk : k ≤ l+b := by dsimp [k]; omega
  have he : j = m+k := by dsimp [k]; omega
  refine ⟨k,hk,by dsimp [k]; omega,?_⟩
  rw [he, show m+(l+b)-(m+k) = l+b-k by omega, Inverse.odds_cut,
    ← orbit_add, show k+(l+b-k) = l+b by omega] at hv
  omega

private theorem expand (s t y : ℕ) (f : ℕ → ℝ) :
    K s (op t f) y =
      ∑ n ∈ fiber (s+t) y, if Good s (orbit t n) then Inverse.factor (s+t) n * f n
        else 0 := by
  unfold K op
  rw [sum_filter, fiber_add, sum_biUnion (fiber_disjoint s t y)]
  refine sum_congr rfl ?_
  intro z hz
  by_cases h : Good s z
  · rw [if_pos h, mul_sum]
    refine sum_congr rfl ?_
    intro n hn
    rw [Inverse.factor_cut, fiber_eq hn, if_pos h, mul_assoc]
  · rw [if_neg h]
    symm
    apply sum_eq_zero
    intro n hn
    rw [fiber_eq hn, if_neg h]

theorem below_cut (s t y : ℕ) : D (s+t) y ≤ K s (W t) y := by
  unfold D W
  rw [expand, K, sum_filter]
  refine sum_le_sum ?_
  intro n _
  by_cases h : Good (s+t) n
  · rw [if_pos h, if_pos (earlier h)]
  · rw [if_neg h]
    split
    · rw [mul_one]; exact Inverse.factor_nonneg _ _
    · exact le_rfl

theorem above_cut (m l b y : ℕ) :
    K (m+l) (W b) y ≤ D (m+l+b) y + K m (loss l (l+b)) y := by
  unfold W loss D
  rw [expand,expand, K, sum_filter, Nat.add_assoc m l b, ← sum_add_distrib]
  refine sum_le_sum ?_
  intro n _
  have hn := Inverse.factor_nonneg (m+(l+b)) n
  by_cases h : Good (m+l) (orbit b n)
  · rw [if_pos h]
    by_cases hg : Good (m+(l+b)) n
    · rw [if_pos hg]
      apply le_add_of_nonneg_right
      split_ifs <;> simp [hn]
    · have hm := earlier (s := m) (t := l) h
      rw [← orbit_add] at hm
      rw [if_neg hg, if_pos hm, if_pos (omitted h hg),zero_add]
  · rw [if_neg h]
    split_ifs <;> simp [hn,add_nonneg]

theorem cut_jump (s t y : ℕ) :
    |K s (W (t+1)) y - K s (W t) y| ≤ K s (jump t) y := by
  unfold K jump
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum ?_
  intro n _
  rw [← mul_sub, abs_mul, abs_of_nonneg (Inverse.factor_nonneg _ _)]

end
end CollatzDeltaOne.Single.Prefix.Spine.Paths
