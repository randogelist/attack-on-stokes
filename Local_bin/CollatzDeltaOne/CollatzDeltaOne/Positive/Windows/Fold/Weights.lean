import CollatzDeltaOne.Positive.Windows.Peak.Spacing

/-!
After reflection the tree starts one level earlier. The first
damped phase costs at most 71/100. Each later pair contributes
3309/1000 on average, with no independence assumption on the words
in the set being estimated.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Fold
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open CollatzDeltaOne.Positive.TowardOne.Window
open CollatzDeltaOne.Positive.TowardOne.Fan
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

def first (c : ℕ) : ℝ := if c = 1 then 71/100 else 1

theorem first_nonneg (c : ℕ) : 0 ≤ first c := by unfold first; split <;> norm_num

private theorem prefix_sum {g d : ℕ} (h : g ≤ d) :
    (∑ w : Word (2*d), ∏ k ∈ range g, toll (pc w k)) =
      (4 : ℝ)^d * (3309/1000)^g := by
  induction g generalizing d with
  | zero =>
    norm_num [Word, Fintype.card_fun, pow_mul]
  | succ g ih =>
    cases d with
    | zero => omega
    | succ d =>
      calc
        _ = (3309/250 : ℝ) * (∑ w : Word (2*d), ∏ k ∈ range g, toll (pc w k)) := by
          rw [Nat.mul_succ 2 d]
          refine (sum_pairs (2*d) (fun w : Word (2*d+2) =>
            ∏ k ∈ range (g+1), toll (pc w k))).trans ?_
          rw [mul_sum]
          refine sum_congr rfl ?_
          intro w _
          simp only [prod_range_succ', pc_head, pc_tail, Bool.toNat_false, Bool.toNat_true,
            Nat.zero_add, Nat.add_zero, show (1 : ℕ) + 1 = 2 by rfl,
            show toll 0 = 4 by norm_num [toll],
            show toll 1 = 2618/1000 by norm_num [toll],
            show toll 2 = 4 by norm_num [toll]]
          ring
        _ = _ := by
          rw [ih (show g ≤ d by omega), pow_succ, pow_succ]
          ring

private theorem head_sum {g d : ℕ} (h : g+1 ≤ d) :
    (∑ w : Word (2*d), first (pc w 0) * ∏ k ∈ range g, toll (pc w (k+1))) =
      (4 : ℝ)^d * (171/200 * (3309/1000)^g) := by
  cases d with
  | zero => omega
  | succ d =>
    calc
      _ = (171/50 : ℝ) * (∑ w : Word (2*d), ∏ k ∈ range g, toll (pc w k)) := by
        rw [Nat.mul_succ 2 d]
        refine (sum_pairs (2*d) (fun w : Word (2*d+2) =>
          first (pc w 0) * ∏ k ∈ range g, toll (pc w (k+1)))).trans ?_
        rw [mul_sum]
        refine sum_congr rfl ?_
        intro w _
        simp only [pc_head, pc_tail, Bool.toNat_false, Bool.toNat_true,
          Nat.zero_add, Nat.add_zero, show (1 : ℕ) + 1 = 2 by rfl,
          show first 0 = 1 by norm_num [first],
          show first 1 = 71/100 by norm_num [first],
          show first 2 = 1 by norm_num [first]]
        ring
      _ = _ := by rw [prefix_sum (show g ≤ d by omega), pow_succ]; ring

def charge (g : ℕ) : Charge g where
  value c := first (c 1) * ∏ i ∈ range (g-1), toll (c (1+i+1))
  mean := 171/200 * (3309/1000)^(g-1)
  nonneg := by positivity
  average := by
    intro d h hg
    cases d with
    | zero => omega
    | succ d =>
      calc
        _ = 4 * (∑ w : Word (2*d), first (pc w 0) * ∏ k ∈ range (g-1), toll (pc w (k+1))) := by
          rw [Nat.mul_succ 2 d]
          refine (sum_pairs (2*d) (fun w : Word (2*d+2) =>
            first (pc w (0+1)) * ∏ k ∈ range (g-1), toll (pc w (1+k+1)))).trans ?_
          rw [mul_sum]
          refine sum_congr rfl ?_
          intro w _
          simp only [show ∀ i : ℕ, 1+i+1 = i+1+1 by intro i; omega,
            pc_tail]
          ring
        _ = _ := by
          rw [head_sum (show g-1+1 ≤ d by omega), pow_succ]
          ring

end CollatzDeltaOne.Positive.Windows.Fold
end
