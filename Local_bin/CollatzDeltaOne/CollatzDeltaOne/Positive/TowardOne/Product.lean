import CollatzDeltaOne.Positive.TowardOne.Chord

/-! Discard the factors outside the selected window and bound the rest
using the centered successors. -/
noncomputable section
namespace CollatzDeltaOne.Positive.TowardOne.Fan
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def factor (D : ℤ) (c : ℕ) (x : ℤ) : ℝ := if c = 1 then weight D x else 1

theorem factor_nonneg (D : ℤ) (c : ℕ) (x : ℤ) : 0 ≤ factor D c x := by
  unfold factor
  split
  · exact weight_nonneg D x
  · exact zero_le_one

private theorem segment (f : ℕ → ℝ) (h0 : ∀ k, 0 ≤ f k) (h1 : ∀ k, f k ≤ 1)
    {n v g : ℕ} (hv : v+(g+1) ≤ n) :
    (∏ k ∈ range n, f k) ≤ ∏ k ∈ range g, f (v+(k+1)) := by
  let m := n - (v+1+g)
  have he : n = v+1+g+m := by unfold m; omega
  have hp : (∏ k ∈ range (v+1), f k) ≤ 1 :=
    prod_le_one (fun _ _ => h0 _) (fun _ _ => h1 _)
  have hm : 0 ≤ ∏ k ∈ range g, f (v+1+k) :=
    Finset.prod_nonneg (fun _ _ => h0 _)
  have ht : (∏ k ∈ range m, f (v+1+g+k)) ≤ 1 :=
    prod_le_one (fun _ _ => h0 _) (fun _ _ => h1 _)
  have ht0 : 0 ≤ ∏ k ∈ range m, f (v+1+g+k) :=
    Finset.prod_nonneg (fun _ _ => h0 _)
  rw [he, prod_range_add f (v+1+g) m, prod_range_add f (v+1) g]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hp hm) ht ht0
    (mul_nonneg zero_le_one hm)).trans_eq ?_
  rw [one_mul, mul_one]
  refine prod_congr rfl ?_
  intro k _
  exact congrArg f (show v+1+k = v+(k+1) by omega)

theorem prod_window {i h j : ℕ} (z : Res h) (hij : i+j=h) (t : ℕ)
    {n : ℕ} (w : Word (2*n)) {v g : ℕ} (hv : v+(g+1) ≤ n) :
    prodDamp h z t j w ≤ ∏ k ∈ range g,
      factor ((3:ℤ)^(i+1)) (pc w (v+(k+1))) (red z t j (pc w) (v+(k+1))) := by
  unfold prodDamp
  refine (segment (fun k => damp (phaseAt h z t j w k) (pc w k))
    (fun _ => damp_nonneg _ _) (fun _ => damp_le_one _ _) hv).trans ?_
  refine Finset.prod_le_prod (fun _ _ => damp_nonneg _ _) ?_
  intro k _
  exact damp_weight z hij t w (v+(k+1))

theorem prod_nonneg (h : ℕ) (z : Res h) (t j : ℕ) {n : ℕ} (w : Word (2*n)) :
    0 ≤ prodDamp h z t j w :=
  prodDamp_nonneg h z t j w

end CollatzDeltaOne.Positive.TowardOne.Fan
end
