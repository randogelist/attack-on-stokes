import CollatzDeltaOne.GoodPaths.Continuity
import CollatzDeltaOne.Prefix

/-!
Hit a positive cell by a start in the inverse tree of 4. Refining the
requested residue by two ternary digits keeps the start off the cycle.
The single summand at that cut then gives a positive reserve at all
sufficiently large depths.
-/

namespace CollatzDeltaOne.GoodPaths
open CollatzAP Finset Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem cell_node (t a : ℕ) :
    ∃ s y : ℕ, y ∈ Inverse.layer s ∧ y % (3^t) = a % (3^t) := by
  let b := a % (3^t) + 3 * 3^t
  have hp : 0 < (3 : ℕ)^t := by positivity
  have hb : b < 3^(t+2) := by
    change a % (3^t) + 3 * 3^t < 3^(t+2)
    rw [pow_add, show (3 : ℕ)^2 = 9 by decide]
    have hr := Nat.mod_lt a hp
    omega
  obtain ⟨y,hm,_,hr⟩ := odd_meets_ternary_residue (t+2) b 1 (by decide)
  rw [Nat.mod_eq_of_lt hb] at hr
  have hy : 2 < y := by
    have hle : b ≤ y := by rw [← hr]; exact Nat.mod_le _ _
    unfold b at hle
    omega
  have hres : y % (3^t) = a % (3^t) := by
    let k := y / (3^(t+2))
    have he : b + 3^(t+2) * k = y := by
      rw [← hr]
      exact Nat.mod_add_div y (3^(t+2))
    have hl : y = a % (3^t) + 3^t * (3 + 3^2 * k) := by
      refine he.symm.trans ?_
      unfold b
      rw [pow_add]
      ring
    rw [hl, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.mod_lt a hp)]
  have hhit : CollatzDensity.Predecessor 1 y :=
    ⟨by omega, (CollatzDensity.terminates_iff_ordinary y).mp
      ((terminates_iff_meets_one y).mpr (meets_symm hm))⟩
  rcases (Inverse.mem_success_iff y).mp hhit with h | h | ⟨s,hs⟩
  · omega
  · omega
  · exact ⟨s,y,hs,hres⟩

private theorem atNode_eq_W (t y : ℕ) : Inverse.atNode t y = W t y := by
  simp only [Inverse.atNode, W, op, fiber, mul_one]

private theorem keep_node {s y : ℕ} (hy : y ∈ Inverse.layer s) (u : ℕ)
    (hd : 1/14 ≤ D u y) :
    Inverse.factor s y * (1/14) ≤ Inverse.weight (s+u) := by
  rw [Inverse.cut]
  calc
    _ ≤ Inverse.factor s y * Inverse.atNode u y := by
      rw [atNode_eq_W]
      exact mul_le_mul_of_nonneg_left (hd.trans (K_le u y)) (Inverse.factor_nonneg s y)
    _ ≤ _ := by
      refine Finset.single_le_sum (f := fun n => Inverse.factor s n * Inverse.atNode u n)
        (fun n _ => mul_nonneg (Inverse.factor_nonneg s n) ?_) hy
      rw [atNode_eq_W]
      exact op_nonneg u (f := fun _ => 1) (fun _ _ => zero_le_one) n

theorem positive_of_cell (h : ∃ t a : ℕ, 0 < a ∧
    ∀ y : ℕ, 0 < y → y % (3^t) = a % (3^t) →
      ∀ u : ℕ, t ≤ u → 1/14 ≤ D u y) :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY := by
  obtain ⟨t,a,_,hc⟩ := h
  obtain ⟨s,y,hy,hr⟩ := cell_node t a
  have hd := hc y (Inverse.layer_positive hy) hr
  obtain ⟨A,hA,_,hu,ht⟩ := density_limit
  have hl : Inverse.factor s y * (1/14) ≤ 4 * A := by
    apply Inverse.lower_of_frequent hA
    intro ε he
    refine frequently_atTop.2 ?_
    intro N
    exact ⟨s+(t+N), by omega, (sub_le_self _ he.le).trans
      (keep_node hy (t+N) (hd _ (by omega)))⟩
  have hp : 0 < Inverse.factor s y * (1/14) := by
    unfold Inverse.factor
    positivity
  have ha : 0 < A := by linarith only [hp,hl]
  exact ⟨A / drift, div_pos ha drift_pos, hu, ht⟩

end
end CollatzDeltaOne.GoodPaths
