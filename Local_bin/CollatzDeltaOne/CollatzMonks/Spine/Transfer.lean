import CollatzMonks.Spine.Progression

namespace CollatzMonks
open Filter

lemma positive_share (hp : CX_POS) :
    ∃ d L : ℕ, ∀ N : ℕ, L ≤ N → N < d * A N := by
  obtain ⟨δ, hδ, ht⟩ := hp
  obtain ⟨d, hd⟩ := exists_nat_gt (2 / δ)
  have hd' : (2 : ℝ) < (d : ℝ) * δ := (div_lt_iff₀ hδ).mp hd
  have hd0 : (0 : ℝ) < d := lt_trans (by positivity : (0 : ℝ) < 2 / δ) hd
  obtain ⟨L, hL⟩ := eventually_atTop.1
    ((tendsto_order.1 ht).1 (δ/2) (by linarith))
  refine ⟨d, L+1, ?_⟩
  intro N hN
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hr : δ/2 < (A N : ℝ) / N := hL N (by omega)
  have hx := (lt_div_iff₀ hn).mp hr
  have hy : (N : ℝ) < (d : ℝ) * (A N : ℝ) := by
    nlinarith only [mul_lt_mul_of_pos_left hx hd0, mul_lt_mul_of_pos_right hd' hn]
  exact_mod_cast hy

theorem solved (hp : CX_POS) (ha : CX_ARITH) : SolvedAP := by
  obtain ⟨d, L, hd⟩ := positive_share hp
  intro j
  by_contra hj
  obtain ⟨m, T, hm, hu⟩ := ha (2*d) (L+2*j+1)
  have hs := scale_large m
  have hA := hd (4^m) (by omega)
  have hB := lower T j m hj (by omega)
  have bad : 4^m*m < 2*d*A (4^m)*B T (4^m) := by
    calc
      4^m*m < d*A (4^m)*m := Nat.mul_lt_mul_of_pos_right hA (by omega)
      _ ≤ d*A (4^m)*(2*B T (4^m)) := Nat.mul_le_mul_left _ hB
      _ = _ := by ring
  exact (not_lt_of_ge hu) bad

end CollatzMonks
