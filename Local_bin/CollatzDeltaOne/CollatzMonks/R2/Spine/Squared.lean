import CollatzMonks.Spine.Transfer

namespace CollatzMonks

/-- At arbitrarily large scales, the squared eventual success share times
the number of unresolved progression entries is at most m/k for k > 0. -/
def CX_ARITH_SQUARED : Prop :=
  ∀ k L : ℕ, ∃ m T : ℕ, L ≤ m ∧
    k * (A (4^m))^2 * B T (4^m) ≤ (4^m)^2 * m

namespace R2

lemma obstruction {N d a b m : ℕ} (hm : 0 < m)
    (ha : N < d * a) (hb : m ≤ 2 * b) :
    N^2 * m < 2 * d^2 * a^2 * b := by
  have hs : N^2 < (d*a)^2 := by
    rw [sq, sq]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left N ha.le)
      (Nat.mul_lt_mul_of_pos_right ha (lt_of_le_of_lt (Nat.zero_le N) ha))
  calc
    N^2 * m < (d*a)^2 * m := Nat.mul_lt_mul_of_pos_right hs hm
    _ ≤ (d*a)^2 * (2*b) := Nat.mul_le_mul_left _ hb
    _ = _ := by ring

theorem solved (hp : CX_POS) (ha : CX_ARITH_SQUARED) : SolvedAP := by
  obtain ⟨d, L, hd⟩ := positive_share hp
  intro j
  by_contra hj
  obtain ⟨m, T, hm, hu⟩ := ha (2*d^2) (L+2*j+1)
  have hs := scale_large m
  have hA := hd (4^m) (by omega)
  have hB := lower T j m hj (by omega)
  exact (not_lt_of_ge hu) (obstruction (by omega) hA hB)

end R2
end CollatzMonks
