import OldroydBConcentration.Spine.Grid
import OldroydBConcentration.Spine.Pivots

/-!
Each arithmetic progression uses a single residue row of the finite grid.
The initial column is the quotient of the initial cell index by M.
-/

namespace OldroydBConcentration

/-- If the last vertex is at most H times the step, its column is strictly
below H. Exact multiples of the step belong to the preceding column. -/
theorem last_column_lt {M n a m H : ℕ} (hm : 0 < M) (hn : 0 < n) (ha : 0 < a)
    (h : a + m * n ≤ H * n) : grid M n a / M + m < H := by
  have hd : M * (grid M n a / M) ≤ grid M n a := by
    have hr := Nat.mod_add_div (grid M n a) M
    omega
  have hcell : M * (grid M n a / M + m) ≤ grid M n (a + m * n) := by
    rw [grid_step hm hn ha m, Nat.mul_add, Nat.mul_comm M m]
    exact Nat.add_le_add hd (le_refl _)
  have hfirst := (grid_spec hm hn (show 0 < a + m * n by omega)).1
  by_contra ht
  have hcol : H ≤ grid M n a / M + m := le_of_not_gt ht
  have hmul := Nat.mul_le_mul_right n ((Nat.mul_le_mul_left M hcol).trans hcell)
  rw [Nat.mul_assoc M H n] at hmul
  exact (not_le_of_gt hfirst) ((Nat.mul_le_mul_left M h).trans hmul)

/-- A finite family of successful pivot checks bounds every maximal run.
The two conclusions share the identical rate table. -/
theorem paths_of_checks {M K A E D H B : ℕ} {Q : ℕ → ℕ → ℕ} (hm : 0 < M)
    (checks : ∀ r < M, pivots (Q r) K A E D H B = true) :
    FullBound (rate M K Q) ((A : ℝ) / 1000000000) ((E : ℝ) / 1000000000) ∧
    ShortBound (rate M K Q) D H ((B : ℝ) / 1000000000) := by
  have hrow (n a : ℕ) (hn : 0 < n) (ha : 0 < a) :
      (fun k => rate M K Q n (a + k * n)) =
      (fun k => (Q (grid M n a % M) (min (grid M n a / M + k) K) : ℝ) /
        1000000000) := by
    funext k
    exact rate_step hm hn ha k
  constructor
  · apply full_of_cert
    intro n a m hn ha
    rw [hrow n a hn ha]
    exact (pivots_sound (checks (grid M n a % M) (Nat.mod_lt _ hm))
      (grid M n a / M) m).1
  · apply short_of_cert
    intro n a m hn ha hsmall
    rw [hrow n a hn ha]
    apply (pivots_sound (checks (grid M n a % M) (Nat.mod_lt _ hm))
      (grid M n a / M) m).2
    rcases hsmall with hlen | hend
    · exact Or.inl hlen
    · exact Or.inr (last_column_lt hm hn ha hend)

end OldroydBConcentration
