import CollatzDeltaOne.GoodPaths.PrefixFloor

/-!
For B > 0, the first cutoff after B*k already requires k+1 hits.
Its witness horizon works for every cutoff through B*(k+1).
For a general ratio a/b we can use multiples of b and cancel b.
-/
namespace CollatzDeltaOne.GoodPaths
open Filter Topology
noncomputable section
set_option autoImplicit false

theorem witnessed_mono_left {X Y : ℕ} (h : X ≤ Y) (T : ℕ) :
    witnessed X T ⊆ witnessed Y T := by
  intro n hn
  obtain ⟨hi,hw⟩ := (mem_witnessed X T n).mp hn
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
  exact (mem_witnessed Y T n).mpr ⟨Finset.mem_Icc.mpr ⟨hl,hu.trans h⟩,hw⟩

/-- The same horizon T covers the entire block. -/
theorem prefix_of_block {B k X T : ℕ} (hlo : B*k < X) (hhi : X ≤ B*(k+1))
    (hw : k < (witnessed (B*k+1) T).card) :
    X ≤ B * (witnessed X T).card := by
  have hm := Finset.card_le_card (witnessed_mono_left (Nat.succ_le_of_lt hlo) T)
  exact hhi.trans (Nat.mul_le_mul_left B ((Nat.succ_le_of_lt hw).trans hm))

/-- Exact reduction for a fixed denominator, including the first block. -/
theorem all_iff_blocks {B : ℕ} (hB : 0 < B) :
    (∀ X : ℕ, 0 < X → PrefixTest B X) ↔
      ∀ k : ℕ, ∃ T : ℕ, k < (witnessed (B*k+1) T).card := by
  constructor
  · intro h k
    obtain ⟨T,hw⟩ := h (B*k+1) (Nat.succ_pos _)
    refine ⟨T,lt_of_not_ge ?_⟩
    intro hle
    exact (not_lt_of_ge (Nat.mul_le_mul_left B hle))
      (show B*k < B * (witnessed (B*k+1) T).card from hw)
  · intro h X hx
    cases X with
    | zero => exact (lt_irrefl 0 hx).elim
    | succ n =>
      obtain ⟨T,hw⟩ := h (n/B)
      have hi : n < B * (n/B+1) := by
        rw [Nat.mul_comm B]
        exact (Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_succ_self _)
      exact ⟨T,prefix_of_block (Nat.lt_succ_of_le (Nat.mul_div_le n B))
        (Nat.succ_le_of_lt hi) hw⟩

theorem positive_iff_blocks :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔
      ∃ B : ℕ, 0 < B ∧ ∀ k : ℕ, ∃ T : ℕ, k < (witnessed (B*k+1) T).card := by
  rw [positive_iff_all]
  constructor
  · rintro ⟨B,hB,h⟩
    exact ⟨B,hB,(all_iff_blocks hB).mp h⟩
  · rintro ⟨B,hB,h⟩
    exact ⟨B,hB,(all_iff_blocks hB).mpr h⟩

/-- Cancel b in the comparison before evaluating either large product. -/
theorem ratio_at_multiple {b : ℕ} (hb : 0 < b) (a k : ℕ) :
    RatioTest a b (b*k) ↔ ∃ T : ℕ, a*k ≤ (witnessed (b*k) T).card := by
  unfold RatioTest
  constructor
  · rintro ⟨T,hw⟩
    rw [mul_left_comm a b k] at hw
    refine ⟨T,le_of_not_gt ?_⟩
    intro hlt
    exact (not_lt_of_ge hw) (Nat.mul_lt_mul_of_pos_left hlt hb)
  · rintro ⟨T,hw⟩
    refine ⟨T,?_⟩
    rw [mul_left_comm a b k]
    exact Nat.mul_le_mul_left b hw

/-- Only one integer product is needed in the count comparison. The
strict threshold on a is symbolic and the quantifiers remain essential. -/
theorem explicit_iff_multiples :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY ↔
      ∀ b : ℕ, 0 < b → ∀ a : ℕ, (a:ℝ) < lower * b →
        ∃ k : ℕ, 0 < k ∧ ∃ T : ℕ, a*k ≤ (witnessed (b*k) T).card := by
  constructor
  · rintro ⟨_,δ,hl,_,ht⟩ b hb a ha
    have hr : (a:ℝ) / b < δ :=
      ((div_lt_iff₀ (Nat.cast_pos.mpr hb : 0 < (b:ℝ))).mpr ha).trans_le hl
    obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (lt_mem_nhds hr))
    have hx : N+1 ≤ b*(N+1) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (N+1) (show 1 ≤ b from hb)
    have hh : (a:ℝ) / b < share (b*(N+1)) := hN _ ((Nat.le_succ N).trans hx)
    exact ⟨N+1,Nat.succ_pos N,(ratio_at_multiple hb a (N+1)).mp
      ((ratio_iff_share a hb ((Nat.succ_pos N).trans_le hx)).mpr hh.le)⟩
  · intro h
    apply explicit_iff_prefix_floor.mpr
    unfold PrefixFloor
    intro b hb a ha
    obtain ⟨k,hk,hw⟩ := h b hb a
      ((div_lt_iff₀ (Nat.cast_pos.mpr hb : 0 < (b:ℝ))).mp ha)
    have hx : b ≤ b*k := by
      simpa only [mul_one] using Nat.mul_le_mul_left b (show 1 ≤ k from hk)
    exact ⟨b*k,hx,(ratio_at_multiple hb a k).mpr hw⟩

#print axioms CollatzDeltaOne.GoodPaths.positive_iff_blocks
#print axioms CollatzDeltaOne.GoodPaths.explicit_iff_multiples

end
end CollatzDeltaOne.GoodPaths
