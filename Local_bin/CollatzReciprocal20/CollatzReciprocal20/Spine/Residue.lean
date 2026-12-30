import CollatzReciprocal20.Spine.Local

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace CollatzRS20
open Finset CollatzAP ConditionalClosure
open scoped Classical

def left (X : ℕ) := X / 2
def right (X : ℕ) := (3*X+1)/2

noncomputable def sample (j Y : ℕ) (g : ℕ → Prop) : Finset ℕ :=
  (Icc 1 Y).filter fun n => g (orbit (depth j) n)

def two (s : Finset ℕ) := s.filter (fun n => n % 3 = 2)

/-- The finite-time comparison to be proved. The predicate g is arbitrary. -/
def ResidueEstimate : Prop :=
  ∃ J : ℕ, ∀ j ≥ J, ∀ Y ≥ lowCut j, ∀ g : ℕ → Prop,
    3 * precision j * (two (sample j Y g)).card ≤
      precision j * (sample j Y g).card + Y

theorem size_separation {j : ℕ} (hj : 64 ≤ j) :
    1100010*j + depth j ≤ 2^j := by
  have hh : 2200020*j ≤ 2^j := by
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j hj ih => rw [pow_succ]; omega
  unfold depth
  omega

theorem initial_cost {j Y : ℕ} (hj : 64 ≤ j) (hY : lowCut j ≤ Y) :
    precision j * (2^depth j * threshold j) ≤ Y := by
  apply le_trans _ hY
  unfold precision threshold lowCut
  rw [← pow_add, ← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have := size_separation hj
  omega

theorem precision_le {j Y : ℕ} (hj : 64 ≤ j) (hY : lowCut j ≤ Y) :
    precision j ≤ Y := by
  refine le_trans ?_ hY
  unfold precision lowCut
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have := size_separation hj
  omega

private theorem scale_le (i n : ℕ) : n ≤ 2^i * orbit i n := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hh : orbit i n ≤ 2 * H (orbit i n) := by
      unfold H
      split <;> omega
    rw [orbit_succ, pow_succ, mul_assoc]
    exact ih.trans (Nat.mul_le_mul_left _ hh)

private theorem tail_shift {B n : ℕ} (h : OrbitTail B n) (i : ℕ) :
    OrbitTail B (orbit i n) := by
  refine ⟨lt_of_le_of_lt (Nat.zero_le _) (h.2 i), ?_⟩
  intro k
  rw [← orbit_add]
  exact h.2 _

private theorem sample_inclusion (j Y : ℕ) :
    sample j Y (OrbitTail (threshold j)) ⊆
      survivors j Y ∪ Icc 1 (2^depth j * threshold j) := by
  intro n hn
  obtain ⟨hn',ht⟩ := mem_filter.mp hn
  apply mem_union.mpr
  by_cases h : n ≤ 2^depth j * threshold j
  · exact Or.inr (mem_Icc.mpr ⟨(mem_Icc.mp hn').1,h⟩)
  left
  refine mem_filter.mpr ⟨hn', (mem_Icc.mp hn').1, ?_⟩
  intro i
  by_cases hi : i < depth j
  · by_contra! hsmall
    exact h ((scale_le i n).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi.le) hsmall))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
  rw [add_comm, orbit_add]
  exact ht.2 k

theorem survivors_balance {j Y : ℕ} (hj : 64 ≤ j) (hY : lowCut j ≤ Y)
    (h : ∀ g : ℕ → Prop, 3 * precision j * (two (sample j Y g)).card ≤
      precision j * (sample j Y g).card + Y) :
    3 * precision j * (two (survivors j Y)).card ≤
      precision j * (survivors j Y).card + 2 * Y := by
  let s := sample j Y (OrbitTail (threshold j))
  have hs : two (survivors j Y) ⊆ two s := by
    intro n hn
    obtain ⟨he,hmod⟩ := mem_filter.mp hn
    obtain ⟨hn',ht⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hn',tail_shift ht _⟩,hmod⟩
  have hcard : s.card ≤ (survivors j Y).card + 2^depth j * threshold j := by
    simpa only [s, Nat.card_Icc, Nat.add_sub_cancel] using
      (card_le_card (sample_inclusion j Y)).trans (card_union_le _ _)
  have hm := Nat.mul_le_mul_left (precision j) hcard
  rw [Nat.mul_add] at hm
  have hh : 3 * precision j * (two s).card ≤ precision j * s.card + Y :=
    h (OrbitTail (threshold j))
  have hc := initial_cost hj hY
  exact (Nat.mul_le_mul_left (3*precision j) (card_le_card hs)).trans
    (hh.trans (by omega))
end CollatzRS20
