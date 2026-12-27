import HLChan.Signed599.Spine.Dyadic
import HLChan.Signed599.Spine.Sums
import HLChan.Signed599.Spine.Threshold

/-! Block minima written as bounded existence, no choices of minimizers. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Filter
open scoped Classical

namespace MasterPackage.HardyLittlewood.Signed599

def blockExponent (i h : ℕ) : ℕ := h / (Nat.sqrt i + 1)

def blockCount (i h : ℕ) : ℕ := 2 ^ (h - blockExponent i h)

def blockSize (i h : ℕ) : ℕ := 2 ^ blockExponent i h

def block (i h j : ℕ) : Finset ℕ :=
  let a := 2 ^ h + j * blockSize i h
  Finset.Ico a (a + blockSize i h)

theorem block_partition (i h : ℕ) :
    blockCount i h * blockSize i h = 2 ^ h := by
  have ht : blockExponent i h ≤ h := Nat.div_le_self _ _
  rw [blockCount, blockSize, ← pow_add, Nat.sub_add_cancel ht]

theorem block_nonempty (i h j : ℕ) : (block i h j).Nonempty := by
  refine ⟨2 ^ h + j * blockSize i h, Finset.mem_Ico.mpr ⟨le_rfl, ?_⟩⟩
  exact Nat.lt_add_of_pos_right (by unfold blockSize; positivity)

theorem block_start {i h j N : ℕ} (hm : N ∈ block i h j) : 2 ^ h ≤ N :=
  le_trans (Nat.le_add_right _ _) (Finset.mem_Ico.mp hm).1

def EventuallyHits (i : ℕ) (Q : ℕ → Prop) : Prop :=
  ∀ᶠ h : ℕ in atTop, ∀ j : ℕ, j < blockCount i h →
    ∃ N ∈ block i h j, Q N

def Success (i : ℕ) : Prop :=
  EventuallyHits i fun N => Pass i (lengthX i N) (V599 i N)

def Statement : Prop := Thick Success

theorem height_lt_start (h : ℕ) : h < 2 ^ h := by
  induction h with
  | zero => norm_num
  | succ h ih => rw [pow_succ]; omega

theorem hits_mono {i : ℕ} {P Q : ℕ → Prop} (hp : EventuallyHits i P)
    (ht : ∀ᶠ N : ℕ in atTop, P N → Q N) : EventuallyHits i Q := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ht
  unfold EventuallyHits at hp ⊢
  filter_upwards [hp, eventually_ge_atTop N₀] with h hh hlate
  intro j hj
  obtain ⟨N, hm, hw⟩ := hh j hj
  exact ⟨N, hm, hN₀ N (hlate.trans ((height_lt_start h).le.trans (block_start hm))) hw⟩

theorem success_iff (i : ℕ) :
    Success i ↔ EventuallyHits i (fun N =>
      (V599 i N : ℝ) ≤ (lengthX i N : ℝ) ^ nu i) := by
  simp only [Success, EventuallyHits, pass_iff]

theorem success_of_eventually {i : ℕ}
    (h : ∀ᶠ N : ℕ in atTop, (V599 i N : ℝ) ≤ (lengthX i N : ℝ) ^ nu i) :
    Success i := by
  apply (success_iff i).mpr
  have ht : EventuallyHits i (fun _ => True) := by
    apply Filter.Eventually.of_forall
    intro h j _
    obtain ⟨N, hN⟩ := block_nonempty i h j
    exact ⟨N, hN, trivial⟩
  exact hits_mono ht (h.mono fun _ hx _ => hx)

def InBand (m j i : ℕ) : Prop :=
  m ≤ i ∧ j * 2 ^ (i - m + 1) < numerator i ∧
    numerator i < (j + 1) * 2 ^ (i - m + 1)

def DenseIndices (P : ℕ → Prop) : Prop :=
  ∀ m j : ℕ, j < 2 ^ m → ∀ n : ℕ,
    ∃ i : ℕ, 0 < i ∧ n ≤ i ∧ InBand m j i ∧ P i

theorem dense_of_thick {P : ℕ → Prop} (ht : Thick P) : DenseIndices P := by
  intro m j hj n
  obtain ⟨i, hi, hl, hm, hp, h₁, h₂⟩ := thick_dyadic ht m j n hj
  exact ⟨i, hi, hl, ⟨hm, h₁, h₂⟩, hp⟩

theorem dense_mono {P Q : ℕ → Prop} (hp : DenseIndices P)
    (ht : ∀ i : ℕ, 0 < i → P i → Q i) : DenseIndices Q := by
  intro m j hj n
  obtain ⟨i, hi, hl, hb, h⟩ := hp m j hj n
  exact ⟨i, hi, hl, hb, ht i hi h⟩

theorem dense_small_exponents (h : Statement) {ε : ℝ} (he : 0 < ε) :
    DenseIndices (fun i => EventuallyHits i fun N =>
      (V599 i N : ℝ) ≤ (lengthX i N : ℝ) ^ ε) := by
  intro m j hj n
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (eventually_nu he)
  obtain ⟨i, hi, hl, hb, hs⟩ := dense_of_thick h m j hj (max n n₀)
  refine ⟨i, hi, (le_max_left _ _).trans hl, hb, ?_⟩
  apply hits_mono ((success_iff i).mp hs)
  apply Filter.Eventually.of_forall
  intro N hN
  have hx : 1 ≤ (lengthX i N : ℝ) := by
    exact_mod_cast (show 1 ≤ lengthX i N from lengthX_pos i N)
  exact hN.trans (Real.rpow_le_rpow_of_exponent_le hx (hn₀ i ((le_max_right _ _).trans hl)))

end MasterPackage.HardyLittlewood.Signed599
end
