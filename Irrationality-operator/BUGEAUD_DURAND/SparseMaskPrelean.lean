import BUGEAUD_DURAND.IntrinsicMeasurePrelean
import Mathlib.Algebra.Order.Floor.Semiring

/-! Deterministic sparse blocks of forced zeros. The free-count inequality
is proved uniformly at *every* digit depth, not merely stage endpoints.
This eliminates the only geometric counting input of the intrinsic law.
Source-only PreLean. -/
namespace BugeaudDurand.SparseMask

open Set Filter MeasureTheory
open scoped ENNReal BigOperators NNReal
open BugeaudDurand.Prefix BugeaudDurand.Cover BugeaudDurand.IntrinsicMeasure
open BugeaudDurand.Contraction BugeaudDurand.UniformGrid

noncomputable section

/-- Each new block has free gap [p,n) and forced-zero segment [n,m).
The gap is large enough that it alone carries a fraction a of depth m. -/
structure Block (T a : ℝ) (p : ℕ) where
  n : ℕ
  m : ℕ
  prev_lt_start : p < n
  start_lt_end : n < m
  exponent_lt_end : T*(n:ℝ) < (m:ℝ)
  gap : a*(m:ℝ) ≤ (n:ℝ) - (p:ℝ)

/-- The next block is elementary Archimedean choice.
For 1<T and 0<a<1/T, choose n so (1-aT)n > p+2a. -/
theorem BD_block_exists (T a : ℝ) (hT : 1 < T) (ha : 0 < a)
    (haT : a*T < 1) (p : ℕ) : Nonempty (Block T a p) := by
  have hd : 0 < 1-a*T := sub_pos.mpr haT
  obtain ⟨n,hn⟩ := exists_nat_gt
    (max (p:ℝ) (((p:ℝ)+2*a)/(1-a*T)))
  have hpR : (p:ℝ) < (n:ℝ) := (le_max_left _ _).trans_lt hn
  have hp : p < n := by exact_mod_cast hpR
  have hnR : (0:ℝ) < n := (Nat.cast_nonneg p).trans_lt hpR
  have hlarge : ((p:ℝ)+2*a)/(1-a*T) < (n:ℝ) :=
    (le_max_right _ _).trans_lt hn
  have hmul := (div_lt_iff₀ hd).mp hlarge
  let m := Nat.ceil (T*(n:ℝ))+1
  have hc : T*(n:ℝ) ≤ (Nat.ceil (T*(n:ℝ)) : ℝ) := Nat.le_ceil _
  have hc' : (Nat.ceil (T*(n:ℝ)) : ℝ) < T*(n:ℝ)+1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by linarith) hnR.le)
  have he : T*(n:ℝ) < (m:ℝ) := by
    dsimp [m]
    push_cast
    linarith
  have he' : (m:ℝ) ≤ T*(n:ℝ)+2 := by
    dsimp [m]
    push_cast
    linarith
  have hnmR : (n:ℝ) < (m:ℝ) :=
    (by simpa using mul_lt_mul_of_pos_right hT hnR : (n:ℝ) < T*(n:ℝ)).trans he
  have hnm : n < m := by exact_mod_cast hnmR
  have hgap : a*(m:ℝ) ≤ (n:ℝ)-(p:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left he' ha.le
    nlinarith only [hh,hmul]
  exact ⟨⟨n,m,hp,hnm,he,hgap⟩⟩

/-- The selected sequence is recursive only on the previous endpoint. -/
def pickBlock (T a : ℝ) (hT : 1 < T) (ha : 0 < a) (haT : a*T < 1)
    (p : ℕ) : Block T a p :=
  Classical.choice (BD_block_exists T a hT ha haT p)

/-- Abstract deterministic block sequence, carrying just the finite
inequality at each stage. The canonical construction is given below. -/
structure SparseBlocks (T a : ℝ) where
  E : ℕ → ℕ
  root : E 0 = 0
  block : ∀ j, Block T a (E j)
  next : ∀ j, E (j+1) = (block j).m

def ends (T a : ℝ) (hT : 1 < T) (ha : 0 < a) (haT : a*T < 1) : ℕ → ℕ
  | 0 => 0
  | j+1 => (pickBlock T a hT ha haT (ends T a hT ha haT j)).m

def sparseBlocks (T a : ℝ) (hT : 1 < T) (ha : 0 < a) (haT : a*T < 1) :
    SparseBlocks T a where
  E := ends T a hT ha haT
  root := rfl
  block := fun j => pickBlock T a hT ha haT (ends T a hT ha haT j)
  next := fun j => rfl

variable {T a : ℝ} (B : SparseBlocks T a)

def start (j : ℕ) : ℕ := (B.block j).n

theorem BD_start_after_end (j : ℕ) : B.E j < start B j :=
  (B.block j).prev_lt_start

theorem BD_start_before_next (j : ℕ) : start B j < B.E (j+1) := by
  rw [B.next]
  exact (B.block j).start_lt_end

theorem BD_ends_strict : StrictMono B.E :=
  strictMono_nat_of_lt_succ fun j => (BD_start_after_end B j).trans (BD_start_before_next B j)

theorem BD_starts_strict : StrictMono (start B) :=
  strictMono_nat_of_lt_succ fun j =>
    (BD_start_before_next B j).trans (BD_start_after_end B (j+1))

theorem BD_block_exponent (j : ℕ) : T*(start B j : ℝ) < (B.E (j+1) : ℝ) := by
  rw [B.next]
  exact (B.block j).exponent_lt_end

theorem BD_block_gap (j : ℕ) :
    a*(B.E (j+1):ℝ) ≤ (start B j:ℝ)-(B.E j:ℝ) := by
  rw [B.next]
  exact (B.block j).gap

/-- All and only positions outside the prescribed forced-zero blocks
are free. The argument is uniform over every finite prefix. -/
def freeMask (i : ℕ) : Bool := by
  classical
  exact decide (¬ ∃ j, start B j ≤ i ∧ i < B.E (j+1))

theorem BD_freeMask_iff (i : ℕ) :
    freeMask B i = true ↔ ¬ ∃ j, start B j ≤ i ∧ i < B.E (j+1) := by
  classical
  simp [freeMask]

theorem BD_free_gap (j i : ℕ) (hl : B.E j ≤ i) (hu : i < start B j) :
    freeMask B i = true := by
  apply (BD_freeMask_iff B i).mpr
  rintro ⟨k,hk,hk'⟩
  by_cases hkj : k < j
  · have he := (BD_ends_strict B).monotone (Nat.succ_le_of_lt hkj)
    exact (not_lt_of_ge (he.trans hl)) hk'
  · have hs := (BD_starts_strict B).monotone (Nat.le_of_not_gt hkj)
    exact (not_le_of_gt (hu.trans_le hs)) hk

theorem BD_forced_block (j i : ℕ) (hl : start B j ≤ i) (hu : i < B.E (j+1)) :
    freeMask B i = false := by
  cases h : freeMask B i
  · rfl
  · exact False.elim ((BD_freeMask_iff B i).mp h ⟨j,hl,hu⟩)

theorem BD_freeCount_mono : Monotone (freeCount (freeMask B)) := by
  intro k n hkn
  unfold freeCount freePositions
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hr,hf⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hr).trans_le hkn),hf⟩

theorem BD_free_gap_subset (j k : ℕ) (hk : k ≤ start B j) :
    Finset.Ico (B.E j) k ⊆ freePositions (freeMask B) k := by
  intro i hi
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hi
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hu,BD_free_gap B j i hl (hu.trans_le hk)⟩

theorem BD_free_gap_card (j : ℕ) :
    start B j-B.E j ≤ freeCount (freeMask B) (start B j) := by
  have h := Finset.card_le_card (BD_free_gap_subset B j (start B j) le_rfl)
  simpa [freeCount,Nat.card_Ico] using h

/-- At every block endpoint the most recent free gap suffices for
the entire required lower density, even ignoring earlier free bits. -/
theorem BD_freeCount_end (ha : 0 ≤ a) (j : ℕ) :
    a*(B.E j:ℝ) ≤ (freeCount (freeMask B) (B.E j):ℝ) := by
  cases j with
  | zero => rw [B.root]; simp [freeCount,freePositions]
  | succ j =>
    have hcard := BD_free_gap_card B j
    have hcast : ((start B j-B.E j:ℕ):ℝ) ≤
        (freeCount (freeMask B) (start B j):ℝ) := by exact_mod_cast hcard
    rw [Nat.cast_sub (BD_start_after_end B j).le] at hcast
    have hmono := BD_freeCount_mono B (BD_start_before_next B j).le
    exact (BD_block_gap B j).trans (hcast.trans (by exact_mod_cast hmono))

/-- Within each free gap, exactly those new coordinates are available.
A lower bound by their count is all that the dimension argument needs. -/
theorem BD_freeCount_grows_in_gap (j k : ℕ) (hl : B.E j ≤ k)
    (hu : k ≤ start B j) :
    freeCount (freeMask B) (B.E j) + (k-B.E j) ≤ freeCount (freeMask B) k := by
  classical
  let P := freePositions (freeMask B) (B.E j)
  let G := Finset.Ico (B.E j) k
  have hp : P ⊆ freePositions (freeMask B) k := by
    intro i hi
    obtain ⟨hr,hf⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hr).trans_le hl),hf⟩
  have hg : G ⊆ freePositions (freeMask B) k := BD_free_gap_subset B j k hu
  have hd : Disjoint P G := by
    apply Finset.disjoint_left.mpr
    intro i hi hg'
    have hlt : i < B.E j := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    exact (not_le_of_gt hlt) (Finset.mem_Ico.mp hg').1
  have hcard := Finset.card_le_card (Finset.union_subset hp hg)
  rw [Finset.card_union_of_disjoint hd] at hcard
  simpa [P,G,freeCount,Nat.card_Ico] using hcard

/-- This is the analytically essential inequality: no bad intermediate
scale between the chosen truncations can lose the lower density. -/
theorem BD_freeCount_all (ha : 0 ≤ a) (ha1 : a ≤ 1) (k : ℕ) :
    a*(k:ℝ) ≤ (freeCount (freeMask B) k : ℝ) := by
  obtain ⟨j,hlo,hhi⟩ := BD_depth_brackets B.E (BD_ends_strict B) B.root k
  by_cases hk : k ≤ start B j
  · have he := BD_freeCount_end B ha j
    have hc := BD_freeCount_grows_in_gap B j k hlo hk
    have hcR : (freeCount (freeMask B) (B.E j):ℝ) + ((k-B.E j:ℕ):ℝ) ≤
        (freeCount (freeMask B) k:ℝ) := by exact_mod_cast hc
    rw [Nat.cast_sub hlo] at hcR
    have hdiff : 0 ≤ (k:ℝ)-(B.E j:ℝ) := sub_nonneg.mpr (by exact_mod_cast hlo)
    have hx := mul_le_mul_of_nonneg_right ha1 hdiff
    nlinarith only [he,hcR,hx]
  · have hstart : start B j ≤ k := le_of_lt (lt_of_not_ge hk)
    have hc := BD_free_gap_card B j
    have hcR : ((start B j-B.E j:ℕ):ℝ) ≤
        (freeCount (freeMask B) (start B j):ℝ) := by exact_mod_cast hc
    rw [Nat.cast_sub (BD_start_after_end B j).le] at hcR
    have hm := BD_freeCount_mono B hstart
    have hmR : (freeCount (freeMask B) (start B j):ℝ) ≤
        (freeCount (freeMask B) k:ℝ) := by exact_mod_cast hm
    have hhiR : (k:ℝ) ≤ (B.E (j+1):ℝ) := by exact_mod_cast hhi
    exact (mul_le_mul_of_nonneg_left hhiR ha).trans
      ((BD_block_gap B j).trans (hcR.trans hmR))

/-- Instantiates the actual masked product law. No free-count premise
remains; a numerical exponent inequality is enough. -/
theorem BD_sparse_uniform_grid (ha : 0 ≤ a) (ha1 : a ≤ 1) (s : ℝ)
    (hs : s*Real.log 3 ≤ a*Real.log 2) :
    UniformGrid (maskedLaw (freeMask B)) s 0 := by
  apply BD_masked_grid
  intro k hk
  have hcount := BD_freeCount_all B ha ha1 k
  have hlog : 0 ≤ Real.log (2:ℝ) := (Real.log_pos (by norm_num)).le
  have h₁ := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg k)
  have h₂ := mul_le_mul_of_nonneg_right hcount hlog
  nlinarith only [h₁,h₂]

#print axioms BD_block_exists
#print axioms BD_freeCount_end
#print axioms BD_freeCount_all
#print axioms BD_sparse_uniform_grid

end
end BugeaudDurand.SparseMask
