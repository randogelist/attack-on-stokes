import LihWang.CrossIndex
import LihWang.Spine.Centered

/-! Hitman #02, sparse Lih–Wang. Discharge the finite coefficient
assumptions of the earlier transfer for both orientations. -/

namespace LihWang
variable {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

theorem cyclesFor_of_ds (hA : DS A) : CyclesFor A r := by
  intro hr hd hs
  have hr2 : r ≤ r^2 := by nlinarith
  exact cycleInput_of_ds (by omega) hA hs (by omega)

/-- Three explicit chord estimates for a doubly stochastic matrix differing
from the uniform matrix on at most r rows or at most r columns. -/
theorem sparse_cutoffs (hn : 1 ≤ n) (hA : DS A)
    (hs : RowSupport A r ∨ RowSupport A.transpose r) : Cutoffs A r :=
  LihWang.main hn hA hs ⟨cyclesFor_of_ds hA, cyclesFor_of_ds (ds_transpose hA)⟩

theorem sparse_chord128 (hn : 1 ≤ n) (hA : DS A)
    (hs : RowSupport A r ∨ RowSupport A.transpose r)
    (hd : 128 * r^2 ≤ n) (α : ℝ) (hl : 0 ≤ α) (hu : α ≤ 1) :
    ChordAt A α (3/10) :=
  (sparse_cutoffs hn hA hs).1 hd α hl hu

theorem sparse_chord32 (hn : 1 ≤ n) (hA : DS A)
    (hs : RowSupport A r ∨ RowSupport A.transpose r)
    (hd : 32 * r^2 ≤ n) (α : ℝ) (hl : 0 ≤ α) (hu : α ≤ 1) :
    ChordAt A α (1/12) :=
  (sparse_cutoffs hn hA hs).2.1 hd α hl hu

theorem sparse_chord16 (hn : 1 ≤ n) (hA : DS A)
    (hs : RowSupport A r ∨ RowSupport A.transpose r)
    (hd : 16 * r^2 ≤ n) (α : ℝ) (hl : 1/2 ≤ α) (hu : α ≤ 1) :
    ChordAt A α (1/20) :=
  (sparse_cutoffs hn hA hs).2.2 hd α hl hu

theorem lih_wang_sparse (hn : 1 ≤ n) (hA : DS A)
    (hs : RowSupport A r ∨ RowSupport A.transpose r)
    (hd : 16 * r^2 ≤ n) (α : ℝ) (hl : 1/2 ≤ α) (hu : α ≤ 1) :
    Matrix.permanent (α • J n + (1 - α) • A) ≤
      α * (J n).permanent + (1 - α) * A.permanent :=
  lih_wang_of_cycles hn hA hs
    ⟨cyclesFor_of_ds hA, cyclesFor_of_ds (ds_transpose hA)⟩ hd α hl hu

-- BX02g
#check coeff_ordered
#check ordered_two
#check ordered_three
#check cycle_quadratic
#check cycle_cubic

-- BX02h
#check cost_le_weight
#check pattern_bound
#check labelSum_step
#check energy_bound
#check centered_bound
#check ordered_weighted
#check desc_lower
#check cycle_weighted
#check cycleInput_of_ds

-- Sparse conclusions
#check cyclesFor_of_ds
#check sparse_cutoffs
#check sparse_chord128
#check sparse_chord32
#check sparse_chord16
#check lih_wang_sparse

end LihWang
