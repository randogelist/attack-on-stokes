import LihWang.Spine.Cutoffs

/-! Hitman #02. Native precompile, indexed against BX02g–BX02k.
The cycle calculations are explicit hypotheses of the general transfer. -/
namespace LihWang

variable {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

/-- The stronger chord at 128 and two further thresholds. -/
def Cutoffs (A : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) : Prop :=
  (128 * r^2 ≤ n → ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ChordAt A α (3/10)) ∧
  (32 * r^2 ≤ n → ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ChordAt A α (1/12)) ∧
  (16 * r^2 ≤ n → ∀ α : ℝ, 1/2 ≤ α → α ≤ 1 → ChordAt A α (1/20))

theorem uniform_cutoffs (n r : ℕ) : Cutoffs (J n) r :=
  ⟨fun _ α _ _ => chord_uniform n α _, fun _ α _ _ => chord_uniform n α _,
    fun _ α _ _ => chord_uniform n α _⟩

/-- This case needs no coefficient hypotheses. -/
theorem one_row_cutoffs (hn : 1 ≤ n) (hA : DS A) (hs : RowSupport A r)
    (hr : r ≤ 1) : Cutoffs A r := by
  rw [eq_J_of_one hn hA hs hr]
  exact uniform_cutoffs n r

def CyclesFor (A : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) : Prop :=
  2 ≤ r → 16 * r^2 ≤ n → RowSupport A r → CycleInput A r

theorem row_cutoffs (hn : 1 ≤ n) (hA : DS A) (hs : RowSupport A r)
    (h : CyclesFor A r) : Cutoffs A r := by
  by_cases hr : r ≤ 1
  · exact one_row_cutoffs hn hA hs hr
  have hr' : 2 ≤ r := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro hd α hl hu
    exact chord128 hr' hs (h hr' (by omega) hs) hd hl hu
  · intro hd α hl hu
    exact chord32 hr' hs (h hr' (by omega) hs) hd hl hu
  · intro hd α hl hu
    exact chord16 hr' hs hA (h hr' hd hs) hd hl hu

/-- Sparse Lih–Wang, with the remaining finite coefficient inputs
explicit for whichever orientation is supplied. -/
theorem main (hn : 1 ≤ n) (hA : DS A)
    (hs : RowSupport A r ∨ RowSupport A.transpose r)
    (h : CyclesFor A r ∧ CyclesFor A.transpose r) : Cutoffs A r := by
  rcases hs with hr | hc
  · exact row_cutoffs hn hA hr h.1
  · obtain ⟨h128, h32, h16⟩ := row_cutoffs hn (ds_transpose hA) hc h.2
    exact ⟨fun hd α hl hu => chord_of_transpose (h128 hd α hl hu),
      fun hd α hl hu => chord_of_transpose (h32 hd α hl hu),
      fun hd α hl hu => chord_of_transpose (h16 hd α hl hu)⟩

/-- Original half-chord shape, with the sparse and coefficient hypotheses. -/
theorem lih_wang_of_cycles (hn : 1 ≤ n) (hA : DS A)
    (hs : RowSupport A r ∨ RowSupport A.transpose r)
    (h : CyclesFor A r ∧ CyclesFor A.transpose r)
    (hd : 16 * r^2 ≤ n) (α : ℝ) (hl : 1/2 ≤ α) (hu : α ≤ 1) :
    Matrix.permanent (α • J n + (1 - α) • A) ≤
      α * (J n).permanent + (1 - α) * A.permanent := by
  have he := (main hn hA hs h).2.2 hd α hl hu
  unfold ChordAt at he
  have hα : 0 ≤ α := by linarith
  have hb : 0 ≤ 1 - α := sub_nonneg.mpr hu
  have hv := scale_nonneg A
  exact he.trans (sub_le_self _ (by positivity))

end LihWang
