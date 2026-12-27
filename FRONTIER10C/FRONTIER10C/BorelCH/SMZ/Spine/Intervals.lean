import FRONTIER10C.BorelCH.SMZ.Spine.Statements

namespace FRONTIER10C.BorelCH.SMZ

set_option autoImplicit false

private theorem mem_centered_interval (x : ℝ) {r : ℝ} (hr : 0 < r) :
    x ∈ Set.Ioo (x - r / 2) (x - r / 2 + r) := by
  constructor <;> linarith only [hr]

/-- Even indices put an open interval around each term of a dense sequence.
Odd indices cover the countable set of points left outside their union. -/
theorem interval_budget (ε : ℕ → ℝ) :
    ∃ U : Set ℝ, IsOpen U ∧ Dense U ∧
      ((∀ n, 0 < ε n) → ∀ S : Set ℝ, (S \ U).Countable →
        ∃ a : ℕ → ℝ, S ⊆ ⋃ n, Set.Ioo (a n) (a n + ε n)) := by
  classical
  by_cases hε : ∀ n, 0 < ε n
  · obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq ℝ
    let lft : ℕ → ℝ := fun n => q n - ε (2 * n) / 2
    let U : Set ℝ := ⋃ n : ℕ, Set.Ioo (lft n) (lft n + ε (2 * n))
    have hu : IsOpen U := by
      unfold U
      exact isOpen_iUnion fun _ => isOpen_Ioo
    have hd : Dense U := by
      refine Dense.mono (s₁ := Set.range q) ?_ hq
      rintro y ⟨n, rfl⟩
      unfold U
      exact Set.mem_iUnion.mpr ⟨n, mem_centered_interval (q n) (hε (2 * n))⟩
    refine ⟨U, hu, hd, ?_⟩
    intro _ S hS
    obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.mp hS
    let a : ℕ → ℝ := fun k =>
      if k % 2 = 0 then lft (k / 2) else f (k / 2) - ε k / 2
    have heven (n : ℕ) : a (2 * n) = lft n := by
      have hmod : (2 * n) % 2 = 0 := by omega
      have hdiv : (2 * n) / 2 = n := by omega
      unfold a
      rw [if_pos hmod, hdiv]
    have hodd (n : ℕ) : a (2 * n + 1) = f n - ε (2 * n + 1) / 2 := by
      have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * n + 1) / 2 = n := by omega
      unfold a
      rw [if_neg hmod, hdiv]
    refine ⟨a, ?_⟩
    intro x hx
    by_cases hxu : x ∈ U
    · unfold U at hxu
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hxu
      refine Set.mem_iUnion.mpr ⟨2 * n, ?_⟩
      rw [heven n]
      exact hn
    · obtain ⟨n, hn⟩ := hf (show x ∈ S \ U from ⟨hx, hxu⟩)
      refine Set.mem_iUnion.mpr ⟨2 * n + 1, ?_⟩
      rw [hodd n, hn]
      exact mem_centered_interval x (hε (2 * n + 1))
  · exact ⟨Set.univ, isOpen_univ, dense_univ, fun hp => (hε hp).elim⟩

end FRONTIER10C.BorelCH.SMZ
