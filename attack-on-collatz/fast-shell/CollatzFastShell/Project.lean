import CollatzFastShell.main
import BrutalChain

/-! Connect the local trajectory to the project's ordinary map. -/
namespace CollatzFastShell.Project
set_option autoImplicit false

theorem map_eq : C = CollatzBrutalChain.C := rfl

theorem iterate_eq (n i : ℕ) :
    walk n i = CollatzBrutalChain.iterate CollatzBrutalChain.C i n := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    rw [walk_head]
    exact ih (C n)

theorem GENERATED_FIRST_HIT (N : ℕ) (hN : 2 ≤ N) (n : ℕ) (hn : n ∈ starts N) :
    ∃ t : ℕ, CollatzBrutalChain.iterate CollatzBrutalChain.C t n = 1 ∧
      (∀ i : ℕ, i < t → CollatzBrutalChain.iterate CollatzBrutalChain.C i n ≠ 1) ∧
      (∀ i : ℕ, i ≤ t → CollatzBrutalChain.iterate CollatzBrutalChain.C i n < N) ∧
      (t : ℝ) ≤ (552/100 : ℝ) * Real.log n := by
  obtain ⟨_,_,_,t,hit,peak,_,deadline,_⟩ := FAST_CLOCKS N hN n hn
  refine ⟨t, ?_, ?_, ?_, deadline⟩
  · rw [← iterate_eq]
    exact hit.1
  · intro i hi
    rw [← iterate_eq]
    exact hit.2 i hi
  · intro i hi
    rw [← iterate_eq]
    exact peak i hi

end CollatzFastShell.Project
