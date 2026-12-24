import Spine.BondSiegelBranch

namespace IsingMatching

/-- Uniqueness of the homotopy solution on any interval of injectivity. -/
theorem BOND_LOCAL_BRANCH_UNIQUE
    (R : ℕ) (u : ℚ) (z : ℝ) (I : Set ℝ)
    (hi : Set.InjOn (bondF R) I)
    (x y : ℝ) (hx : x ∈ I) (hy : y ∈ I)
    (hfx : bondF R x = (1-z)*bondF R (u : ℝ))
    (hfy : bondF R y = (1-z)*bondF R (u : ℝ)) :
    x = y := by
  exact hi hx hy (hfx.trans hfy.symm)

/-- A local branch ending at a known root has the prescribed terminal activity. -/
theorem BOND_LOCAL_BRANCH_TERMINAL
    (R : ℕ) (u : ℚ) (I : Set ℝ)
    (hi : Set.InjOn (bondF R) I)
    (Phi : ℝ → ℝ) (h : BondInverseBranch R u Phi)
    (v : ℝ) (hv : v ∈ I) (hp : Phi 1 ∈ I)
    (hz : bondF R v = 0) : Phi 1 = v := by
  apply hi hp hv
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have ht := h.2.2 1 h1
  simpa [hz] using ht

end IsingMatching
