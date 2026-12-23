import M149.Converse
import M149.Bounds
import M149.Finite

namespace M149
set_option autoImplicit false

theorem shortRange (q n : ℕ) (h : n ≤ q) : A q n ≤ B q n := by
  have ht : 2*n^2 ≤ n*(n+q) := by
    rw [Nat.two_mul,Nat.pow_two,Nat.mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left n h) _
  have hx : (0 : ℝ) < U q (2*n^2) := Nat.cast_pos.mpr (pos_U _ _)
  have hy : (0 : ℝ) < U q (n*(n+q)) := Nat.cast_pos.mpr (pos_U _ _)
  have hle := (Real.log_le_log_iff hx hy).mp (log_U_mono q ht)
  have hnat : U q (2*n^2) ≤ U q (n*(n+q)) := by exact_mod_cast hle
  exact hnat.trans (by
    simpa only [B,Nat.pow_one] using Nat.pow_le_pow_right (pos_U q (n*(n+q))) (by decide : 1 ≤ 4))

theorem nonhalting_of_grid (grid : GridFormula) (finite : Bounded.checkAll = true) :
    Nonhalting := by
  apply nonhalting_of_comparisons
  intro q n h
  rcases le_or_gt n q with hn | hn
  · exact shortRange q n hn
  · exact comparison_of_remaining_bounds grid higherPowerBound (Bounded.checked finite) h.1 hn

theorem equivalence_of_bounds (explicit : DirichletLZerosOnLine → GridFormula)
    (finite : Bounded.checkAll = true) : Nonhalting ↔ DirichletLZerosOnLine :=
  ⟨dirichlet_of_nonhalting,fun h => nonhalting_of_grid (explicit h) finite⟩

-- Spell out the open-strip statement to make the definition independently checkable.
theorem on_line (run_forever : Nonhalting) (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N) (s : ℂ)
    (h₀ : 0 < s.re) (h₁ : s.re < 1) (hz : DirichletCharacter.LFunction χ s = 0) :
    s.re = 1/2 :=
  dirichlet_of_nonhalting run_forever N χ s h₀ h₁ hz

#print axioms on_line
#print axioms equivalence_of_bounds
end M149
