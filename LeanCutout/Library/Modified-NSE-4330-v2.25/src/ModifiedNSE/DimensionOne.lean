import ModifiedNSE.Dynamics
import Mathlib.Algebra.BigOperators.Fin

/-! One-dimensional incompressibility and the zero-mean cutoff force all
Fourier coefficients of every Galerkin trajectory to vanish. -/

set_option autoImplicit false

namespace ModifiedNSE.DimensionOne

theorem coefficients_eq_zero {ν : ℝ} {a : Coeff 1}
    (g : PeriodicGalerkinTower ν a) (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    g.coeff N t = 0 := by
  classical
  funext k i
  by_cases hk : k ∈ unitModes 1 N
  · have hne : k ≠ 0 := by
      unfold unitModes at hk
      exact (Finset.mem_filter.mp hk).2.1
    have hk0 : k 0 ≠ 0 := by
      intro h
      apply hne
      funext j
      have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
      subst j
      exact h
    have hkc : (k 0 : ℂ) ≠ 0 := by exact_mod_cast hk0
    have hdiv := g.solenoidal N t ht k
    rw [Fin.sum_univ_one] at hdiv
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    exact (mul_eq_zero.mp hdiv).resolve_left hkc
  · exact g.support N t ht k hk i

theorem finiteCharge {ν : ℝ} {a : Coeff 1} (g : PeriodicGalerkinTower ν a) :
    g.finiteCharge := by
  intro H
  refine ⟨0, ?_⟩
  intro N t ht _
  rw [coefficients_eq_zero g N t ht]
  simp [spectralSquare]

end ModifiedNSE.DimensionOne
