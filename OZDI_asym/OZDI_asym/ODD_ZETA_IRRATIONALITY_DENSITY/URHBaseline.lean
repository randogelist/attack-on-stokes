import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHMajorant
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHTelescope
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHEnergy

/-!
# An unconditional energy bound uniform over characters

The positive majorant is the finite difference of zeta itself. Telescoping
in the denominator index gives order 1/(k+1), uniformly in the conductor.
This gives a square-root prefix bound with an explicit constant.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

theorem major_bound (k : ℕ) : major k ≤ 2 / ((k:ℝ)+1) :=
  moment_bound k (major_sum k)

private theorem sqrt_step (x : ℝ) (hx : 0 ≤ x) :
    (x+1)^(3/2:ℝ) * (2/(x+1))^2 ≤
      8 * (Real.sqrt (x+1) - Real.sqrt x) := by
  have hp : 0 < x+1 := by positivity
  have hs : 0 < Real.sqrt (x+1) := Real.sqrt_pos.mpr hp
  have he : (x+1)^(3/2:ℝ) * (2/(x+1))^2 = 4/Real.sqrt (x+1) := by
    rw [show (3/2:ℝ) = 1/2+1 by norm_num, Real.rpow_add_one hp.ne', ← Real.sqrt_eq_rpow]
    field_simp
    nlinarith only [Real.sq_sqrt hp.le]
  rw [he, div_le_iff₀ hs]
  nlinarith only [Real.sq_sqrt hp.le, Real.sq_sqrt hx,
    sq_nonneg (Real.sqrt (x+1) - Real.sqrt x)]

theorem prefix_bound {c : ℕ → ℂ} (h : ∀ k, ‖c k‖ ≤ major k) (N : ℕ) :
    (∑ k ∈ Finset.range N, energyTerm c k) ≤ 8 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hs : energyTerm c N ≤ 8 * (Real.sqrt ((N:ℝ)+1) - Real.sqrt N) := by
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) ((h N).trans (major_bound N)) 2)
        (by positivity : 0 ≤ ((N:ℝ)+1)^(3/2:ℝ))).trans
        (sqrt_step N (Nat.cast_nonneg _))
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith only [ih, hs]

theorem zeta_prefix (N : ℕ) :
    (∑ k ∈ Finset.range N, energyTerm (delta (samples riemannZeta)) k) ≤
      8 * Real.sqrt N := prefix_bound zeta_major N

theorem dirichlet_prefix {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ) :
    (∑ k ∈ Finset.range N, energyTerm (delta (samples χ.LFunction)) k) ≤
      8 * Real.sqrt N := prefix_bound (dirichlet_major χ) N

#print axioms major_bound
#print axioms zeta_prefix
#print axioms dirichlet_prefix

end Secondgen.Admission.OddURH

end
