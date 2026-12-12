/- Modified for KTheta6N. Local import names are scoped to this package. See NOTICE.md. -/
import KTheta6N.Spine.FArch
import KTheta6N.Spine.KTArchEnergyLimit

/-!
# Zero-mass energy for the compact family's own comparison data

The generic zero-mass energy theorem used below was adapted from mo271/Zeta5
(commit 7fe736760f4b96bfdb4334b68e3b3124ecbe10b0, Apache-2.0); see
KTArchSetup. The atom data here are *our* frozen ten-component comparison
data and our 6n-node configuration. No Mo-specific determinant, scalar or
normalizer is substituted.

This is an A-tier candidate, not a proof of the custom configuration cap:
boundedness, logarithmic pair-integrability and almost-everywhere noncollision
are retained as explicit premises. No local Lean compilation was performed.
-/

open MeasureTheory
open scoped BigOperators

namespace KTheta.MoEnergyAmend
noncomputable section

/-- The actual ten frozen masses, indexed without changing their values. -/
def comparisonMass (j : Fin 10) : ℝ :=
  (Frontier.Arch.masses.getD j.val 0 : ℚ)

/-- The actual ten frozen radii, indexed without changing their values. -/
def comparisonRadius (j : Fin 10) : ℝ :=
  (Frontier.Arch.radii.getD j.val 0 : ℚ)

set_option maxRecDepth 4096 in
/-- The finite-index version of the frozen mass identity. -/
theorem comparisonMass_sum : (∑ j : Fin 10, comparisonMass j) = (3/4 : ℝ) := by
  norm_num [comparisonMass, Frontier.Arch.masses, Fin.sum_univ_succ]

/-- The signed atom family: the 6n smoothed configuration atoms have mass
1/(8n) each, and each frozen comparison atom has the negative of its actual
listed mass. -/
def signedWeight (n : ℕ) : (Fin (6*n) ⊕ Fin 10) → ℝ :=
  Sum.elim (fun _ => 1/(8*(n : ℝ))) (fun j => -comparisonMass j)

/-- At each positive n the chosen masses really sum to zero; this is the
arithmetic balance needed by the general zero-mass energy theorem. -/
theorem signedWeight_sum_zero (n : ℕ) (hn : 0 < n) :
    (∑ k : (Fin (6*n) ⊕ Fin 10), signedWeight n k) = 0 := by
  classical
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hnodes : (∑ _i : Fin (6*n), (1 : ℝ)/(8*(n : ℝ))) = (3/4 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp [hnR] <;> ring
  simp only [Fintype.sum_sum_type, signedWeight, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_neg_distrib]
  rw [hnodes, comparisonMass_sum]
  ring

/-- Actual curves for the compact comparison: circles about the squared
configuration nodes, and arcsine parametrisations on the intervals
`[0, radius²]`. The signed weights are kept separately. -/
def atomCurve (n : ℕ) (x : Fin (6*n) → ℝ) (eps : ℝ) :
    (Fin (6*n) ⊕ Fin 10) → ℝ → ℂ :=
  Sum.elim
    (fun i θ => ((x i)^2 : ℂ) + (eps : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    (fun j θ => (((comparisonRadius j)^2/2 * (1 + Real.cos θ) : ℝ) : ℂ))

/-- All curves used by the actual finite configuration are continuous. -/
theorem atomCurve_continuous (n : ℕ) (x : Fin (6*n) → ℝ) (eps : ℝ) :
    ∀ k, Continuous (atomCurve n x eps k) := by
  intro k
  cases k with
  | inl i =>
      dsimp [atomCurve]
      fun_prop
  | inr j =>
      dsimp [atomCurve]
      fun_prop

/-- Mo's general zero-mass inequality, applied to the actual compact-family
circle/arcsine atoms. The remaining analytic conditions are explicit and
are not supplied by the discrete mass balance alone. -/
theorem actual_atoms_energy_nonpos (n : ℕ) (hn : 0 < n)
    (x : Fin (6*n) → ℝ) (eps R : ℝ)
    (hR : ∀ k θ, ‖atomCurve n x eps k θ‖ ≤ R)
    (hint : ∀ k l, Integrable
      (fun p : ℝ × ℝ => Real.log ‖atomCurve n x eps k p.1 -
        atomCurve n x eps l p.2‖)
      (Stage3.Arch.ZeroMass.μcirc.prod Stage3.Arch.ZeroMass.μcirc))
    (hae : ∀ k l, ∀ᵐ p ∂(Stage3.Arch.ZeroMass.μcirc.prod Stage3.Arch.ZeroMass.μcirc),
      atomCurve n x eps k p.1 ≠ atomCurve n x eps l p.2) :
    Stage3.Arch.ZeroMass.energy (signedWeight n) (atomCurve n x eps)
      (fun z w => Real.log ‖z-w‖) ≤ 0 := by
  exact Stage3.Arch.ZeroMass.energy_log_nonpos (atomCurve_continuous n x eps)
    hR (signedWeight_sum_zero n hn) hint hae

end
end KTheta.MoEnergyAmend
