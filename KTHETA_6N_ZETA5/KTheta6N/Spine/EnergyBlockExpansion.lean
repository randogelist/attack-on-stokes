import KTheta6N.Spine.EnergyNormalization

/-!
# Signed-energy block expansion for the actual compact configuration

This file expands the *actual* normalized finite signed energy into its
configuration--configuration, configuration--comparison and
comparison--comparison blocks. It does not prove logarithmic integrability,
almost-everywhere noncollision, a potential cap, or the final configuration
bound. All these analytic hypotheses remain explicit. Candidate only: no
local Lean execution or theorem-level axiom audit has been performed.
-/

open MeasureTheory
open scoped BigOperators
namespace KTheta.SecondEnergy
noncomputable section

/-- The actual logarithmic interaction on the complex plane. -/
def logKernel (z w : ℂ) : ℝ := Real.log ‖z-w‖

/-- Configuration--configuration contribution, including the actual weights. -/
def nodeBlock (n : ℕ) (x : Fin (6*n) → ℝ) (eps : ℝ) : ℝ :=
  ∑ i : Fin (6*n), ∑ j : Fin (6*n),
    (1/(8*(n:ℝ))) * (1/(8*(n:ℝ))) *
      FirstEnergy.probabilityPairInt (MoEnergyAmend.atomCurve n x eps) logKernel
        (Sum.inl i) (Sum.inl j)

/-- Configuration--comparison contribution, with nonnegative mass weights. -/
def nodeComparisonBlock (n : ℕ) (x : Fin (6*n) → ℝ) (eps : ℝ) : ℝ :=
  ∑ i : Fin (6*n), ∑ j : Fin 10,
    (1/(8*(n:ℝ))) * MoEnergyAmend.comparisonMass j *
      FirstEnergy.probabilityPairInt (MoEnergyAmend.atomCurve n x eps) logKernel
        (Sum.inl i) (Sum.inr j)

/-- The oppositely ordered cross term is retained explicitly. -/
def comparisonNodeBlock (n : ℕ) (x : Fin (6*n) → ℝ) (eps : ℝ) : ℝ :=
  ∑ j : Fin 10, ∑ i : Fin (6*n),
    MoEnergyAmend.comparisonMass j * (1/(8*(n:ℝ))) *
      FirstEnergy.probabilityPairInt (MoEnergyAmend.atomCurve n x eps) logKernel
        (Sum.inr j) (Sum.inl i)

/-- Comparison--comparison contribution with the actual ten frozen masses. -/
def comparisonBlock (n : ℕ) (x : Fin (6*n) → ℝ) (eps : ℝ) : ℝ :=
  ∑ i : Fin 10, ∑ j : Fin 10,
    MoEnergyAmend.comparisonMass i * MoEnergyAmend.comparisonMass j *
      FirstEnergy.probabilityPairInt (MoEnergyAmend.atomCurve n x eps) logKernel
        (Sum.inr i) (Sum.inr j)

/-- Expand all four blocks without assuming Fubini or kernel symmetry. -/
theorem probability_energy_block_expansion (n : ℕ)
    (x : Fin (6*n) → ℝ) (eps : ℝ) :
    FirstEnergy.probabilityEnergy (MoEnergyAmend.signedWeight n)
      (MoEnergyAmend.atomCurve n x eps) logKernel =
      nodeBlock n x eps - nodeComparisonBlock n x eps -
        comparisonNodeBlock n x eps + comparisonBlock n x eps := by
  classical
  simp only [FirstEnergy.probabilityEnergy, Fintype.sum_sum_type,
    MoEnergyAmend.signedWeight, Sum.elim_inl, Sum.elim_inr,
    mul_neg, neg_mul, neg_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, nodeBlock, nodeComparisonBlock,
    comparisonNodeBlock, comparisonBlock]
  ring

/-- Fubini makes the normalized logarithmic pair integral symmetric when
the relevant actual kernel is integrable. No noncollision assumption is
needed for this equality: integrability is the sole analytic premise. -/
theorem probabilityPairInt_log_symm_of_integrable {ι : Type*}
    (γ : ι → ℝ → ℂ) (k l : ι)
    (hint : Integrable (fun p : ℝ × ℝ => logKernel (γ k p.1) (γ l p.2))
      (Stage3.Arch.ZeroMass.μcirc.prod Stage3.Arch.ZeroMass.μcirc)) :
    FirstEnergy.probabilityPairInt γ logKernel k l =
      FirstEnergy.probabilityPairInt γ logKernel l k := by
  unfold FirstEnergy.probabilityPairInt
  congr 1
  unfold Stage3.Arch.ZeroMass.pairInt
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)]
  rw [MeasureTheory.integral_integral_swap hint]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with θ
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with φ
  simp only [logKernel, norm_sub_rev]

/-- If the actual pair integrals are symmetric, the two cross blocks agree.
Symmetry is an explicit hypothesis until the required Fubini argument is
proved for these logarithmic kernels. -/
theorem cross_blocks_eq_of_pair_symmetry (n : ℕ)
    (x : Fin (6*n) → ℝ) (eps : ℝ)
    (hsym : ∀ (i : Fin (6*n)) (j : Fin 10),
      FirstEnergy.probabilityPairInt (MoEnergyAmend.atomCurve n x eps) logKernel
          (Sum.inl i) (Sum.inr j) =
        FirstEnergy.probabilityPairInt (MoEnergyAmend.atomCurve n x eps) logKernel
          (Sum.inr j) (Sum.inl i)) :
    nodeComparisonBlock n x eps = comparisonNodeBlock n x eps := by
  classical
  unfold nodeComparisonBlock comparisonNodeBlock
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  rw [hsym i j]
  ring

/-- With symmetric pair integrals, the signed energy has the familiar
node-minus-twice-cross-plus-comparison form. -/
theorem probability_energy_block_expansion_of_symmetry (n : ℕ)
    (x : Fin (6*n) → ℝ) (eps : ℝ)
    (hsym : ∀ (i : Fin (6*n)) (j : Fin 10),
      FirstEnergy.probabilityPairInt (MoEnergyAmend.atomCurve n x eps) logKernel
          (Sum.inl i) (Sum.inr j) =
        FirstEnergy.probabilityPairInt (MoEnergyAmend.atomCurve n x eps) logKernel
          (Sum.inr j) (Sum.inl i)) :
    FirstEnergy.probabilityEnergy (MoEnergyAmend.signedWeight n)
      (MoEnergyAmend.atomCurve n x eps) logKernel =
      nodeBlock n x eps - 2 * nodeComparisonBlock n x eps + comparisonBlock n x eps := by
  rw [probability_energy_block_expansion, ← cross_blocks_eq_of_pair_symmetry n x eps hsym]
  ring

/-- Actual logarithmic integrability supplies the cross symmetry required
for the normalized finite-block expansion. -/
theorem actual_cross_symmetry_of_integrable (n : ℕ)
    (x : Fin (6*n) → ℝ) (eps : ℝ)
    (hint : ∀ k l, Integrable
      (fun p : ℝ × ℝ => Real.log ‖MoEnergyAmend.atomCurve n x eps k p.1 -
        MoEnergyAmend.atomCurve n x eps l p.2‖)
      (Stage3.Arch.ZeroMass.μcirc.prod Stage3.Arch.ZeroMass.μcirc)) :
    nodeComparisonBlock n x eps = comparisonNodeBlock n x eps := by
  apply cross_blocks_eq_of_pair_symmetry
  intro i j
  apply probabilityPairInt_log_symm_of_integrable
  exact hint (Sum.inl i) (Sum.inr j)

/-- The explicit block inequality supplied by the audited zero-mass theorem.
The logarithmic integrability and noncollision assumptions are not hidden. -/
theorem block_inequality_of_analytic_premises (n : ℕ) (hn : 0 < n)
    (x : Fin (6*n) → ℝ) (eps : ℝ)
    (hint : ∀ k l, Integrable
      (fun p : ℝ × ℝ => Real.log ‖MoEnergyAmend.atomCurve n x eps k p.1 -
        MoEnergyAmend.atomCurve n x eps l p.2‖)
      (Stage3.Arch.ZeroMass.μcirc.prod Stage3.Arch.ZeroMass.μcirc))
    (hae : ∀ k l, ∀ᵐ p ∂(Stage3.Arch.ZeroMass.μcirc.prod Stage3.Arch.ZeroMass.μcirc),
      MoEnergyAmend.atomCurve n x eps k p.1 ≠ MoEnergyAmend.atomCurve n x eps l p.2) :
    nodeBlock n x eps + comparisonBlock n x eps ≤
      nodeComparisonBlock n x eps + comparisonNodeBlock n x eps := by
  have h := FirstEnergy.actual_probability_energy_nonpos n hn x eps hint hae
  change FirstEnergy.probabilityEnergy (MoEnergyAmend.signedWeight n)
    (MoEnergyAmend.atomCurve n x eps) logKernel ≤ 0 at h
  rw [probability_energy_block_expansion] at h
  linarith

/-- The B-tier proof's signed-energy inequality with the exact factor two.
The actual logarithmic integrability and noncollision premises remain explicit. -/
theorem node_comparison_inequality (n : ℕ) (hn : 0 < n)
    (x : Fin (6*n) → ℝ) (eps : ℝ)
    (hint : ∀ k l, Integrable
      (fun p : ℝ × ℝ => Real.log ‖MoEnergyAmend.atomCurve n x eps k p.1 -
        MoEnergyAmend.atomCurve n x eps l p.2‖)
      (Stage3.Arch.ZeroMass.μcirc.prod Stage3.Arch.ZeroMass.μcirc))
    (hae : ∀ k l, ∀ᵐ p ∂(Stage3.Arch.ZeroMass.μcirc.prod Stage3.Arch.ZeroMass.μcirc),
      MoEnergyAmend.atomCurve n x eps k p.1 ≠ MoEnergyAmend.atomCurve n x eps l p.2) :
    nodeBlock n x eps + comparisonBlock n x eps ≤ 2 * nodeComparisonBlock n x eps := by
  have h := block_inequality_of_analytic_premises n hn x eps hint hae
  rw [← actual_cross_symmetry_of_integrable n x eps hint] at h
  linarith

end
end KTheta.SecondEnergy
