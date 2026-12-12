import KTheta6N.Spine.EnergyBlockExpansion

/-!
Internal candidate; no Lean invocation or axiom audit.  This isolates the
transfer from forward, unnormalized angular sections and product integrability
to the actual frozen comparison block.  Neither input is proved here.  In
particular, an inside-arc logarithmic potential identity must first establish
the exact section integral, including diagonal and endpoint cases.  Product
integrability may be established independently by Tonelli since all frozen
comparison arcs lie in [0,1], but is retained as an explicit premise here.
-/

open MeasureTheory
open scoped BigOperators

namespace KTheta.H1ComparisonSectionTransfer
noncomputable section

def radiusLog (j : Fin 10) : ℝ :=
  Real.log ((MoEnergyAmend.comparisonRadius j)^2 / 4)

/-- Forward section identity for the actual, unnormalized angular integral. -/
def ForwardSections (n : ℕ) (x : Fin (6*n) → ℝ) (eps : ℝ) : Prop :=
  ∀ i j : Fin 10, i ≤ j → ∀ θ : ℝ,
    (∫ φ in (0:ℝ)..2*Real.pi,
      SecondEnergy.logKernel
        (MoEnergyAmend.atomCurve n x eps (Sum.inr i) θ)
        (MoEnergyAmend.atomCurve n x eps (Sum.inr j) φ)) =
      (2*Real.pi) * radiusLog j

/-- Pairwise product integrability for the actual frozen comparison atoms. -/
def ComparisonPairsIntegrable (n : ℕ) (x : Fin (6*n) → ℝ) (eps : ℝ) : Prop :=
  ∀ i j : Fin 10, Integrable
    (fun p : ℝ × ℝ => SecondEnergy.logKernel
      (MoEnergyAmend.atomCurve n x eps (Sum.inr i) p.1)
      (MoEnergyAmend.atomCurve n x eps (Sum.inr j) p.2))
    (Stage3.Arch.ZeroMass.μcirc.prod Stage3.Arch.ZeroMass.μcirc)

/-- No mass or radius is replaced: the model uses the frozen data. -/
def orderedComparisonEnergy : ℝ :=
  ∑ i : Fin 10, ∑ j : Fin 10,
    MoEnergyAmend.comparisonMass i * MoEnergyAmend.comparisonMass j *
      (if i ≤ j then radiusLog j else radiusLog i)

/-- The same expression grouped by the larger radius. -/
def triangularComparisonEnergy : ℝ :=
  ∑ j : Fin 10, MoEnergyAmend.comparisonMass j *
    (2 * (∑ i : Fin 10, if i < j then MoEnergyAmend.comparisonMass i else 0) +
      MoEnergyAmend.comparisonMass j) * radiusLog j

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
/-- Finite regrouping only. This proof script is an uncompiled candidate;
elaboration and simplification cost must be checked in the user's environment. -/
theorem orderedComparisonEnergy_eq_triangular :
    orderedComparisonEnergy = triangularComparisonEnergy := by
  classical
  unfold orderedComparisonEnergy triangularComparisonEnergy
  simp only [Fin.sum_univ_succ]
  simp only [Fin.le_def, Fin.lt_def, Fin.val_succ]
  norm_num
  <;> ring

/-- Normalize a forward section, preserving the two factors of 2π. -/
theorem forward_pair_of_sections (n : ℕ) (x : Fin (6*n) → ℝ) (eps : ℝ)
    (hsec : ForwardSections n x eps) (i j : Fin 10) (hij : i ≤ j) :
    FirstEnergy.probabilityPairInt (MoEnergyAmend.atomCurve n x eps)
      SecondEnergy.logKernel (Sum.inr i) (Sum.inr j) = radiusLog j := by
  unfold FirstEnergy.probabilityPairInt Stage3.Arch.ZeroMass.pairInt
  simp_rw [hsec i j hij]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hp : (2 * Real.pi)^2 ≠ 0 := by positivity
  field_simp [hp]
  <;> ring

/-- Forward sections and actual product integrability determine both orders.
The latter is used only when the arguments must be swapped. -/
theorem actual_pair_of_sections (n : ℕ) (x : Fin (6*n) → ℝ) (eps : ℝ)
    (hsec : ForwardSections n x eps) (hint : ComparisonPairsIntegrable n x eps)
    (i j : Fin 10) :
    FirstEnergy.probabilityPairInt (MoEnergyAmend.atomCurve n x eps)
      SecondEnergy.logKernel (Sum.inr i) (Sum.inr j) =
        if i ≤ j then radiusLog j else radiusLog i := by
  by_cases hij : i ≤ j
  · simp only [hij, ↓reduceIte]
    exact forward_pair_of_sections n x eps hsec i j hij
  · have hji : j ≤ i := le_of_lt (lt_of_not_ge hij)
    have hswap := SecondEnergy.probabilityPairInt_log_symm_of_integrable
      (MoEnergyAmend.atomCurve n x eps) (Sum.inr i) (Sum.inr j) (hint i j)
    simp only [hij, ↓reduceIte]
    rw [hswap]
    exact forward_pair_of_sections n x eps hsec j i hji

/-- The frozen block equals its finite ordered expression, conditional on
the exact forward sections and product integrability. -/
theorem comparisonBlock_of_sections (n : ℕ) (x : Fin (6*n) → ℝ) (eps : ℝ)
    (hsec : ForwardSections n x eps) (hint : ComparisonPairsIntegrable n x eps) :
    SecondEnergy.comparisonBlock n x eps = orderedComparisonEnergy := by
  unfold SecondEnergy.comparisonBlock orderedComparisonEnergy
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [actual_pair_of_sections n x eps hsec hint i j]

/-- Conditional triangular identity for the actual frozen block. -/
theorem comparisonBlock_eq_triangular (n : ℕ) (x : Fin (6*n) → ℝ) (eps : ℝ)
    (hsec : ForwardSections n x eps) (hint : ComparisonPairsIntegrable n x eps) :
    SecondEnergy.comparisonBlock n x eps = triangularComparisonEnergy := by
  rw [comparisonBlock_of_sections n x eps hsec hint,
    orderedComparisonEnergy_eq_triangular]

end
end KTheta.H1ComparisonSectionTransfer
