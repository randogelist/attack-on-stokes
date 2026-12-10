import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellCanonicalDiniRatio_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreSparseHybrid_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
One witnessed vanishing scalar defect sequence for the complete optimized WA07
research content.

For each precision index n, the same scalar d(n) controls:
  * the whole upper Dini tail after one threshold;
  * one fixed face slack >= n and a cofinal family of face heights, all with
    hybrid sparse cost <= d(n).

No extended-real infimum, supremum or liminf is used.
-/
structure WA07WitnessedSingleScalarDefect : Type where
  defect : ℕ → ℝ
  defect_nonneg : ∀ n, 0 ≤ defect n
  defect_tendsto_zero : Tendsto defect atTop (𝓝 0)

  upperThreshold : ℕ → ℕ
  upper_tail :
    ∀ n Y : ℕ,
      upperThreshold n ≤ Y →
      upperCanonicalDiniRatio Y ≤ defect n

  faceSlack : ℕ → ℕ
  faceSlack_ge : ∀ n, n ≤ faceSlack n
  faceHeight : ℕ → ℕ → ℕ
  faceHeight_ge : ∀ n H₀, H₀ ≤ faceHeight n H₀
  faceActive : ∀ n H₀, positiveFaceActive (faceHeight n H₀)
  faceWitness :
    ∀ n H₀,
      FaceCoreSparseGMWitness
          (faceSlack n) (faceHeight n H₀) (defect n) ∨
        FaceCoreSparseChenWitness
          (faceSlack n) (faceHeight n H₀) (defect n)

/-- Research proposition: a single witnessed scalar defect exists. -/
def WA07WitnessedSingleScalarLaw : Prop :=
  Nonempty WA07WitnessedSingleScalarDefect

/-- The witnessed scalar law implies the canonical upper scalar Dini law. -/
theorem witnessedSingleScalar_to_upper
    (W : WA07WitnessedSingleScalarDefect) :
    CriticalHighShellCanonicalDiniRatioLaw := by
  intro ε hε
  obtain ⟨N, hN⟩ :=
    (Metric.tendsto_atTop.1 W.defect_tendsto_zero) ε hε
  refine ⟨W.upperThreshold N, ?_⟩
  intro Y hY
  have hd := hN N le_rfl
  have hdlt : W.defect N < ε := by
    simpa [Real.dist_eq, abs_of_nonneg (W.defect_nonneg N)] using hd
  exact (W.upper_tail N Y hY).trans hdlt.le

/-- The witnessed scalar law implies the hybrid sparse face law. -/
theorem witnessedSingleScalar_to_face
    (W : WA07WitnessedSingleScalarDefect) :
    CanonicalFaceCoreSparseHybridScalarLaw := by
  intro slack₀ ε hε
  obtain ⟨N, hN⟩ :=
    (Metric.tendsto_atTop.1 W.defect_tendsto_zero) ε hε
  let n : ℕ := max N slack₀
  have hnN : N ≤ n := le_max_left _ _
  have hnSlack : slack₀ ≤ n := le_max_right _ _
  have hd := hN n hnN
  have hdlt : W.defect n < ε := by
    simpa [Real.dist_eq, abs_of_nonneg (W.defect_nonneg n)] using hd
  refine ⟨W.faceSlack n, hnSlack.trans (W.faceSlack_ge n), ?_⟩
  intro H₀
  refine ⟨W.faceHeight n H₀, W.faceHeight_ge n H₀,
    W.faceActive n H₀, ?_⟩
  rcases W.faceWitness n H₀ with hgm | hchen
  · rcases hgm with ⟨B, gap, hgap, hloc, hforms, hcost⟩
    exact Or.inl ⟨B, gap, hgap, hloc, hforms,
      hcost.trans (mul_le_mul_of_nonneg_right hdlt.le (sq_nonneg _))⟩
  · rcases hchen with ⟨B, gap, hgap, hcompat, hforms, hcost⟩
    exact Or.inr ⟨B, gap, hgap, hcompat, hforms,
      hcost.trans (mul_le_mul_of_nonneg_right hdlt.le (sq_nonneg _))⟩

/-- One witnessed scalar defect therefore supplies both optimized sector laws. -/
theorem witnessedSingleScalar_to_researchContent
    (W : WA07WitnessedSingleScalarDefect) :
    CriticalHighShellCanonicalDiniRatioLaw ∧
      CanonicalFaceCoreSparseHybridScalarLaw :=
  ⟨witnessedSingleScalar_to_upper W, witnessedSingleScalar_to_face W⟩

/-- A canonical vanishing precision schedule used for diagonalization. -/
def wa07DiagonalPrecision (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1)

theorem wa07DiagonalPrecision_pos (n : ℕ) :
    0 < wa07DiagonalPrecision n := by
  unfold wa07DiagonalPrecision
  positivity

theorem wa07DiagonalPrecision_tendsto_zero :
    Tendsto wa07DiagonalPrecision atTop (𝓝 0) := by
  simpa [wa07DiagonalPrecision] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- One fixed slack with a cofinal family of face witnesses at precision n. -/
structure WA07FaceDiagonalFamily (n : ℕ) where
  slack : ℕ
  slack_ge : n ≤ slack
  height : ℕ → ℕ
  height_ge : ∀ H₀, H₀ ≤ height H₀
  active : ∀ H₀, positiveFaceActive (height H₀)
  witness :
    ∀ H₀,
      FaceCoreSparseGMWitness slack (height H₀) (wa07DiagonalPrecision n) ∨
        FaceCoreSparseChenWitness slack (height H₀) (wa07DiagonalPrecision n)

/-- Choose one fixed slack and cofinal height family at diagonal precision. -/
noncomputable def faceDiagonalFamilyOf
    (hFace : CanonicalFaceCoreSparseHybridScalarLaw)
    (n : ℕ) :
    WA07FaceDiagonalFamily n := by
  classical
  obtain ⟨slack, hslack, hH⟩ :=
    hFace n (wa07DiagonalPrecision n) (wa07DiagonalPrecision_pos n)
  choose H hHge hActive hWitness using hH
  exact
    { slack := slack
      slack_ge := hslack
      height := H
      height_ge := hHge
      active := hActive
      witness := hWitness }

/-- Choose one upper threshold at diagonal precision. -/
noncomputable def upperDiagonalThresholdOf
    (hUpper : CriticalHighShellCanonicalDiniRatioLaw)
    (n : ℕ) : ℕ :=
  Classical.choose
    (hUpper (wa07DiagonalPrecision n) (wa07DiagonalPrecision_pos n))

theorem upperDiagonalThresholdOf_spec
    (hUpper : CriticalHighShellCanonicalDiniRatioLaw)
    (n Y : ℕ)
    (hY : upperDiagonalThresholdOf hUpper n ≤ Y) :
    upperCanonicalDiniRatio Y ≤ wa07DiagonalPrecision n := by
  exact
    (Classical.choose_spec
      (hUpper (wa07DiagonalPrecision n) (wa07DiagonalPrecision_pos n)))
      Y hY

/--
The current sharp upper + hybrid face laws diagonalize into one witnessed
vanishing scalar defect sequence.
-/
noncomputable def witnessedSingleScalarOfSectorLaws
    (hUpper : CriticalHighShellCanonicalDiniRatioLaw)
    (hFace : CanonicalFaceCoreSparseHybridScalarLaw) :
    WA07WitnessedSingleScalarDefect where
  defect := wa07DiagonalPrecision
  defect_nonneg := fun n => (wa07DiagonalPrecision_pos n).le
  defect_tendsto_zero := wa07DiagonalPrecision_tendsto_zero
  upperThreshold := upperDiagonalThresholdOf hUpper
  upper_tail := fun n Y hY =>
    upperDiagonalThresholdOf_spec hUpper n Y hY
  faceSlack := fun n => (faceDiagonalFamilyOf hFace n).slack
  faceSlack_ge := fun n => (faceDiagonalFamilyOf hFace n).slack_ge
  faceHeight := fun n H₀ => (faceDiagonalFamilyOf hFace n).height H₀
  faceHeight_ge := fun n H₀ => (faceDiagonalFamilyOf hFace n).height_ge H₀
  faceActive := fun n H₀ => (faceDiagonalFamilyOf hFace n).active H₀
  faceWitness := fun n H₀ => (faceDiagonalFamilyOf hFace n).witness H₀

/-- Exact quantifier-level equivalence with the current sharp two-sector form. -/
theorem witnessedSingleScalarLaw_iff_sectorLaws :
    WA07WitnessedSingleScalarLaw ↔
      CriticalHighShellCanonicalDiniRatioLaw ∧
        CanonicalFaceCoreSparseHybridScalarLaw := by
  constructor
  · rintro ⟨W⟩
    exact witnessedSingleScalar_to_researchContent W
  · rintro ⟨hUpper, hFace⟩
    exact ⟨witnessedSingleScalarOfSectorLaws hUpper hFace⟩

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
