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

The same scalar d(n) controls:
  * the whole upper Dini tail after one threshold;
  * one cofinal sparse face witness with slack and height at least n.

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
  faceHeight : ℕ → ℕ
  faceHeight_ge : ∀ n, n ≤ faceHeight n
  faceActive : ∀ n, positiveFaceActive (faceHeight n)
  faceWitness :
    ∀ n,
      FaceCoreSparseGMWitness
          (faceSlack n) (faceHeight n) (defect n) ∨
        FaceCoreSparseChenWitness
          (faceSlack n) (faceHeight n) (defect n)

/-- Research proposition: a single witnessed scalar defect exists. -/
def WA07WitnessedSingleScalarLaw : Prop :=
  Nonempty WA07WitnessedSingleScalarDefect

/--
The witnessed scalar law implies the canonical upper scalar Dini law.
-/
theorem witnessedSingleScalar_to_upper
    (W : WA07WitnessedSingleScalarDefect) :
    CriticalHighShellCanonicalDiniRatioLaw := by
  intro ε hε
  obtain ⟨N, hN⟩ :=
    (Metric.tendsto_atTop.1 W.defect_tendsto_zero) ε hε
  let n := N
  refine ⟨W.upperThreshold n, ?_⟩
  intro Y hY
  have hd := hN n (by exact le_rfl)
  have hdlt : W.defect n < ε := by
    simpa [Real.dist_eq, abs_of_nonneg (W.defect_nonneg n)] using hd
  exact (W.upper_tail n Y hY).trans hdlt.le

/--
The witnessed scalar law implies the hybrid sparse face law.
-/
theorem witnessedSingleScalar_to_face
    (W : WA07WitnessedSingleScalarDefect) :
    CanonicalFaceCoreSparseHybridScalarLaw := by
  intro slack₀ ε hε
  obtain ⟨N, hN⟩ :=
    (Metric.tendsto_atTop.1 W.defect_tendsto_zero) ε hε
  let n : ℕ := max N slack₀
  refine ⟨W.faceSlack n, ?_, ?_⟩
  · exact (le_max_right N slack₀).trans (W.faceSlack_ge n)
  · intro H₀
    let m : ℕ := max n H₀
    have hmN : N ≤ m := by
      exact (le_max_left N slack₀).trans
        ((le_max_left n H₀).trans_eq rfl)
    have hd := hN m hmN
    have hdlt : W.defect m < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (W.defect_nonneg m)] using hd
    refine ⟨W.faceHeight m, ?_, W.faceActive m, ?_⟩
    · exact (le_max_right n H₀).trans (W.faceHeight_ge m)
    · rcases W.faceWitness m with hgm | hchen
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

/--
A simple canonical vanishing precision schedule used for diagonalization.
-/
def wa07DiagonalPrecision (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1)

theorem wa07DiagonalPrecision_pos (n : ℕ) :
    0 < wa07DiagonalPrecision n := by
  unfold wa07DiagonalPrecision
  positivity

theorem wa07DiagonalPrecision_tendsto_zero :
    Tendsto wa07DiagonalPrecision atTop (𝓝 0) := by
  simpa [wa07DiagonalPrecision] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (k := 1))


/-- One selected face witness for the canonical diagonal precision. -/
structure WA07FaceDiagonalWitness
    (n : ℕ) where
  slack : ℕ
  slack_ge : n ≤ slack
  height : ℕ
  height_ge : n ≤ height
  active : positiveFaceActive height
  witness :
    FaceCoreSparseGMWitness slack height (wa07DiagonalPrecision n) ∨
      FaceCoreSparseChenWitness slack height (wa07DiagonalPrecision n)

/-- Choose one face witness at diagonal precision 1/(n+1). -/
noncomputable def faceDiagonalWitnessOf
    (hFace : CanonicalFaceCoreSparseHybridScalarLaw)
    (n : ℕ) :
    WA07FaceDiagonalWitness n := by
  obtain ⟨slack, hslack, hH⟩ :=
    hFace n (wa07DiagonalPrecision n) (wa07DiagonalPrecision_pos n)
  obtain ⟨H, hHn, hActive, hWitness⟩ := hH n
  exact
    { slack := slack
      slack_ge := hslack
      height := H
      height_ge := hHn
      active := hActive
      witness := hWitness }

/-- Choose one upper threshold at diagonal precision 1/(n+1). -/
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
The current sharp upper + hybrid face laws can be diagonalized into one
witnessed vanishing scalar defect sequence.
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
  faceSlack := fun n => (faceDiagonalWitnessOf hFace n).slack
  faceSlack_ge := fun n => (faceDiagonalWitnessOf hFace n).slack_ge
  faceHeight := fun n => (faceDiagonalWitnessOf hFace n).height
  faceHeight_ge := fun n => (faceDiagonalWitnessOf hFace n).height_ge
  faceActive := fun n => (faceDiagonalWitnessOf hFace n).active
  faceWitness := fun n => (faceDiagonalWitnessOf hFace n).witness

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
