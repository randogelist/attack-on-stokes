import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.WitnessedSingleScalarDefect_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Canonical diagonal WA07 witness.

The tolerance is fixed once and for all to 1/(n+1); no arbitrary defect
sequence is carried as research data.
-/
structure WA07CanonicalDiagonalWitness : Type where
  upperThreshold : ℕ → ℕ
  upper_tail :
    ∀ n Y : ℕ,
      upperThreshold n ≤ Y →
      upperCanonicalDiniRatio Y ≤ wa07DiagonalPrecision n

  faceSlack : ℕ → ℕ
  faceSlack_ge : ∀ n, n ≤ faceSlack n
  faceHeight : ℕ → ℕ → ℕ
  faceHeight_ge : ∀ n H₀, H₀ ≤ faceHeight n H₀
  faceActive : ∀ n H₀, positiveFaceActive (faceHeight n H₀)
  faceWitness :
    ∀ n H₀,
      FaceCoreSparseGMWitness
          (faceSlack n) (faceHeight n H₀) (wa07DiagonalPrecision n) ∨
        FaceCoreSparseChenWitness
          (faceSlack n) (faceHeight n H₀) (wa07DiagonalPrecision n)

/-- Singular canonical diagonal research proposition. -/
def WA07CanonicalDiagonalLaw : Prop :=
  Nonempty WA07CanonicalDiagonalWitness

/-- A canonical diagonal witness yields the upper scalar Dini law. -/
theorem canonicalDiagonal_to_upper
    (W : WA07CanonicalDiagonalWitness) :
    CriticalHighShellCanonicalDiniRatioLaw := by
  intro ε hε
  obtain ⟨N, hN⟩ :=
    (Metric.tendsto_atTop.1 wa07DiagonalPrecision_tendsto_zero) ε hε
  refine ⟨W.upperThreshold N, ?_⟩
  intro Y hY
  have hd := hN N le_rfl
  have hdlt : wa07DiagonalPrecision N < ε := by
    simpa [Real.dist_eq, abs_of_nonneg (wa07DiagonalPrecision_pos N).le] using hd
  exact (W.upper_tail N Y hY).trans hdlt.le

/-- A canonical diagonal witness yields the hybrid cofinal face law. -/
theorem canonicalDiagonal_to_face
    (W : WA07CanonicalDiagonalWitness) :
    CanonicalFaceCoreSparseHybridScalarLaw := by
  intro slack₀ ε hε
  obtain ⟨N, hN⟩ :=
    (Metric.tendsto_atTop.1 wa07DiagonalPrecision_tendsto_zero) ε hε
  let n : ℕ := max N slack₀
  have hnN : N ≤ n := le_max_left _ _
  have hnSlack : slack₀ ≤ n := le_max_right _ _
  have hd := hN n hnN
  have hdlt : wa07DiagonalPrecision n < ε := by
    simpa [Real.dist_eq, abs_of_nonneg (wa07DiagonalPrecision_pos n).le] using hd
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

/-- Canonical diagonal witness yields both optimized sector laws. -/
theorem canonicalDiagonal_to_sectorLaws
    (W : WA07CanonicalDiagonalWitness) :
    CriticalHighShellCanonicalDiniRatioLaw ∧
      CanonicalFaceCoreSparseHybridScalarLaw :=
  ⟨canonicalDiagonal_to_upper W, canonicalDiagonal_to_face W⟩

/--
The optimized sector laws canonically produce a diagonal witness.
-/
noncomputable def canonicalDiagonalOfSectorLaws
    (hUpper : CriticalHighShellCanonicalDiniRatioLaw)
    (hFace : CanonicalFaceCoreSparseHybridScalarLaw) :
    WA07CanonicalDiagonalWitness where
  upperThreshold := upperDiagonalThresholdOf hUpper
  upper_tail := fun n Y hY =>
    upperDiagonalThresholdOf_spec hUpper n Y hY
  faceSlack := fun n => (faceDiagonalFamilyOf hFace n).slack
  faceSlack_ge := fun n => (faceDiagonalFamilyOf hFace n).slack_ge
  faceHeight := fun n H₀ => (faceDiagonalFamilyOf hFace n).height H₀
  faceHeight_ge := fun n H₀ => (faceDiagonalFamilyOf hFace n).height_ge H₀
  faceActive := fun n H₀ => (faceDiagonalFamilyOf hFace n).active H₀
  faceWitness := fun n H₀ => (faceDiagonalFamilyOf hFace n).witness H₀

/-- Exact equivalence with the current sharp two-sector form. -/
theorem canonicalDiagonalLaw_iff_sectorLaws :
    WA07CanonicalDiagonalLaw ↔
      CriticalHighShellCanonicalDiniRatioLaw ∧
        CanonicalFaceCoreSparseHybridScalarLaw := by
  constructor
  · rintro ⟨W⟩
    exact canonicalDiagonal_to_sectorLaws W
  · rintro ⟨hUpper, hFace⟩
    exact ⟨canonicalDiagonalOfSectorLaws hUpper hFace⟩

/--
Exact equivalence between the arbitrary witnessed scalar packaging and the
fixed canonical diagonal packaging.
-/
theorem canonicalDiagonalLaw_iff_witnessedSingleScalarLaw :
    WA07CanonicalDiagonalLaw ↔ WA07WitnessedSingleScalarLaw := by
  rw [canonicalDiagonalLaw_iff_sectorLaws,
    witnessedSingleScalarLaw_iff_sectorLaws]

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
