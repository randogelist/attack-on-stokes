import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreSparseIndependentGM_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreSparseWeightedBudget_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
One sparse bounded-independent Gonek--Montgomery witness.
-/
def FaceCoreSparseGMWitness
    (slack H : ℕ) (η : ℝ) : Prop :=
  ∃ B : FaceCoreSparseBudget H,
    ∃ gap : ℝ, 0 < gap ∧
      2 * Real.pi ≤ faceBlockY slack H * gap ∧
      (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
        FaceCoreModeWithinSparseBudget B k →
        (∃ s, k s ≠ 0) →
        gap ≤ |faceCoreLinearForm H k|) ∧
      faceGMSparseTotalCost slack B gap ≤
        η * (faceLogScale H) ^ 2

/--
One sparse compatible-dependency Chen witness.
-/
def FaceCoreSparseChenWitness
    (slack H : ℕ) (η : ℝ) : Prop :=
  ∃ B : FaceCoreSparseBudget H,
    ∃ gap : ℝ, 0 < gap ∧
      (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
        FaceCoreModeWithinSparseBudget B k →
        FaceCoreQuarterCompatible k) ∧
      (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
        FaceCoreModeWithinSparseBudget B k →
        faceCoreLinearForm H k ≠ 0 →
        gap ≤ |faceCoreLinearForm H k|) ∧
      faceSparseChenTotalCost slack B gap ≤
        η * (faceLogScale H) ^ 2

/--
Hybrid sparse face law.

At each cofinal selected height the arithmetic may use whichever finite
mechanism is cheaper:
  * bounded independence + dimension-free Gonek--Montgomery localization; or
  * compatible exact dependencies + Chen localization.

No commitment to one mechanism is required globally.
-/
def CanonicalFaceCoreSparseHybridScalarLaw : Prop :=
  ∀ slack₀ : ℕ,
    ∀ η : ℝ, 0 < η →
      ∃ slack : ℕ, slack₀ ≤ slack ∧
        ∀ H₀ : ℕ,
          ∃ H : ℕ, H₀ ≤ H ∧ positiveFaceActive H ∧
            (FaceCoreSparseGMWitness slack H η ∨
              FaceCoreSparseChenWitness slack H η)

/-- Pure GM sparse law is a sufficient specialization of the hybrid law. -/
theorem sparseIndependentGM_to_hybrid
    (h : CanonicalFaceCoreSparseIndependentGMScalarLaw) :
    CanonicalFaceCoreSparseHybridScalarLaw := by
  intro slack₀ η hη
  obtain ⟨slack, hslack, hLaw⟩ := h slack₀ η hη
  refine ⟨slack, hslack, ?_⟩
  intro H₀
  obtain ⟨H, hH, hActive, B, gap, hgap, hLg, hForms, hCost⟩ :=
    hLaw H₀
  exact ⟨H, hH, hActive, Or.inl
    ⟨B, gap, hgap, hLg, hForms, hCost⟩⟩

/-- Compatible sparse Chen law is also a sufficient specialization. -/
theorem sparseChen_to_hybrid
    (h : CanonicalFaceCoreSparseScalarCostLaw) :
    CanonicalFaceCoreSparseHybridScalarLaw := by
  intro slack₀ η hη
  obtain ⟨slack, hslack, hLaw⟩ := h slack₀ η hη
  refine ⟨slack, hslack, ?_⟩
  intro H₀
  obtain ⟨H, hH, hActive, B, gap, hgap, hCompat, hForms, hCost⟩ :=
    hLaw H₀
  exact ⟨H, hH, hActive, Or.inr
    ⟨B, gap, hgap, hCompat, hForms, hCost⟩⟩

/--
Hybrid sparse law plus the two theorem ports supplies the cofinal face
recurrence.
-/
theorem sparseHybrid_to_cofinalHeightRecurrence
    (hAsym : FaceCoreAsymptotics)
    (hGM : QuantitativeGMFaceCoreSparseIndependentPort)
    (hChen : QuantitativeChenFaceCoreSparseBudgetPort)
    (hLaw : CanonicalFaceCoreSparseHybridScalarLaw) :
    CofinalHeightPositiveFaceRecurrence := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hChenPort⟩ := hChen
  intro slack₀ ε hε
  let C : ℝ := max 1 (max C₁ C₂)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  let η : ℝ := ε / (8 * C)
  have hη : 0 < η := by
    dsimp [η]
    positivity
  obtain ⟨slack, hslack, hLawH⟩ := hLaw slack₀ η hη
  obtain ⟨Ntail, hTail⟩ := hAsym.1 (ε / 4) (by linarith)
  refine ⟨slack, hslack, ?_⟩
  intro H₀
  obtain ⟨H, hH, hActive, hWitness⟩ :=
    hLawH (max H₀ Ntail)
  have hH₀' : H₀ ≤ H := (le_max_left H₀ Ntail).trans hH
  have ht : Ntail ≤ H := (le_max_right H₀ Ntail).trans hH
  let start : ℝ := faceBlockY slack H - (1 / 2 : ℝ)
  let L : ℝ := faceBlockY slack H
  have hL : 0 < L := by
    dsimp [L, faceBlockY]
    positivity
  have hcoreHit :
      ∃ t : ℝ,
        start ≤ t ∧ t ≤ start + L ∧
        faceCorePositiveDefect H t ≤
          (ε / 4) * (faceLogScale H) ^ 2 := by
    rcases hWitness with hgm | hchen
    · obtain ⟨B, gap, hgap, hLg, hForms, hCost⟩ := hgm
      obtain ⟨t, hstart, hend, hcore⟩ :=
        hGM H B gap start L hgap hL (by simpa [L] using hLg) hForms
      refine ⟨t, hstart, hend, hcore.trans ?_⟩
      have hηε : η ≤ ε / 4 := by
        dsimp [η, C]
        have hC1 : (1 : ℝ) ≤ C := le_max_left _ _
        have hden : 4 ≤ 8 * C := by nlinarith
        exact (div_le_div_iff₀ (by positivity) (by positivity)).2
          (by nlinarith [hε])
      exact hCost.trans
        (mul_le_mul_of_nonneg_right hηε (sq_nonneg _))
    · obtain ⟨B, gap, hgap, hCompat, hForms, hCost⟩ := hchen
      obtain ⟨t, hstart, hend, hcore⟩ :=
        hChenPort H B gap start L hgap hL hCompat hForms
      refine ⟨t, hstart, hend, hcore.trans ?_⟩
      have hC₁C : C₁ ≤ C := by
        exact le_trans (le_max_left C₁ C₂) (le_max_right 1 _)
      have hC₂C : C₂ ≤ C := by
        exact le_trans (le_max_right C₁ C₂) (le_max_right 1 _)
      have happ : 0 ≤ faceSparseBudgetApproximationCost B :=
        faceSparseBudgetApproximationCost_nonneg B
      have hm : 0 ≤ faceCoreMass H := by
        unfold faceCoreMass
        apply Finset.sum_nonneg
        intro i _
        by_cases hi : faceCoreIndex H i
        · simp [hi, (positiveFaceWeightedPacket H).weight_nonneg i]
        · simp [hi]
      have hent : 0 ≤ faceSparseBudgetEntropyFactor B :=
        faceSparseBudgetEntropyFactor_nonneg B
      have hloc :
          0 ≤ faceCoreMass H * faceSparseBudgetEntropyFactor B /
            (L * gap) := by
        positivity
      have hscaled :
          C₁ * faceSparseBudgetApproximationCost B +
              C₂ * faceCoreMass H * faceSparseBudgetEntropyFactor B /
                (L * gap)
            ≤
          C * faceSparseChenTotalCost slack B gap := by
        unfold faceSparseChenTotalCost
        dsimp [L]
        have h1 := mul_le_mul_of_nonneg_right hC₁C happ
        have h2 := mul_le_mul_of_nonneg_right hC₂C hloc
        linarith
      have hcost' :
          C * faceSparseChenTotalCost slack B gap ≤
            C * η * (faceLogScale H) ^ 2 :=
        mul_le_mul_of_nonneg_left hCost hC.le
      have hCeta : C * η = ε / 8 := by
        dsimp [η]
        field_simp [hC.ne']
        ring
      calc
        C₁ * faceSparseBudgetApproximationCost B +
            C₂ * faceCoreMass H * faceSparseBudgetEntropyFactor B /
              (L * gap)
          ≤ C * faceSparseChenTotalCost slack B gap := hscaled
        _ ≤ C * η * (faceLogScale H) ^ 2 := hcost'
        _ = (ε / 8) * (faceLogScale H) ^ 2 := by rw [hCeta]
        _ ≤ (ε / 4) * (faceLogScale H) ^ 2 := by
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  obtain ⟨t, hstart, hend, hcoreBound⟩ := hcoreHit
  have hleft : (positiveFaceRequest slack H).left < t := by
    change faceBlockY slack H - 1 < t
    dsimp [start] at hstart
    linarith
  have hright : t < (positiveFaceRequest slack H).right := by
    change t < 2 * faceBlockY slack H + 1
    dsimp [start, L] at hend
    linarith
  have htailMass :
      (positiveFaceWeightedPacket H).mass - faceCoreMass H ≤
        (ε / 4) * (faceLogScale H) ^ 2 :=
    hTail H ht
  have htailDef :
      faceTailPositiveDefect H t ≤
        (ε / 2) * (faceLogScale H) ^ 2 := by
    exact (faceTailPositiveDefect_le H t).trans
      (by
        have hx := mul_le_mul_of_nonneg_left htailMass
          (by norm_num : (0 : ℝ) ≤ 2)
        nlinarith)
  refine ⟨H, hH₀', hActive, t, ⟨hleft, hright⟩, ?_⟩
  rw [positiveDefect_eq_core_add_tail]
  linarith

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
