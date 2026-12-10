import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreWeightedScalar_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.CofinalHeightPrimeReceivers_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Sparse coordinatewise Fourier budget.

Budget zero means that the corresponding zero coordinate is not localized by
Chen's trigonometric polynomial and is excluded from the bounded relation box.
-/
abbrev FaceCoreSparseBudget (H : ℕ) :=
  ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℕ

/--
Integer mode inside a sparse budget box.

When B(s)=0 this forces k(s)=0, so omitted coordinates do not enter any
small-divisor or compatibility condition.
-/
def FaceCoreModeWithinSparseBudget
    {H : ℕ} (B : FaceCoreSparseBudget H)
    (k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ) : Prop :=
  ∀ s, Int.natAbs (k s) ≤ B s

/--
Sparse approximation cost.

An omitted coordinate B(s)=0 is paid deterministically at cost 2*w_s, since
0 <= 1+sin(theta) <= 2.  Retained coordinates use the finite Chen Fourier
approximation cost.
-/
noncomputable def faceSparseBudgetApproximationCost
    {H : ℕ} (B : FaceCoreSparseBudget H) : ℝ :=
  ∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
    if B s = 0 then
      2 * faceCoreWeightAtZero H s
    else
      faceChenFixedBudgetError (B s) * faceCoreWeightAtZero H s

/--
Entropy factor of the retained coordinates only.

Omitted coordinates contribute multiplicative factor one.
-/
noncomputable def faceSparseBudgetEntropyFactor
    {H : ℕ} (B : FaceCoreSparseBudget H) : ℝ :=
  ∏ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
    if B s = 0 then 1 else (B s : ℝ)

/-- Sparse approximation cost is nonnegative. -/
theorem faceSparseBudgetApproximationCost_nonneg
    {H : ℕ} (B : FaceCoreSparseBudget H) :
    0 ≤ faceSparseBudgetApproximationCost B := by
  unfold faceSparseBudgetApproximationCost
  apply Finset.sum_nonneg
  intro s _
  by_cases hs : B s = 0
  · simp [hs, faceCoreWeightAtZero,
      (positiveFaceWeightedPacket H).weight_nonneg]
  · simp only [hs, if_false]
    unfold faceChenFixedBudgetError faceCoreWeightAtZero
    positivity

/-- Sparse entropy factor is nonnegative. -/
theorem faceSparseBudgetEntropyFactor_nonneg
    {H : ℕ} (B : FaceCoreSparseBudget H) :
    0 ≤ faceSparseBudgetEntropyFactor B := by
  unfold faceSparseBudgetEntropyFactor
  apply Finset.prod_nonneg
  intro s _
  by_cases hs : B s = 0
  · simp [hs]
  · simp [hs]

/--
The common weighted budget is the special case where no coordinate is omitted.
-/
theorem sparseApproximation_eq_weighted_of_admissible
    {H : ℕ} (B : FaceCoreBudget H) (hB : B.Admissible) :
    faceSparseBudgetApproximationCost B =
      faceWeightedBudgetApproximationCost B := by
  unfold faceSparseBudgetApproximationCost
    faceWeightedBudgetApproximationCost
  apply Finset.sum_congr rfl
  intro s _
  have hs : B s ≠ 0 := Nat.ne_of_gt (hB s)
  simp [hs]

theorem sparseEntropy_eq_weighted_of_admissible
    {H : ℕ} (B : FaceCoreBudget H) (hB : B.Admissible) :
    faceSparseBudgetEntropyFactor B =
      faceWeightedBudgetEntropyFactor B := by
  unfold faceSparseBudgetEntropyFactor
    faceWeightedBudgetEntropyFactor
  apply Finset.prod_congr rfl
  intro s _
  have hs : B s ≠ 0 := Nat.ne_of_gt (hB s)
  simp [hs]

/--
Sparse weighted Chen theorem-port.

This is the natural theorem reconstruction after permitting zero budgets:
Chen is applied only to retained coordinates, while omitted coordinate defect
is charged in the deterministic approximation term.
-/
def QuantitativeChenFaceCoreSparseBudgetPort : Prop :=
  ∃ C₁ C₂ : ℝ, 1 ≤ C₁ ∧ 0 < C₂ ∧
    ∀ H : ℕ,
      ∀ B : FaceCoreSparseBudget H,
        ∀ gap start L : ℝ,
          0 < gap →
          0 < L →
          (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
            FaceCoreModeWithinSparseBudget B k →
            FaceCoreQuarterCompatible k) →
          (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
            FaceCoreModeWithinSparseBudget B k →
            faceCoreLinearForm H k ≠ 0 →
            gap ≤ |faceCoreLinearForm H k|) →
          ∃ t : ℝ,
            start ≤ t ∧ t ≤ start + L ∧
            faceCorePositiveDefect H t ≤
              C₁ * faceSparseBudgetApproximationCost B +
              C₂ * faceCoreMass H *
                faceSparseBudgetEntropyFactor B / (L * gap)

/-- Raw sparse Chen cost at one selected face height. -/
noncomputable def faceSparseChenTotalCost
    {H : ℕ} (slack : ℕ) (B : FaceCoreSparseBudget H) (gap : ℝ) : ℝ :=
  faceSparseBudgetApproximationCost B +
    faceCoreMass H * faceSparseBudgetEntropyFactor B /
      (faceBlockY slack H * gap)

/--
Sparse scalar face research law.

For each requested precision choose one larger slack.  Cofinally in height,
choose a sparse coordinate set, finite budgets on retained coordinates and one
compatible nonzero-form gap whose total normalized Chen cost is arbitrarily
small.
-/
def CanonicalFaceCoreSparseScalarCostLaw : Prop :=
  ∀ slack₀ : ℕ,
    ∀ ε : ℝ, 0 < ε →
      ∃ slack : ℕ, slack₀ ≤ slack ∧
        ∀ H₀ : ℕ,
          ∃ H : ℕ, H₀ ≤ H ∧ positiveFaceActive H ∧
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
                  ε * (faceLogScale H) ^ 2

/-- Existing admissible weighted scalar law is a stronger special case. -/
theorem weightedScalarCost_to_sparseScalarCost
    (h : CanonicalFaceCoreWeightedScalarCostLaw) :
    CanonicalFaceCoreSparseScalarCostLaw := by
  intro slack₀ ε hε
  obtain ⟨slack, hslack, hLaw⟩ := h slack₀ ε hε
  refine ⟨slack, hslack, ?_⟩
  intro H₀
  obtain ⟨H, hH, hActive, B, hBadm, gap, hgap,
    hCompat, hForms, hCost⟩ := hLaw H₀
  refine ⟨H, hH, hActive, B, gap, hgap, ?_, ?_, ?_⟩
  · intro k hk
    exact hCompat k (by
      intro s
      exact hk s)
  · intro k hk hnonzero
    exact hForms k (by
      intro s
      exact hk s) hnonzero
  · unfold faceSparseChenTotalCost faceWeightedChenTotalCost
    rw [sparseApproximation_eq_weighted_of_admissible B hBadm,
      sparseEntropy_eq_weighted_of_admissible B hBadm]
    exact hCost

/--
Sparse scalar law plus sparse Chen theorem-port gives the cofinal face
recurrence consumed by Montgomery.
-/
theorem sparseScalarCost_to_cofinalHeightRecurrence
    (hAsym : FaceCoreAsymptotics)
    (hPort : QuantitativeChenFaceCoreSparseBudgetPort)
    (hLaw : CanonicalFaceCoreSparseScalarCostLaw) :
    CofinalHeightPositiveFaceRecurrence := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hPort⟩ := hPort
  intro slack₀ ε hε
  let C : ℝ := C₁ + C₂ + 1
  have hC : 0 < C := by
    dsimp [C]
    linarith
  let δ : ℝ := ε / (4 * C)
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  obtain ⟨slack, hslack, hLawH⟩ := hLaw slack₀ δ hδ
  obtain ⟨Ntail, hTail⟩ := hAsym.1 (ε / 4) (by linarith)
  refine ⟨slack, hslack, ?_⟩
  intro H₀
  obtain ⟨H, hH, hActive, B, gap, hgap,
    hCompat, hForms, hCost⟩ :=
    hLawH (max H₀ Ntail)
  have hH₀' : H₀ ≤ H := (le_max_left H₀ Ntail).trans hH
  have ht : Ntail ≤ H := (le_max_right H₀ Ntail).trans hH
  let start : ℝ := faceBlockY slack H - (1 / 2 : ℝ)
  let L : ℝ := faceBlockY slack H
  have hL : 0 < L := by
    dsimp [L, faceBlockY]
    positivity
  obtain ⟨t, hstart, hend, hcore⟩ :=
    hPort H B gap start L hgap hL hCompat hForms
  have hleft : (positiveFaceRequest slack H).left < t := by
    change faceBlockY slack H - 1 < t
    dsimp [start] at hstart
    linarith
  have hright : t < (positiveFaceRequest slack H).right := by
    change t < 2 * faceBlockY slack H + 1
    dsimp [start, L] at hend
    linarith
  have happ :
      0 ≤ faceSparseBudgetApproximationCost B :=
    faceSparseBudgetApproximationCost_nonneg B
  have hm : 0 ≤ faceCoreMass H := by
    unfold faceCoreMass
    apply Finset.sum_nonneg
    intro i _
    by_cases hi : faceCoreIndex H i
    · simp [hi, (positiveFaceWeightedPacket H).weight_nonneg i]
    · simp [hi]
  have hent :
      0 ≤ faceSparseBudgetEntropyFactor B :=
    faceSparseBudgetEntropyFactor_nonneg B
  have hloc :
      0 ≤ faceCoreMass H * faceSparseBudgetEntropyFactor B /
        (faceBlockY slack H * gap) := by
    positivity
  have happ_le :
      faceSparseBudgetApproximationCost B ≤
        δ * (faceLogScale H) ^ 2 := by
    unfold faceSparseChenTotalCost at hCost
    linarith
  have hloc_le :
      faceCoreMass H * faceSparseBudgetEntropyFactor B /
          (faceBlockY slack H * gap)
        ≤ δ * (faceLogScale H) ^ 2 := by
    unfold faceSparseChenTotalCost at hCost
    linarith
  have hcoreBound :
      faceCorePositiveDefect H t ≤
        (ε / 2) * (faceLogScale H) ^ 2 := by
    have h1 :=
      mul_le_mul_of_nonneg_left happ_le (by linarith : 0 ≤ C₁)
    have h2 :=
      mul_le_mul_of_nonneg_left hloc_le hC₂.le
    have hsum :
        C₁ * faceSparseBudgetApproximationCost B +
            C₂ * faceCoreMass H * faceSparseBudgetEntropyFactor B /
              (faceBlockY slack H * gap)
          ≤
        (C₁ + C₂) * δ * (faceLogScale H) ^ 2 := by
      linarith
    have hcoeff : (C₁ + C₂) * δ ≤ ε / 4 := by
      dsimp [δ, C]
      have hsumC : C₁ + C₂ ≤ C := by
        dsimp [C]
        linarith
      have hfrac : (C₁ + C₂) / C ≤ 1 := by
        exact (div_le_one hC).2 hsumC
      calc
        (C₁ + C₂) * (ε / (4 * C))
          = ((C₁ + C₂) / C) * (ε / 4) := by
              field_simp [hC.ne']
              ring
        _ ≤ 1 * (ε / 4) :=
          mul_le_mul_of_nonneg_right hfrac (by positivity)
        _ = ε / 4 := by ring
    exact hcore.trans (hsum.trans (by
      have hs := mul_le_mul_of_nonneg_right hcoeff
        (sq_nonneg (faceLogScale H))
      nlinarith))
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
