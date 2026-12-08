import MasterPackage.FinitePoissonMasterWindowEdges_uncompiled
import MasterPackage.AffineTailTwinReductionV30
import MasterPackage.GoldbachExact

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.SelectedPoissonWindowEdges

open FixedHeightPoissonEdges FinitePoissonResidualEdges
open ChallengerDefinitions ArithmeticSpecialisations AffineTailTwinReductionV30
open AffinePrimePowerStrippingV31 AffineFiniteWindowError_uncompiled
open GoldbachSectorGPRib

/-!
SOURCE ONLY — UNCOMPILED.

A selected finite set of literal arithmetic tasks needs neither its global
Encodable task codes nor the nonlinear dyadic mass encoding.  The same
diagonally dominant Poisson matrix acts directly on signed raw errors.

A positive per-task tolerance rescales the errors before the matrix is
applied. If the maximum residual is < 3/4, every selected raw error is
strictly below its own tolerance.

A reserved first coordinate tests the literal finite Goldbach prefix.
The other coordinates are arbitrary selected affine systems with arbitrary
real target slopes.  They need not be singular series, so no singular
series evaluation, global Cayley supremum, or one-point presentation is
required for these finite arithmetic implications.

This is a finite a posteriori criterion. No claim is made that the
inequality is easier to establish than the corresponding raw errors,
or that a residual is small for any untested window.
-/

/-- Maximum raw coordinate error over exactly the retained finite block. -/
def finiteRawNorm (a b : ℕ → ℝ) (K : ℕ) : ℝ :=
  (Finset.range (K + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩
    (fun m => |a m - b m|)

theorem raw_error_le_finiteRawNorm
    (a b : ℕ → ℝ) (K m : ℕ) (hm : m < K + 1) :
    |a m - b m| ≤ finiteRawNorm a b K := by
  unfold finiteRawNorm
  exact Finset.le_sup' _ (Finset.mem_range.mpr hm)

theorem finiteRawNorm_nonneg (a b : ℕ → ℝ) (K : ℕ) :
    0 ≤ finiteRawNorm a b K :=
  (abs_nonneg _).trans (raw_error_le_finiteRawNorm a b K 0 (by omega))

theorem finiteRawNorm_le_of_forall (a b : ℕ → ℝ) (K : ℕ) (C : ℝ)
    (h : ∀ m : ℕ, m < K + 1 → |a m - b m| ≤ C) :
    finiteRawNorm a b K ≤ C := by
  unfold finiteRawNorm
  exact Finset.sup'_le _ _ (fun m hm => h m (Finset.mem_range.mp hm))

/-- Zero extension is only a proof device; the finite matrix never
reads a coordinate outside its selected block. -/
def truncateRaw (K : ℕ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n < K + 1 then a n else 0

theorem finiteProbe_truncateRaw (a : ℕ → ℝ) (K m : ℕ) :
    finiteProbe (truncateRaw K a) m (K + 1) =
      finiteProbe a m (K + 1) := by
  unfold finiteProbe
  apply Finset.sum_congr rfl
  intro n hn
  simp [truncateRaw, Finset.mem_range.mp hn]

theorem finite_raw_diagonal_error
    (a b : ℕ → ℝ) (K m : ℕ) (hm : m < K + 1) :
    |(finiteProbe a m (K + 1) - finiteProbe b m (K + 1)) -
        (a m - b m)| ≤ finiteRawNorm a b K / 4 := by
  have hb : ∀ n : ℕ, |truncateRaw K a n - truncateRaw K b n| ≤
      finiteRawNorm a b K := by
    intro n
    by_cases hn : n < K + 1
    · simpa [truncateRaw, hn] using raw_error_le_finiteRawNorm a b K n hn
    · simpa [truncateRaw, hn] using finiteRawNorm_nonneg a b K
  have h := FINITE_FIXED_PROBE_ERROR (truncateRaw K a) (truncateRaw K b)
    (finiteRawNorm a b K) hb m (K + 1) hm
  rw [finiteProbe_truncateRaw, finiteProbe_truncateRaw] at h
  simpa [truncateRaw, hm] using h

/-- Raw finite inverse stability: no mass envelope, normalization,
global boundedness or decay of the input is assumed. -/
theorem SELECTED_RAW_INVERSE_BOUND (a b : ℕ → ℝ) (K : ℕ) :
    finiteRawNorm a b K ≤ (4 / 3 : ℝ) * finiteResidual a b K := by
  have hs : finiteRawNorm a b K ≤
      finiteResidual a b K + finiteRawNorm a b K / 4 := by
    apply finiteRawNorm_le_of_forall
    intro m hm
    let p : ℝ := finiteProbe a m (K + 1) - finiteProbe b m (K + 1)
    let d : ℝ := a m - b m
    have he : |p - d| ≤ finiteRawNorm a b K / 4 :=
      finite_raw_diagonal_error a b K m hm
    have hp : |p| ≤ finiteResidual a b K :=
      residualAt_le_finiteResidual a b K m hm
    change |d| ≤ _
    have hid : d = p + -(p - d) := by ring
    calc
      |d| = |p + -(p-d)| := congrArg abs hid
      _ ≤ |p| + |-(p-d)| := abs_add_le _ _
      _ ≤ _ := by rw [abs_neg]; linarith
  linarith

theorem SELECTED_RAW_FORWARD_BOUND (a b : ℕ → ℝ) (K : ℕ) :
    finiteResidual a b K ≤ (5 / 4 : ℝ) * finiteRawNorm a b K := by
  apply finiteResidual_le_of_forall
  intro m hm
  let p : ℝ := finiteProbe a m (K + 1) - finiteProbe b m (K + 1)
  let d : ℝ := a m - b m
  have he : |p - d| ≤ finiteRawNorm a b K / 4 :=
    finite_raw_diagonal_error a b K m hm
  have hd : |d| ≤ finiteRawNorm a b K := raw_error_le_finiteRawNorm a b K m hm
  change |p| ≤ _
  have hid : p = d + (p - d) := by ring
  calc
    |p| = |d + (p-d)| := congrArg abs hid
    _ ≤ |d| + |p-d| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- Explicit condition number bound for the finite selected matrix. -/
theorem SELECTED_RAW_TWO_SIDED (a b : ℕ → ℝ) (K : ℕ) :
    (3 / 4 : ℝ) * finiteRawNorm a b K ≤ finiteResidual a b K ∧
      finiteResidual a b K ≤ (5 / 4 : ℝ) * finiteRawNorm a b K := by
  constructor
  · linarith [SELECTED_RAW_INVERSE_BOUND a b K]
  · exact SELECTED_RAW_FORWARD_BOUND a b K

/-- Scale each retained raw coordinate by a chosen positive tolerance. -/
def scaledRawError (a b δ : ℕ → ℝ) (m : ℕ) : ℝ :=
  (a m - b m) / δ m

def scaledResidual (a b δ : ℕ → ℝ) (K : ℕ) : ℝ :=
  finiteResidual (scaledRawError a b δ) (fun _ => 0) K

theorem SCALED_RESIDUAL_TO_LOCAL_ERROR
    (a b δ : ℕ → ℝ) (K m : ℕ) (hm : m < K + 1)
    (hδ : 0 < δ m) (h : scaledResidual a b δ K < 3 / 4) :
    |a m - b m| < δ m := by
  have hs := SELECTED_RAW_INVERSE_BOUND
    (scaledRawError a b δ) (fun _ => 0) K
  have he := raw_error_le_finiteRawNorm
    (scaledRawError a b δ) (fun _ => 0) K m hm
  have hlt : |scaledRawError a b δ m - 0| < 1 := by
    unfold scaledResidual at h
    linarith
  simp only [scaledRawError, sub_zero, abs_div, abs_of_pos hδ] at hlt
  have hh := (div_lt_iff₀ hδ).mp hlt
  simpa using hh

/-- Finite task row zero is the binary Goldbach-prefix check.  Row j+1
is the j-th selected normalized affine correlation. -/
def selectedValue (S : ℕ → FiniteAffineSystem) (X m : ℕ) : ℝ :=
  if m = 0 then goldbachPrefixIndicator X
  else (S (m - 1)).weightedCorrelation X / (X : ℝ)

def selectedTarget (σ : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 1 else σ (m - 1)

def selectedTolerance (δ : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 1 else δ (m - 1)

def selectedArithmeticResidual (S : ℕ → FiniteAffineSystem)
    (σ δ : ℕ → ℝ) (X K : ℕ) : ℝ :=
  scaledResidual (selectedValue S X) (selectedTarget σ)
    (selectedTolerance δ) K

theorem SELECTED_RESIDUAL_TO_GOLDBACH_PREFIX
    (S : ℕ → FiniteAffineSystem) (σ δ : ℕ → ℝ) (X K : ℕ)
    (h : selectedArithmeticResidual S σ δ X K < 3 / 4) :
    GoldbachValidUpTo X := by
  have he := SCALED_RESIDUAL_TO_LOCAL_ERROR
    (selectedValue S X) (selectedTarget σ) (selectedTolerance δ)
    K 0 (by omega) (by simp [selectedTolerance]) h
  have hlt : |goldbachPrefixIndicator X - 1| < 1 := by
    simpa [selectedValue, selectedTarget, selectedTolerance] using he
  classical
  by_contra hn
  have hz : goldbachPrefixIndicator X = 0 := by
    simp [goldbachPrefixIndicator, hn]
  rw [hz] at hlt
  norm_num at hlt

theorem SELECTED_RESIDUAL_TO_GOLDBACH_PAIRS
    (S : ℕ → FiniteAffineSystem) (σ δ : ℕ → ℝ) (X K : ℕ)
    (h : selectedArithmeticResidual S σ δ X K < 3 / 4) :
    ∀ N : ℕ, N ≤ X → 4 ≤ N → 2 ∣ N →
      GoldbachConjecture.FiniteCore.HasPrimePair N := by
  intro N hNX h4 he
  exact GoldbachConjecture.FiniteCore.pair_of_weightedCount_pos
    (SELECTED_RESIDUAL_TO_GOLDBACH_PREFIX S σ δ X K h N hNX h4 he)

theorem SELECTED_RESIDUAL_TO_AFFINE_ERROR
    (S : ℕ → FiniteAffineSystem) (σ δ : ℕ → ℝ) (X K j : ℕ)
    (hj : j < K) (hδ : 0 < δ j)
    (h : selectedArithmeticResidual S σ δ X K < 3 / 4) :
    |(S j).weightedCorrelation X / (X : ℝ) - σ j| < δ j := by
  have ht : 0 < selectedTolerance δ (j+1) := by
    simpa [selectedTolerance] using hδ
  have he := SCALED_RESIDUAL_TO_LOCAL_ERROR
    (selectedValue S X) (selectedTarget σ) (selectedTolerance δ)
    K (j+1) (by omega) ht h
  simpa [selectedValue, selectedTarget, selectedTolerance] using he

/-- The selected target slope can be ANY real value. This edge does not
need admissibility or a singular-series convergence theorem. -/
theorem SELECTED_RESIDUAL_TO_PREFIX_ERROR
    (S : ℕ → FiniteAffineSystem) (σ δ : ℕ → ℝ) (X K j : ℕ)
    (hX : 0 < X) (hj : j < K) (hδ : 0 < δ j)
    (h : selectedArithmeticResidual S σ δ X K < 3 / 4) :
    affinePrefixError (S j) (σ j) X ≤ δ j * (X : ℝ) := by
  have hr := SELECTED_RESIDUAL_TO_AFFINE_ERROR S σ δ X K j hj hδ h
  have hXR : 0 < (X : ℝ) := by exact_mod_cast hX
  have hid : (S j).weightedCorrelation X - σ j * (X : ℝ) =
      ((S j).weightedCorrelation X / (X : ℝ) - σ j) * (X : ℝ) := by
    field_simp [hXR.ne'] <;> ring
  rw [affinePrefixError, hid, abs_mul, abs_of_nonneg hXR.le]
  exact mul_le_mul_of_nonneg_right hr.le hXR.le

/-- Two selected finite residuals produce simultaneous (separately
witnessed) prime-window conclusions for every selected affine system. -/
theorem SELECTED_TWO_RESIDUALS_TO_ALL_WINDOW_HITS
    (S : ℕ → FiniteAffineSystem) (σ δX δY C : ℕ → ℝ)
    (X Y K : ℕ) (hX : 0 < X) (hXY : X ≤ Y)
    (hδX : ∀ j < K, 0 < δX j) (hδY : ∀ j < K, 0 < δY j)
    (hLeft : selectedArithmeticResidual S σ δX X K < 3 / 4)
    (hRight : selectedArithmeticResidual S σ δY Y K < 3 / 4)
    (hCont : ∀ j < K, affinePrimePowerContamination (S j) 1 Y ≤ C j)
    (hMargin : ∀ j < K, δX j * (X : ℝ) + δY j * (Y : ℝ) + C j <
      σ j * ((Y : ℝ) - (X : ℝ))) :
    GoldbachValidUpTo Y ∧
      ∀ j < K, ∃ n : ℕ, X < n ∧ n ≤ Y ∧ (S j).PrimePatternAt n := by
  refine ⟨SELECTED_RESIDUAL_TO_GOLDBACH_PREFIX S σ δY Y K hRight, ?_⟩
  intro j hj
  have hx := SELECTED_RESIDUAL_TO_PREFIX_ERROR S σ δX X K j
    hX hj (hδX j hj) hLeft
  have hy := SELECTED_RESIDUAL_TO_PREFIX_ERROR S σ δY Y K j
    (lt_of_lt_of_le hX hXY) hj (hδY j hj) hRight
  apply FINITE_WINDOW_HIT_OF_ERROR_BUDGET (S j) (σ j) X Y hXY
  linarith [hCont j hj, hMargin j hj]

/-- Quantitative count, not just existence, for every selected task.
A lower bound can be negative unless the signed margin is positive. -/
theorem SELECTED_TWO_RESIDUALS_TO_WINDOW_COUNT
    (S : ℕ → FiniteAffineSystem) (σ δX δY C : ℕ → ℝ)
    (X Y K j : ℕ) (hX : 0 < X) (hXY : X ≤ Y)
    (hY2 : 2 ≤ Y) (hYA : 3 * AffinePrimePowerNativeBoundV32.affineEnvelopeCoefficient (S j) ≤ Y)
    (hj : j < K) (hdX : 0 < δX j) (hdY : 0 < δY j)
    (hLeft : selectedArithmeticResidual S σ δX X K < 3 / 4)
    (hRight : selectedArithmeticResidual S σ δY Y K < 3 / 4)
    (hCont : affinePrimePowerContamination (S j) 1 Y ≤ C j) :
    (σ j * ((Y : ℝ) - (X : ℝ)) -
      δX j * (X : ℝ) - δY j * (Y : ℝ) - C j) /
        ((2 * Real.log (Y : ℝ)) ^ (S j).forms.card) ≤
          (affineTailPrimePatternCount (S j) (X + 1) Y : ℝ) := by
  have hx := SELECTED_RESIDUAL_TO_PREFIX_ERROR S σ δX X K j hX hj hdX hLeft
  have hy := SELECTED_RESIDUAL_TO_PREFIX_ERROR S σ δY Y K j
    (hX.trans_le hXY) hj hdY hRight
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by
    exact_mod_cast (show 1 ≤ Y by omega)
  have hd : 0 ≤ (2 * Real.log (Y : ℝ)) ^ (S j).forms.card :=
    pow_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hY1)) _
  have hc := FINITE_WINDOW_COUNT_OF_ERROR_BUDGET (S j) (σ j) X Y hXY hY2 hYA
  apply le_trans _ hc
  apply div_le_div_of_nonneg_right _ hd
  linarith

/-- An explicit finite twin window and Goldbach prefix from the very
same two residuals. The twin target slope need not be the twin constant. -/
theorem SELECTED_TWO_RESIDUALS_TO_TWIN_AND_GOLDBACH
    (σ δX δY C : ℝ) (X Y : ℕ) (hX : 0 < X) (hXY : X ≤ Y)
    (hdX : 0 < δX) (hdY : 0 < δY)
    (hLeft : selectedArithmeticResidual
      (fun _ => (pairPattern 2).toAffineSystem) (fun _ => σ)
      (fun _ => δX) X 1 < 3 / 4)
    (hRight : selectedArithmeticResidual
      (fun _ => (pairPattern 2).toAffineSystem) (fun _ => σ)
      (fun _ => δY) Y 1 < 3 / 4)
    (hCont : affinePrimePowerContamination (pairPattern 2).toAffineSystem 1 Y ≤ C)
    (hMargin : δX * (X : ℝ) + δY * (Y : ℝ) + C <
      σ * ((Y : ℝ) - (X : ℝ))) :
    GoldbachValidUpTo Y ∧
      ∃ n : ℕ, X < n ∧ n ≤ Y ∧ AttackOnTPC.TwinAt n := by
  have h := SELECTED_TWO_RESIDUALS_TO_ALL_WINDOW_HITS
    (fun _ => (pairPattern 2).toAffineSystem) (fun _ => σ)
    (fun _ => δX) (fun _ => δY) (fun _ => C) X Y 1 hX hXY
    (fun _ _ => hdX) (fun _ _ => hdY) hLeft hRight
    (fun _ _ => hCont) (fun _ _ => hMargin)
  obtain ⟨n, hnX, hnY, hn⟩ := h.2 0 (by decide)
  exact ⟨h.1, n, hnX, hnY, twinAt_of_pairPattern_primePattern hn⟩

end MasterPackage.SelectedPoissonWindowEdges

#print axioms MasterPackage.SelectedPoissonWindowEdges.SELECTED_RAW_TWO_SIDED
#print axioms MasterPackage.SelectedPoissonWindowEdges.SCALED_RESIDUAL_TO_LOCAL_ERROR
#print axioms MasterPackage.SelectedPoissonWindowEdges.SELECTED_RESIDUAL_TO_GOLDBACH_PAIRS
#print axioms MasterPackage.SelectedPoissonWindowEdges.SELECTED_TWO_RESIDUALS_TO_ALL_WINDOW_HITS
#print axioms MasterPackage.SelectedPoissonWindowEdges.SELECTED_TWO_RESIDUALS_TO_WINDOW_COUNT
#print axioms MasterPackage.SelectedPoissonWindowEdges.SELECTED_TWO_RESIDUALS_TO_TWIN_AND_GOLDBACH
