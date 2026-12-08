import MasterPackage.WeilCellContourReceiptV47_uncompiled
import MasterPackage.WeilClusteredWindowPacketV46_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.WeilContourClusterPacketV47

open LanglandsAssembly.AHVRPNTSharpCutoff
open AttackOnTPC.UniversalShiftedEdge
open AttackOnTPC.WeilKernel
open WeilCertifiedTailV40
open WeilQuantitativeHeightV41
open WeilContourCountV44
open WeilClusterCountReceiptV46
open WeilClusteredWindowPacketV46
open WeilCellContourReceiptV47
open WeilNormalizedPacketV44
open WeilLocalThreeHalvesHeight_uncompiled
open WeilNumericalCountingV43

/-! UNCOMPILED. Local contour counts supply aggregate cell masses;
a separate enclosing contour supplies the global upper count.
A real upper count is rounded down using the integer mass identity.
Both count enclosures and numerical evaluation remain supplied data. -/

def integerContourUpper {H : ℕ} (C : RectangularCountCertificate H) : ℝ :=
  (Nat.floor C.upper : ℝ)

theorem INTEGER_CONTOUR_UPPER_SOUND
    (hS : ZeroKernelSummable) (H : ℕ) (C : RectangularCountCertificate H) :
    boundedZeroCount H ≤ integerContourUpper C := by
  have hU := C.BOUNDED_ZERO_COUNT_UPPER hS
  have he := ACTUAL_ZERO_COUNT_IS_INTEGER hS H
  rw [he] at hU
  have h0 : 0 ≤ C.upper := (Nat.cast_nonneg (actualZeroCountNat hS H)).trans hU
  have hn : actualZeroCountNat hS H ≤ Nat.floor C.upper :=
    (Nat.le_floor_iff h0).mpr hU
  rw [he]
  unfold integerContourUpper
  exact_mod_cast hn

theorem integerContourUpper_le {H : ℕ}
    (hS : ZeroKernelSummable) (C : RectangularCountCertificate H) :
    integerContourUpper C ≤ C.upper := by
  have h := C.BOUNDED_ZERO_COUNT_UPPER hS
  rw [ACTUAL_ZERO_COUNT_IS_INTEGER hS H] at h
  exact Nat.floor_le ((Nat.cast_nonneg (actualZeroCountNat hS H)).trans h)

structure ContourClusterData (M : ℕ) where
  layout : ClusterLayout
  cell : ∀ i : ℕ, i ∈ layout.cells → CellContourCertificate (M+1) layout i
  enclosing : RectangularCountCertificate (M+1)
  kernelValue : ℕ → ℕ → ℝ
  correctionValue : ℕ → ℝ
  output : ℕ → ℝ

namespace ContourClusterData
variable {M : ℕ} (P : ContourClusterData M)

def toPacket (hS : ZeroKernelSummable) (hRH : PrincipalStripRH) :
    ClusteredPacket M where
  receipt := contourClusterReceipt hS hRH (M+1) P.layout P.cell
  kernelValue := P.kernelValue
  correctionValue := P.correctionValue
  output := P.output

def upper : ℝ := integerContourUpper P.enclosing

theorem upper_sound (hS : ZeroKernelSummable) :
    boundedZeroCount (M+1) ≤ P.upper :=
  INTEGER_CONTOUR_UPPER_SOUND hS (M+1) P.enclosing

def mass (hS : ZeroKernelSummable) (hRH : PrincipalStripRH) : ℝ :=
  (P.toPacket hS hRH).receipt.mass

theorem mass_nonneg (hS : ZeroKernelSummable) (hRH : PrincipalStripRH) :
    0 ≤ P.mass hS hRH :=
  (P.toPacket hS hRH).receipt.mass_nonneg

def locationTolerance (hS : ZeroKernelSummable) (hRH : PrincipalStripRH)
    (X : ℕ) : ℝ :=
  Real.sqrt (X : ℝ)/(768*(P.mass hS hRH+1))

def kernelTolerance (hS : ZeroKernelSummable) (hRH : PrincipalStripRH) : ℝ :=
  1/(256*(P.mass hS hRH+1))

theorem retained_budget
    (hS : ZeroKernelSummable) (hRH : PrincipalStripRH)
    (X : ℕ) (hX : 1 ≤ X) :
    P.mass hS hRH * (P.kernelTolerance hS hRH+
      (3/Real.sqrt (X : ℝ))*P.locationTolerance hS hRH X) ≤ 1/128 := by
  let W := P.mass hS hRH
  have hw : 0 ≤ W := P.mass_nonneg hS hRH
  have hd : 0 < W+1 := by linarith
  have hs : 0 < Real.sqrt (X : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast (show 0 < X by omega))
  change W*(1/(256*(W+1))+(3/Real.sqrt (X : ℝ))*
    (Real.sqrt (X : ℝ)/(768*(W+1)))) ≤ 1/128
  have he : 1/(256*(W+1))+(3/Real.sqrt (X : ℝ))*
      (Real.sqrt (X : ℝ)/(768*(W+1))) = 1/(128*(W+1)) := by
    field_simp [hd.ne',hs.ne'] <;> ring
  rw [he,← mul_div_assoc,mul_one]
  apply (div_le_iff₀ (show 0 < 128*(W+1) by positivity)).mpr
  linarith only [hw]

/-- Every residual obligation is on the contour or numerical input.
The upper count is already sound by construction. -/
structure Precision (hS : ZeroKernelSummable) (hRH : PrincipalStripRH)
    (X Y : ℕ) : Prop where
  radius : ∀ i ∈ P.layout.cells, ∀ t : ℝ,
    P.layout.Contains i t → |t-P.layout.center i| ≤ P.locationTolerance hS hRH X
  kernel : ∀ n : ℕ, X < n → n ≤ Y+2 → ∀ i ∈ P.layout.cells,
    |P.kernelValue n i-normalizedKernel M n (P.layout.center i)| ≤
      P.kernelTolerance hS hRH
  omitted : P.upper-P.mass hS hRH ≤ Real.sqrt (X : ℝ)/128
  correction : ∀ n : ℕ, X < n → n ≤ Y+2 →
    |P.correctionValue n-readoutScale n*AttackOnTPC.WeilKernel.correction n| ≤ 1/128
  rounding : ∀ n : ℕ, X < n → n ≤ Y+2 →
    |P.output n-(P.correctionValue n-(P.toPacket hS hRH).approximateSum n)| ≤ 1/128

theorem CONTOUR_PRECISION_TO_CLUSTER_PRECISION
    (hS : ZeroKernelSummable) (hRH : PrincipalStripRH)
    (X Y : ℕ) (hX : 1 ≤ X) (h : P.Precision hS hRH X Y) :
    (P.toPacket hS hRH).ClusterPrecision X Y P.upper
      (P.locationTolerance hS hRH X) (P.kernelTolerance hS hRH) := by
  have hw := P.mass_nonneg hS hRH
  have hd : 0 < P.mass hS hRH+1 := by linarith
  refine {upper := P.upper_sound hS, loc_nonneg := ?_, ker_nonneg := ?_,
    radius := h.radius, kernel := h.kernel, retained := P.retained_budget hS hRH X hX,
    omitted := h.omitted, correction := h.correction, rounding := h.rounding}
  · unfold locationTolerance
    positivity
  · unfold kernelTolerance
    positivity

end ContourClusterData

/-- Contour enclosure, aggregate cells, and certified numerical
precision give exact finite arithmetic sets. No twin existence or
density conclusion follows without a separate window margin. -/
theorem CONTOUR_CLUSTER_PACKET_TO_EXACT_WINDOW_SETS
    (hS : ZeroKernelSummable) (hW : WeilBandFormula)
    (hRH : PrincipalStripRH) (C : ℝ) (hC : 0 ≤ C)
    (hCount : ExplicitZeroCountBound C)
    (a X Y : ℕ) (ha : 0 < a) (hScale : 9216*C ≤ (a : ℝ))
    (haX : a ≤ X) (hX : 5 ≤ X) (hXY : X < Y) (hY : Y ≤ 2*X)
    (P : ContourClusterData (localThreeHalvesHeight a Y))
    (h : P.Precision hS hRH X Y) :
    numericalPrimeSet P.output X Y = literalPrimeSet X Y ∧
      numericalTwinSet P.output X Y = literalTwinSet X Y :=
  CLUSTER_PACKET_TO_EXACT_WINDOW_SETS hS hW hRH C hC hCount
    a X Y ha hScale haX hX hXY hY (P.toPacket hS hRH) P.upper
    (P.locationTolerance hS hRH X) (P.kernelTolerance hS hRH)
    (P.CONTOUR_PRECISION_TO_CLUSTER_PRECISION hS hRH X Y (by omega) h)

end MasterPackage.WeilContourClusterPacketV47
