import MasterPackage.WeilContourQuadratureV45_uncompiled

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped BigOperators

namespace MasterPackage.WeilArgumentCountIntegralityV46

open WeilContourCountV44
open WeilHardySignChangesV45
open WeilContourQuadratureV45
open WeilFiniteKernelStabilityV42
open WeilCertifiedTailV40
open WeilQuantitativeHeightV41
open LanglandsAssembly.AHVRPNTSharpCutoff

/-!
SOURCE ONLY — UNCOMPILED.

The argument-principle sum is integer-valued. Once finite support of
the enclosed analytic divisor is certified, its contour count is
exactly a natural number, not merely a real approximation.

A strict numerical upper bound below N+1 then forces the total enclosed
zero count to be at most N. Together with N disjoint Hardy sign changes,
this saturates the count and proves every enclosed zero is among the
certified critical-line ordinates. The finite-support and argument
principle premises are explicit; no RH or simple-zero assumption is
smuggled into the source.
-/

/-- Compactness and isolated zeros are represented by finite support of
    the exact divisor on the closed rectangle. -/
structure FiniteArgumentPrincipleCertificate (H : ℕ) where
  rectangle : CountRectangle
  coverage : rectangle.CoversWindow H
  argument_principle : rectangle.ArgumentPrinciple
  divisor_support_finite :
    {z : ℂ | rectangle.regionOrderWeight z ≠ 0}.Finite

namespace FiniteArgumentPrincipleCertificate

variable {H : ℕ} (C : FiniteArgumentPrincipleCertificate H)

def divisorSupport : Finset ℂ :=
  C.divisor_support_finite.toFinset

def enclosedZeroCount : ℕ :=
  ∑ z ∈ C.divisorSupport, analyticOrderNatAt principalXi z

theorem regionOrderWeight_eq_order_on_support
    (z : ℂ) (hz : z ∈ C.divisorSupport) :
    C.rectangle.regionOrderWeight z =
      (analyticOrderNatAt principalXi z : ℝ) := by
  have hmem : C.rectangle.regionOrderWeight z ≠ 0 :=
    Set.Finite.mem_toFinset.mp hz
  unfold CountRectangle.regionOrderWeight
  by_cases hi : C.rectangle.Inside z
  · simp [hi]
  · simp [hi] at hmem

theorem regionOrderWeight_eq_zero_off_support
    (z : ℂ) (hz : z ∉ C.divisorSupport) :
    C.rectangle.regionOrderWeight z = 0 := by
  by_contra hn
  apply hz
  exact Set.Finite.mem_toFinset.mpr hn

/-- The classical contour count is an exact integer once the actual divisor
    support in the rectangle is finite. -/
theorem ARGUMENT_COUNT_EQ_NAT :
    C.rectangle.argumentCount = (C.enclosedZeroCount : ℝ) := by
  classical
  have hsum := C.argument_principle.count_identity.tsum_eq
  have hfinite :
      (∑' z : ℂ, C.rectangle.regionOrderWeight z) =
        ∑ z ∈ C.divisorSupport, C.rectangle.regionOrderWeight z := by
    apply tsum_eq_sum
    intro z hz
    exact C.regionOrderWeight_eq_zero_off_support z
      (by
        intro hmem
        exact hz (Set.Finite.mem_toFinset.mpr hmem))
  rw [hfinite] at hsum
  unfold enclosedZeroCount
  rw [← hsum]
  congr 1
  apply Finset.sum_congr rfl
  intro z hz
  exact C.regionOrderWeight_eq_order_on_support z hz

/-- The numerical contour upper endpoint is an upper bound on the exact
    natural divisor count. -/
theorem ENCLOSED_ZERO_COUNT_LE_UPPER
    (Q : RectangleQuadrature C.rectangle) :
    (C.enclosedZeroCount : ℝ) ≤ Q.countRadius+Q.approximateCount := by
  have harg := Q.RECTANGLE_ARGUMENT_COUNT_ERROR
  have hupper : C.rectangle.argumentCount ≤ Q.approximateCount+Q.countRadius := by
    have h := (neg_le_abs (Q.approximateCount-C.rectangle.argumentCount)).trans harg
    linarith
  rw [C.ARGUMENT_COUNT_EQ_NAT]
  exact hupper

/-- A real upper enclosure below N+1 forces the integer divisor count
    to be at most N. -/
theorem ENCLOSED_ZERO_COUNT_SATURATES
    (Q : RectangleQuadrature C.rectangle) (N : ℕ)
    (hgap : Q.approximateCount+Q.countRadius < (N : ℝ)+1) :
    C.enclosedZeroCount ≤ N := by
  have h := C.ENCLOSED_ZERO_COUNT_LE_UPPER Q
  have hlt : (C.enclosedZeroCount : ℝ) < (N : ℝ)+1 := h.trans_lt hgap
  exact_mod_cast (by exact_mod_cast hlt : C.enclosedZeroCount < N+1)

/-- The Hardy sign changes are a lower bound for the actual critical
    divisor count, which is itself bounded by the total rectangle count. -/
theorem SIGN_CHANGES_LE_ENCLOSED_COUNT
    (hS : ZeroKernelSummable) (D : HardyLineInterface)
    (P : HardySignChangePacket H D.hardyZ)
    (hH : P.count ≤ H) :
    P.count ≤ C.enclosedZeroCount := by
  have hLower := P.SIGN_CHANGES_LE_ACTUAL_ZERO_COUNT hS D.continuous
    D.zero_to_multiplicity
  have hCrit := CRITICAL_COUNT_LE_RECTANGULAR_ARGUMENT_COUNT hS H
    C.rectangle C.coverage C.argument_principle
  rw [ACTUAL_ZERO_COUNT_IS_INTEGER hS H,C.ARGUMENT_COUNT_EQ_NAT] at hCrit
  exact Nat.le_trans hLower (by exact_mod_cast hCrit)

/-- The contour and Hardy lower counts agree exactly when the contour
    upper endpoint is below the next integer. -/
theorem SIGN_CHANGES_EQ_ENCLOSED_COUNT
    (hS : ZeroKernelSummable) (D : HardyLineInterface)
    (P : HardySignChangePacket H D.hardyZ)
    (hH : P.count ≤ H)
    (Q : RectangleQuadrature C.rectangle)
    (hgap : Q.approximateCount+Q.countRadius < (P.count : ℝ)+1) :
    C.enclosedZeroCount = P.count := by
  have hlo := C.SIGN_CHANGES_LE_ENCLOSED_COUNT hS D P hH
  have hhi := C.ENCLOSED_ZERO_COUNT_SATURATES Q P.count hgap
  exact Nat.le_antisymm hhi hlo

/-- The count saturation gives a fully complete critical-line table even
    when contour and local endpoint data are independent. -/
theorem NUMERICAL_CONTOUR_AND_HARDY_SIGNS_GIVE_COMPLETE_WINDOW
    (hS : ZeroKernelSummable) (M : ℕ) (D : HardyLineInterface)
    (P : HardySignChangePacket (M+1) D.hardyZ)
    (C : FiniteArgumentPrincipleCertificate (M+1))
    (Q : RectangleQuadrature C.rectangle)
    (hgap : Q.approximateCount+Q.countRadius < (P.count : ℝ)+1) :
    CompleteZeroWindow M (P.rootValues D.continuous) := by
  have hH : P.count ≤ M+1 := by
    exact le_of_lt (by omega : P.count < M+2)
  have heq := C.SIGN_CHANGES_EQ_ENCLOSED_COUNT hS D P hH Q hgap
  have hcrit := P.SIGN_CHANGES_LE_ACTUAL_ZERO_COUNT hS D.continuous
    D.zero_to_multiplicity
  have hcount : actualZeroCountNat hS (M+1) = P.count := by
    have hle : actualZeroCountNat hS (M+1) ≤ C.enclosedZeroCount := by
      have hh := CRITICAL_COUNT_LE_RECTANGULAR_ARGUMENT_COUNT hS (M+1)
        C.rectangle C.coverage C.argument_principle
      rw [ACTUAL_ZERO_COUNT_IS_INTEGER hS (M+1),C.ARGUMENT_COUNT_EQ_NAT] at hh
      exact_mod_cast hh
    exact Nat.le_antisymm (hle.trans_eq heq) hcrit
  have hupper : boundedZeroCount (M+1) ≤ (P.count : ℝ) := by
    rw [ACTUAL_ZERO_COUNT_IS_INTEGER hS (M+1),hcount]
  have hsumlower :
      (P.count : ℝ) ≤
        (∑ t ∈ P.rootValues D.continuous,
          (multiplicity principal t : ℝ)) := by
    have hsub := P.rootValues_subset_actual hS D.continuous
      D.zero_to_multiplicity
    have hl := P.SIGN_CHANGES_LE_ACTUAL_ZERO_COUNT hS D.continuous
      D.zero_to_multiplicity
    have hlocal :
        (∑ t ∈ P.rootValues D.continuous, (1 : ℕ)) ≤
          ∑ t ∈ P.rootValues D.continuous, multiplicity principal t :=
      Finset.sum_le_sum (fun t ht =>
        Nat.one_le_iff_ne_zero.mpr
          ((mem_actualZeroWindow_iff hS (M+1) t).mp (hsub ht)).2)
    have hcard : (∑ t ∈ P.rootValues D.continuous, (1 : ℕ)) = P.count := by
      rw [Finset.sum_const,Finset.card_range,P.rootValues_card D.continuous]
    exact_mod_cast (hcard ▸ hlocal)
  apply COMPLETE_WINDOW_OF_COUNT_UPPER hS M
    (P.rootValues D.continuous)
  · intro t ht
    rcases Finset.mem_image.mp ht with ⟨i,hi,rfl⟩
    have hr := P.rootAt_mem D.continuous i (Finset.mem_range.mp hi)
    have hh := P.inside i (Finset.mem_range.mp hi)
    exact abs_le.mpr ⟨hr.1.1.trans hh.1,hr.1.2.trans hh.2⟩
  · exact (P.count : ℝ)
  · exact hupper
  · linarith

end FiniteArgumentPrincipleCertificate

end MasterPackage.WeilArgumentCountIntegralityV46

#print axioms MasterPackage.WeilArgumentCountIntegralityV46.FiniteArgumentPrincipleCertificate.ARGUMENT_COUNT_EQ_NAT
#print axioms MasterPackage.WeilArgumentCountIntegralityV46.FiniteArgumentPrincipleCertificate.ENCLOSED_ZERO_COUNT_SATURATES
#print axioms MasterPackage.WeilArgumentCountIntegralityV46.FiniteArgumentPrincipleCertificate.SIGN_CHANGES_EQ_ENCLOSED_COUNT
#print axioms MasterPackage.WeilArgumentCountIntegralityV46.FiniteArgumentPrincipleCertificate.NUMERICAL_CONTOUR_AND_HARDY_SIGNS_GIVE_COMPLETE_WINDOW
