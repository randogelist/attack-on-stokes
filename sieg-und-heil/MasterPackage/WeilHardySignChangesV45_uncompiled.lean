import MasterPackage.WeilClusterSaturationV44_uncompiled
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace MasterPackage.WeilHardySignChangesV45

open WeilContourCountV44
open WeilClusterSaturationV44
open WeilFiniteKernelStabilityV42
open WeilCertifiedTailV40
open WeilQuantitativeHeightV41
open LanglandsAssembly.AHVRPNTSharpCutoff

/-!
SOURCE ONLY — UNCOMPILED.

A finite Hardy-line sign-change certificate yields distinct actual
critical-line zero ordinates by the intermediate value theorem.
The Hardy-Z continuity and its exact zero-to-completed-Xi multiplicity
correspondence are explicit interface obligations. No simplicity of
zeros is used.

A rectangular argument-principle upper count can then saturate these
lower counts, proving completeness of the proposed ordinate table.
The numerical endpoint enclosures and contour count are inputs here;
their construction is a separate analytic/numerical obligation.
-/

/-- The analytic bridge between the real Hardy function and the critical
    line divisor of the completed principal function. -/
structure HardyLineInterface where
  hardyZ : ℝ → ℝ
  continuous : Continuous hardyZ
  zero_to_multiplicity :
    ∀ t : ℝ, hardyZ t = 0 → multiplicity principal t ≠ 0

/-- Each endpoint value is represented by a numerical center and a
    certified absolute error radius. -/
structure HardySignChangePacket (H : ℕ) (Z : ℝ → ℝ) where
  count : ℕ
  left : ℕ → ℝ
  right : ℕ → ℝ
  leftApprox : ℕ → ℝ
  rightApprox : ℕ → ℝ
  leftRadius : ℕ → ℝ
  rightRadius : ℕ → ℝ
  left_error : ∀ i, i < count →
    |leftApprox i-Z (left i)| ≤ leftRadius i
  right_error : ∀ i, i < count →
    |rightApprox i-Z (right i)| ≤ rightRadius i
  left_positive : ∀ i, i < count, leftRadius i < leftApprox i
  right_negative : ∀ i, i < count, rightApprox i < -rightRadius i
  ordered : ∀ i, i < count → left i < right i
  separated : ∀ i j, i < j → j < count → right i < left j
  inside : ∀ i, i < count →
    -((H : ℝ)) ≤ left i ∧ right i ≤ (H : ℝ)

namespace HardySignChangePacket

variable {H : ℕ} {Z : ℝ → ℝ} (P : HardySignChangePacket H Z)

theorem true_left_positive (i : ℕ) (hi : i < P.count) :
    0 < Z (P.left i) := by
  have he := abs_le.mp (P.left_error i hi)
  have hr := P.left_positive i hi
  linarith

theorem true_right_negative (i : ℕ) (hi : i < P.count) :
    Z (P.right i) < 0 := by
  have he := abs_le.mp (P.right_error i hi)
  have hr := P.right_negative i hi
  linarith

theorem exists_root (hZ : Continuous Z) (i : ℕ) (hi : i < P.count) :
    ∃ t, t ∈ Icc (P.left i) (P.right i) ∧ Z t = 0 := by
  have hab := (P.ordered i hi).le
  have htarget : 0 ∈ Icc (Z (P.right i)) (Z (P.left i)) :=
    ⟨(P.true_right_negative i hi).le,(P.true_left_positive i hi).le⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hab
    (hZ.continuousOn) htarget
  exact ⟨t,ht,he⟩

noncomputable def rootAt (hZ : Continuous Z) (i : ℕ) : ℝ :=
  if hi : i < P.count then Classical.choose (P.exists_root hZ i hi) else 0

theorem rootAt_mem (hZ : Continuous Z) (i : ℕ) (hi : i < P.count) :
    rootAt P hZ i ∈ Icc (P.left i) (P.right i) ∧
      Z (rootAt P hZ i) = 0 := by
  unfold rootAt
  rw [dif_pos hi]
  exact Classical.choose_spec (P.exists_root hZ i hi)

theorem rootAt_injective (hZ : Continuous Z) :
    Set.InjOn (rootAt P hZ) (Set.Iio P.count) := by
  intro i hi j hj hij
  have hii : i < P.count := hi
  have hjj : j < P.count := hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have ri := (P.rootAt_mem hZ i hii).1.2
    have lj := (P.rootAt_mem hZ j hjj).1.1
    have hs := P.separated i j hlt hjj
    linarith
  · have rj := (P.rootAt_mem hZ j hjj).1.2
    have li := (P.rootAt_mem hZ i hii).1.1
    have hs := P.separated j i hgt hii
    linarith

def rootValues (hZ : Continuous Z) : Finset ℝ :=
  (Finset.range P.count).image (P.rootAt hZ)

theorem rootValues_card (hZ : Continuous Z) :
    (P.rootValues hZ).card = P.count := by
  unfold rootValues
  rw [Finset.card_image_of_injective]
  · simp
  · intro i hi j hj hij
    exact P.rootAt_injective hZ hi hj hij

theorem rootValues_subset_actual (hS : ZeroKernelSummable)
    (hZ : Continuous Z)
    (hz : ∀ t, Z t = 0 → multiplicity principal t ≠ 0) :
    P.rootValues hZ ⊆ actualZeroWindow hS H := by
  intro t ht
  rcases Finset.mem_image.mp ht with ⟨i,hi,rfl⟩
  have hi' : i < P.count := Finset.mem_range.mp hi
  have hr := P.rootAt_mem hZ i hi'
  have hin := P.inside i hi'
  have hroot : |P.rootAt hZ i| ≤ (H : ℝ) := by
    exact abs_le.mpr ⟨hr.1.1.trans (hin.1),hr.1.2.trans hin.2⟩
  exact (mem_actualZeroWindow_iff hS H _).2
    ⟨hroot,hz _ hr.2⟩

/-- The sign-change count gives a lower bound for the actual critical-line
    multiplicity count, including all multiplicities without assuming simple
    zeros. -/
theorem SIGN_CHANGES_LE_ACTUAL_ZERO_COUNT
    (hS : ZeroKernelSummable) (hZ : Continuous Z)
    (hz : ∀ t, Z t = 0 → multiplicity principal t ≠ 0) :
    P.count ≤ actualZeroCountNat hS H := by
  have hsub := P.rootValues_subset_actual hS hZ hz
  have hlocal :
      (∑ t ∈ P.rootValues hZ, (1 : ℕ)) ≤
        ∑ t ∈ P.rootValues hZ, multiplicity principal t := by
    apply Finset.sum_le_sum
    intro t ht
    have hroot := (mem_actualZeroWindow_iff hS H t).mp
      (hsub ht)
    exact Nat.one_le_iff_ne_zero.mpr hroot.2
  have hglobal :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun t ht _ => Nat.zero_le (multiplicity principal t))
  have hcard :
      (∑ t ∈ P.rootValues hZ, (1 : ℕ)) = P.count := by
    rw [Finset.sum_const,Finset.card_range,P.rootValues_card hZ]
  unfold actualZeroCountNat
  have hle := hlocal.trans hglobal
  omega

end HardySignChangePacket

/-- Numeric sign certificates for the endpoints of every interval imply
    a lower bound for the actual zero count. -/
theorem CERTIFIED_HARDY_SIGN_CHANGES_LOWER_BOUND
    (hS : ZeroKernelSummable) (H : ℕ) (D : HardyLineInterface)
    (P : HardySignChangePacket H D.hardyZ) :
    P.count ≤ actualZeroCountNat hS H :=
  P.SIGN_CHANGES_LE_ACTUAL_ZERO_COUNT hS D.continuous D.zero_to_multiplicity

/-- A contour upper count within less than one of the local lower count
    forces the proposed zero table to be complete. -/
theorem SIGN_CONTOUR_SATURATION_COMPLETE
    (hS : ZeroKernelSummable) (M : ℕ) (D : HardyLineInterface)
    (P : HardySignChangePacket (M+1) D.hardyZ)
    (C : RectangularCountCertificate (M+1))
    (hcount : C.upper < (P.count : ℝ)+1) :
    CompleteZeroWindow M (P.rootValues D.continuous) := by
  have hLowerNat := CERTIFIED_HARDY_SIGN_CHANGES_LOWER_BOUND hS (M+1) D P
  have hLowerReal :
      (P.count : ℝ) ≤ boundedZeroCount (M+1) := by
    rw [ACTUAL_ZERO_COUNT_IS_INTEGER hS (M+1)]
    exact_mod_cast hLowerNat
  have hUpper := C.BOUNDED_ZERO_COUNT_UPPER hS
  have hgap : C.upper <
      (∑ t ∈ P.rootValues D.continuous,
        (multiplicity principal t : ℝ))+1 := by
    have hsum : (P.count : ℝ) ≤
        ∑ t ∈ P.rootValues D.continuous,
          (multiplicity principal t : ℝ) := by
      have h := P.SIGN_CHANGES_LE_ACTUAL_ZERO_COUNT hS D.continuous
        D.zero_to_multiplicity
      have hsubset := P.rootValues_subset_actual hS D.continuous
        D.zero_to_multiplicity
      have hlocal :
          (∑ t ∈ P.rootValues D.continuous, (1 : ℕ)) ≤
            ∑ t ∈ P.rootValues D.continuous, multiplicity principal t :=
        Finset.sum_le_sum (fun t ht =>
          Nat.one_le_iff_ne_zero.mpr
            ((mem_actualZeroWindow_iff hS (M+1) t).mp (hsubset ht)).2)
      have hcard : (∑ t ∈ P.rootValues D.continuous, (1 : ℕ)) = P.count := by
        rw [Finset.sum_const,Finset.card_range,P.rootValues_card D.continuous]
      exact_mod_cast (hcard ▸ hlocal)
    linarith
  apply COMPLETE_WINDOW_OF_COUNT_UPPER hS M
    (P.rootValues D.continuous)
  · intro t ht
    rcases Finset.mem_image.mp ht with ⟨i,hi,rfl⟩
    have hr := P.rootAt_mem D.continuous i (Finset.mem_range.mp hi)
    have hh := P.inside i (Finset.mem_range.mp hi)
    exact abs_le.mpr ⟨hr.1.1.trans hh.1,hr.1.2.trans hh.2⟩
  · exact C.upper
  · exact hUpper
  · exact hgap

/-- The count saturation also proves that every certified local interval
    contains exactly one critical-line ordinate counted with multiplicity
    only when its local lower count is independently exactly one. -/
theorem SIGN_CHANGE_TABLE_EXACT_UNDER_INTEGER_GAP
    (hS : ZeroKernelSummable) (M : ℕ) (D : HardyLineInterface)
    (P : HardySignChangePacket (M+1) D.hardyZ)
    (C : RectangularCountCertificate (M+1))
    (hcount : C.upper < (P.count : ℝ)+1) :
    CompleteZeroWindow M (P.rootValues D.continuous) :=
  SIGN_CONTOUR_SATURATION_COMPLETE hS M D P C hcount

end MasterPackage.WeilHardySignChangesV45

#print axioms MasterPackage.WeilHardySignChangesV45.HardySignChangePacket.exists_root
#print axioms MasterPackage.WeilHardySignChangesV45.HardySignChangePacket.rootAt_injective
#print axioms MasterPackage.WeilHardySignChangesV45.HardySignChangePacket.SIGN_CHANGES_LE_ACTUAL_ZERO_COUNT
#print axioms MasterPackage.WeilHardySignChangesV45.SIGN_CONTOUR_SATURATION_COMPLETE
