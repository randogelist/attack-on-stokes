import MasterPackage.WeilArchimedeanQuadratureV43_uncompiled
import Mathlib.Order.Filter.Cofinite

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology Interval

namespace MasterPackage.WeilContourCountV44

open LanglandsAssembly.AHVRPNTSharpCutoff
open AttackOnTPC.UniversalShiftedEdge
open AttackOnTPC.WeilKernel
open WeilCertifiedTailV40
open WeilQuantitativeHeightV41
open WeilFiniteKernelStabilityV42

attribute [local instance] Classical.propDecidable

/-!
SOURCE ONLY — UNCOMPILED.

Count the actual multiplicity function of the completed principal
L-function. First construct its finite critical-line window from the
existing summable resolvent. Then compare its integer mass with an
argument-principle contour count for the SAME completed function.

The classical analytic argument principle, with nonvanishing on the
boundary, remains an explicit receiver premise. Its numerical contour
enclosure is also explicit. Neither a count oracle nor a proof of RH
is asserted. An upper count alone suffices: off-line zeros cannot
produce an unsound certificate.
-/

theorem boundedWeight_ge_one_of_nonzero
    (H : ℕ) (t : ℝ) (h : boundedZeroWeight H t ≠ 0) :
    1 ≤ boundedZeroWeight H t := by
  unfold boundedZeroWeight at h ⊢
  split_ifs at h ⊢ with ht
  · have hm : multiplicity principal t ≠ 0 := by
      intro he
      exact h (by simp [he])
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hm)
  · exact (h rfl).elim

/-- Summability and the integer gap exclude infinitely many nonzero
    multiplicities in a bounded window. -/
theorem boundedZeroSupport_finite (hS : ZeroKernelSummable) (H : ℕ) :
    {t : ℝ | boundedZeroWeight H t ≠ 0}.Finite := by
  have ht := (boundedZeroWeight_summable hS H).tendsto_cofinite_zero
  have he : ∀ᶠ t : ℝ in cofinite, boundedZeroWeight H t < 1 :=
    (tendsto_order.1 ht).2 1 zero_lt_one
  apply Filter.eventually_cofinite.mp
  filter_upwards [he] with t ht'
  by_contra hn
  exact (not_lt_of_ge (boundedWeight_ge_one_of_nonzero H t hn)) ht'

/-- The actual, not algorithmically enumerated, closed zero window. -/
def actualZeroWindow (hS : ZeroKernelSummable) (H : ℕ) : Finset ℝ :=
  (boundedZeroSupport_finite hS H).toFinset

theorem mem_actualZeroWindow_iff
    (hS : ZeroKernelSummable) (H : ℕ) (t : ℝ) :
    t ∈ actualZeroWindow hS H ↔
      |t| ≤ (H : ℝ) ∧ multiplicity principal t ≠ 0 := by
  classical
  unfold actualZeroWindow
  rw [Set.Finite.mem_toFinset]
  change boundedZeroWeight H t ≠ 0 ↔ _
  by_cases ht : |t| ≤ (H : ℝ)
  · simp [boundedZeroWeight,ht]
  · simp [boundedZeroWeight,ht]

def actualZeroCountNat (hS : ZeroKernelSummable) (H : ℕ) : ℕ :=
  ∑ t ∈ actualZeroWindow hS H, multiplicity principal t

theorem ACTUAL_ZERO_COUNT_IS_INTEGER
    (hS : ZeroKernelSummable) (H : ℕ) :
    boundedZeroCount H = (actualZeroCountNat hS H : ℝ) := by
  classical
  unfold boundedZeroCount actualZeroCountNat
  rw [tsum_eq_sum (s := actualZeroWindow hS H)]
  · push_cast
    apply Finset.sum_congr rfl
    intro t ht
    simp [boundedZeroWeight,(mem_actualZeroWindow_iff hS H t).mp ht |>.1]
  · intro t ht
    by_contra hn
    exact ht ((by
      unfold actualZeroWindow
      exact Set.Finite.mem_toFinset.mpr hn) : t ∈ actualZeroWindow hS H)

theorem ACTUAL_WINDOW_COMPLETE
    (hS : ZeroKernelSummable) (M : ℕ) :
    CompleteZeroWindow M (actualZeroWindow hS (M+1)) := by
  intro t ht hm
  apply (mem_actualZeroWindow_iff hS (M+1) t).mpr
  exact ⟨by push_cast; linarith,hm⟩

/-- A finite proposed table can be accepted by mass saturation rather
    than by assuming its completeness. -/
theorem COMPLETE_WINDOW_OF_COUNT_UPPER
    (hS : ZeroKernelSummable) (M : ℕ) (S : Finset ℝ)
    (hinside : ∀ t ∈ S, |t| ≤ (M : ℝ)+1)
    (U : ℝ) (hU : boundedZeroCount (M+1) ≤ U)
    (hgap : U < (∑ t ∈ S, (multiplicity principal t : ℝ))+1) :
    CompleteZeroWindow M S := by
  classical
  intro t ht hm
  by_contra hnot
  have hsum : (∑ u ∈ insert t S, (multiplicity principal u : ℝ)) ≤
      boundedZeroCount (M+1) := by
    have he : (∑ u ∈ insert t S, (multiplicity principal u : ℝ)) =
        ∑ u ∈ insert t S, boundedZeroWeight (M+1) u := by
      apply Finset.sum_congr rfl
      intro u hu
      have h : |u| ≤ (M : ℝ)+1 := by
        rcases Finset.mem_insert.mp hu with rfl|hs
        · exact ht.le
        · exact hinside u hs
      simp [boundedZeroWeight,show |u|≤((M+1 : ℕ) : ℝ) by
        simpa only [Nat.cast_add,Nat.cast_one] using h]
    rw [he]
    exact (boundedZeroWeight_summable hS (M+1)).sum_le_tsum _
      (fun u _ => boundedZeroWeight_nonneg _ u)
  rw [Finset.sum_insert hnot] at hsum
  have h1 : (1 : ℝ)≤multiplicity principal t := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hm)
  linarith only [hsum,h1,hU,hgap]

/-! Literal rectangular argument-principle receiving interface. -/

def principalXi : ℂ → ℂ := completion principal

theorem principalXi_differentiable : Differentiable ℂ principalXi :=
  completion_differentiable principal

structure CountRectangle where
  left : ℝ
  right : ℝ
  bottom : ℝ
  top : ℝ

namespace CountRectangle

def Inside (R : CountRectangle) (z : ℂ) : Prop :=
  R.left < z.re ∧ z.re < R.right ∧ R.bottom < z.im ∧ z.im < R.top

def CoversWindow (R : CountRectangle) (H : ℕ) : Prop :=
  R.left < 1/2 ∧ 1/2 < R.right ∧ R.bottom < -(H : ℝ) ∧ (H : ℝ)<R.top

def lowerLeft (R : CountRectangle) : ℂ := ⟨R.left,R.bottom⟩
def lowerRight (R : CountRectangle) : ℂ := ⟨R.right,R.bottom⟩
def upperRight (R : CountRectangle) : ℂ := ⟨R.right,R.top⟩
def upperLeft (R : CountRectangle) : ℂ := ⟨R.left,R.top⟩

def segment (a b : ℂ) (u : ℝ) : ℂ := a+(u : ℂ)*(b-a)

def segmentLogDerivIntegral (a b : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..1,
    (deriv principalXi (segment a b u)/principalXi (segment a b u))*(b-a)

/-- Counterclockwise traversal: bottom, right, top, left. -/
def contourIntegral (R : CountRectangle) : ℂ :=
  segmentLogDerivIntegral R.lowerLeft R.lowerRight+
  segmentLogDerivIntegral R.lowerRight R.upperRight+
  segmentLogDerivIntegral R.upperRight R.upperLeft+
  segmentLogDerivIntegral R.upperLeft R.lowerLeft

def argumentCount (R : CountRectangle) : ℝ :=
  (R.contourIntegral/((2 : ℂ)*(Real.pi : ℂ)*Complex.I)).re

def BoundaryNonzero (R : CountRectangle) : Prop :=
  ∀ u ∈ Set.Icc (0 : ℝ) 1,
    principalXi (segment R.lowerLeft R.lowerRight u) ≠ 0 ∧
    principalXi (segment R.lowerRight R.upperRight u) ≠ 0 ∧
    principalXi (segment R.upperRight R.upperLeft u) ≠ 0 ∧
    principalXi (segment R.upperLeft R.lowerLeft u) ≠ 0

def regionOrderWeight (R : CountRectangle) (z : ℂ) : ℝ :=
  if R.Inside z then (analyticOrderNatAt principalXi z : ℝ) else 0

/-- Classical argument principle for this exact contour and Xi.
    HasSum, not merely an equality of totalized tsums, is required. -/
structure ArgumentPrinciple (R : CountRectangle) : Prop where
  horizontal : R.left < R.right
  vertical : R.bottom < R.top
  boundary_nonzero : R.BoundaryNonzero
  count_identity : HasSum R.regionOrderWeight R.argumentCount

theorem regionOrderWeight_nonneg (R : CountRectangle) (z : ℂ) :
    0 ≤ R.regionOrderWeight z := by
  unfold regionOrderWeight
  split_ifs <;> positivity

theorem criticalPoint_inside_of_covers (R : CountRectangle) (H : ℕ)
    (hR : R.CoversWindow H) (t : ℝ) (ht : |t| ≤ (H : ℝ)) :
    R.Inside (criticalPoint t) := by
  have him : (criticalPoint t).im=t := by simp [criticalPoint]
  have hre : (criticalPoint t).re=(1/2 : ℝ) := by simp [criticalPoint]
  rcases hR with ⟨hl,hr,hb,hu⟩
  have ht' := abs_le.mp ht
  unfold Inside
  rw [hre,him]
  exact ⟨hl,hr,hb.trans_le ht'.1,ht'.2.trans_lt hu⟩

end CountRectangle

theorem criticalPoint_injective : Function.Injective criticalPoint := by
  intro t u he
  have h := congrArg Complex.im he
  simpa [criticalPoint] using h

/-- Actual critical-line count is at most the full complex zero count.
    This inequality does not need RH or an assertion of zero simplicity. -/
theorem CRITICAL_COUNT_LE_RECTANGULAR_ARGUMENT_COUNT
    (hS : ZeroKernelSummable) (H : ℕ) (R : CountRectangle)
    (hR : R.CoversWindow H) (hAP : R.ArgumentPrinciple) :
    boundedZeroCount H ≤ R.argumentCount := by
  classical
  let S := actualZeroWindow hS H
  have he (t : ℝ) (ht : t ∈ S) :
      R.regionOrderWeight (criticalPoint t) = (multiplicity principal t : ℝ) := by
    have ht' := (mem_actualZeroWindow_iff hS H t).mp ht
    rw [CountRectangle.regionOrderWeight,if_pos
      (R.criticalPoint_inside_of_covers H hR t ht'.1)]
    rfl
  calc
    boundedZeroCount H = ∑ t ∈ S, (multiplicity principal t : ℝ) := by
      rw [ACTUAL_ZERO_COUNT_IS_INTEGER hS H]
      simp only [actualZeroCountNat,Nat.cast_sum,S]
    _ = ∑ t ∈ S, R.regionOrderWeight (criticalPoint t) := by
      apply Finset.sum_congr rfl
      intro t ht
      exact (he t ht).symm
    _ = ∑ z ∈ S.image criticalPoint, R.regionOrderWeight z := by
      rw [Finset.sum_image criticalPoint_injective.injOn]
    _ ≤ R.argumentCount := by
      rw [← hAP.count_identity.tsum_eq]
      exact hAP.count_identity.summable.sum_le_tsum _
        (fun z _ => R.regionOrderWeight_nonneg z)

/-- A contour enclosure need only supply an upper bound, not a fully
    resolved integer count. The <1 saturation condition is checked later. -/
structure RectangularCountCertificate (H : ℕ) where
  rectangle : CountRectangle
  coverage : rectangle.CoversWindow H
  argument_principle : rectangle.ArgumentPrinciple
  numericalCount : ℝ
  countRadius : ℝ
  count_error : |numericalCount-rectangle.argumentCount| ≤ countRadius

namespace RectangularCountCertificate

variable {H : ℕ} (C : RectangularCountCertificate H)

def upper : ℝ := C.numericalCount+C.countRadius

theorem BOUNDED_ZERO_COUNT_UPPER (hS : ZeroKernelSummable) :
    boundedZeroCount H ≤ C.upper := by
  have h := (neg_le_abs (C.numericalCount-C.rectangle.argumentCount)).trans
    C.count_error
  have h' := CRITICAL_COUNT_LE_RECTANGULAR_ARGUMENT_COUNT hS H
    C.rectangle C.coverage C.argument_principle
  unfold upper
  linarith only [h,h']

end RectangularCountCertificate

theorem CONTOUR_CERTIFICATE_SUPPLIES_COMPLETE_WINDOW
    (hS : ZeroKernelSummable) (M : ℕ) (S : Finset ℝ)
    (hinside : ∀ t ∈ S, |t| ≤ (M : ℝ)+1)
    (C : RectangularCountCertificate (M+1))
    (hgap : C.upper < (∑ t ∈ S, (multiplicity principal t : ℝ))+1) :
    CompleteZeroWindow M S :=
  COMPLETE_WINDOW_OF_COUNT_UPPER hS M S hinside C.upper
    (C.BOUNDED_ZERO_COUNT_UPPER hS) hgap

end MasterPackage.WeilContourCountV44

#print axioms MasterPackage.WeilContourCountV44.ACTUAL_ZERO_COUNT_IS_INTEGER
#print axioms MasterPackage.WeilContourCountV44.ACTUAL_WINDOW_COMPLETE
#print axioms MasterPackage.WeilContourCountV44.COMPLETE_WINDOW_OF_COUNT_UPPER
#print axioms MasterPackage.WeilContourCountV44.CRITICAL_COUNT_LE_RECTANGULAR_ARGUMENT_COUNT
#print axioms MasterPackage.WeilContourCountV44.CONTOUR_CERTIFICATE_SUPPLIES_COMPLETE_WINDOW
