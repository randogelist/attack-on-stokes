import MasterPackage.WeilContourCountV44_uncompiled
import MasterPackage.WeilClusterCountReceiptV46_uncompiled
import LanglandsAssembly.AHVRPNTStandardCompletionBridge

set_option autoImplicit false
noncomputable section

open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace MasterPackage.WeilCellContourReceiptV47

open LanglandsAssembly.AHVRPNTSharpCutoff
open AttackOnTPC.UniversalShiftedEdge
open AttackOnTPC.WeilKernel
open WeilContourCountV44
open WeilQuantitativeHeightV41
open WeilClusterCountReceiptV46

/-! UNCOMPILED. A local rectangular argument-principle count equals
the aggregate critical-line multiplicity in a half-open cell under
principal-strip RH. The rectangle stays inside the open strip.
Boundary nonvanishing handles the included bottom endpoint.
No argument-principle or numerical contour evaluation is constructed. -/

theorem principalXi_factor_of_strip (s : ℂ)
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    principalXi s = (1/2 : ℂ) * s * (s-1) * completedRiemannZeta s := by
  classical
  have h0 : s ≠ 0 := by
    intro h
    subst s
    norm_num at hs0
  have h1 : s ≠ 1 := by
    intro h
    subst s
    norm_num at hs1
  have h1s : 1-s ≠ 0 := by
    intro h
    exact h1 (Eq.symm (sub_eq_zero.mp h))
  unfold principalXi
  simp only [completion, if_pos rfl]
  unfold entireRiemannXi
  rw [completedRiemannZeta_eq]
  field_simp [h0,h1s] <;> ring

/-- The converse direction of the open-strip completion bridge. -/
theorem PRINCIPAL_XI_ZERO_TO_ZETA_ZERO (s : ℂ)
    (hs0 : 0 < s.re) (hs1 : s.re < 1) (hz : principalXi s = 0) :
    riemannZeta s = 0 := by
  have h0 : s ≠ 0 := by
    intro h
    subst s
    norm_num at hs0
  have h1 : s ≠ 1 := by
    intro h
    subst s
    norm_num at hs1
  rw [principalXi_factor_of_strip s hs0 hs1] at hz
  have hfactor : (1/2 : ℂ)*s*(s-1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) h0) (sub_ne_zero.mpr h1)
  have hc : completedRiemannZeta s = 0 :=
    (mul_eq_zero.mp hz).resolve_left hfactor
  rw [riemannZeta_def_of_ne_zero h0, hc, zero_div]

theorem PRINCIPAL_RH_ORDER_SUPPORT (hRH : PrincipalStripRH)
    (s : ℂ) (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (hOrder : analyticOrderNatAt principalXi s ≠ 0) :
    s.re = (1/2 : ℝ) :=
  hRH s hs0 hs1 (PRINCIPAL_XI_ZERO_TO_ZETA_ZERO s hs0 hs1
    (apply_eq_zero_of_analyticOrderNatAt_ne_zero hOrder))

structure CellGeometry (H : ℕ) (L : ClusterLayout) (i : ℕ)
    (R : CountRectangle) : Prop where
  left_pos : 0 < R.left
  left_half : R.left < 1/2
  half_right : 1/2 < R.right
  right_lt_one : R.right < 1
  bottom_eq : R.bottom = L.lower i
  top_eq : R.top = L.upper i
  bottom_in_height : -(H : ℝ) ≤ R.bottom
  top_in_height : R.top ≤ (H : ℝ)

/-- The included endpoint of a half-open cell has zero multiplicity.
It lies on the bottom segment of the actual contour. -/
theorem BOTTOM_MULTIPLICITY_ZERO
    (R : CountRectangle) (hl : R.left < 1/2)
    (hr : 1/2 < R.right) (hAP : R.ArgumentPrinciple) :
    multiplicity principal R.bottom = 0 := by
  let u : ℝ := (1/2-R.left)/(R.right-R.left)
  have hd : 0 < R.right-R.left := by linarith
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hd.le
  have hu1 : u ≤ 1 := by
    dsimp [u]
    exact (div_le_iff₀ hd).mpr (by linarith)
  have hreal : R.left+u*(R.right-R.left) = 1/2 := by
    dsimp [u]
    field_simp [hd.ne'] <;> ring
  have hseg : CountRectangle.segment R.lowerLeft R.lowerRight u =
      criticalPoint R.bottom := by
    apply Complex.ext
    · simpa [CountRectangle.segment, CountRectangle.lowerLeft,
        CountRectangle.lowerRight, criticalPoint, Complex.mul_re] using hreal
    · simp [CountRectangle.segment, CountRectangle.lowerLeft,
        CountRectangle.lowerRight, criticalPoint, Complex.mul_im]
  have hb := (hAP.boundary_nonzero u ⟨hu0,hu1⟩).1
  rw [hseg] at hb
  by_contra hm
  exact hb (apply_eq_zero_of_analyticOrderNatAt_ne_zero
    (show analyticOrderNatAt principalXi (criticalPoint R.bottom) ≠ 0 from hm))

theorem cellZero_inside
    (hS : ZeroKernelSummable) (H : ℕ) (L : ClusterLayout)
    (i : ℕ) (R : CountRectangle) (G : CellGeometry H L i R)
    (hAP : R.ArgumentPrinciple) (t : ℝ)
    (ht : t ∈ L.cellZeros hS H i) :
    R.Inside (criticalPoint t) := by
  obtain ⟨hz,hc⟩ := (L.mem_cellZeros hS H i t).1 ht
  have hm := ((mem_closedZeroSet hS H t).1 hz).2
  have hlo : R.bottom ≤ t := by rw [G.bottom_eq]; exact hc.1
  have hlt : R.bottom < t := by
    rcases lt_or_eq_of_le hlo with h | h
    · exact h
    · have hzero := BOTTOM_MULTIPLICITY_ZERO R G.left_half G.half_right hAP
      exact False.elim (hm (by rw [← h]; exact hzero))
  have htop : t < R.top := by rw [G.top_eq]; exact hc.2
  simpa [CountRectangle.Inside, criticalPoint] using
    (show R.left < (1/2 : ℝ) ∧ (1/2 : ℝ) < R.right ∧
      R.bottom < t ∧ t < R.top from ⟨G.left_half,G.half_right,hlt,htop⟩)

/-- Exact support transport inside one rectangle. All analytic orders
outside the image of the mathematical cell support are zero. -/
theorem regionOrderWeight_zero_outside_cell
    (hS : ZeroKernelSummable) (hRH : PrincipalStripRH)
    (H : ℕ) (L : ClusterLayout) (i : ℕ) (R : CountRectangle)
    (G : CellGeometry H L i R) (z : ℂ)
    (hz : z ∉ (L.cellZeros hS H i).image criticalPoint) :
    R.regionOrderWeight z = 0 := by
  classical
  by_cases hi : R.Inside z
  · rw [CountRectangle.regionOrderWeight, if_pos hi]
    by_contra hn
    have hm : analyticOrderNatAt principalXi z ≠ 0 := by exact_mod_cast hn
    have hl := PRINCIPAL_RH_ORDER_SUPPORT hRH z
      (G.left_pos.trans hi.1) (hi.2.1.trans G.right_lt_one) hm
    have he : criticalPoint z.im = z := by
      apply Complex.ext
      · simpa [criticalPoint] using hl.symm
      · simp [criticalPoint]
    have hmult : multiplicity principal z.im ≠ 0 := by
      change analyticOrderNatAt principalXi (criticalPoint z.im) ≠ 0
      rw [he]
      exact hm
    have hbound : |z.im| ≤ (H : ℝ) := abs_le.mpr
      ⟨G.bottom_in_height.trans hi.2.2.1.le,hi.2.2.2.le.trans G.top_in_height⟩
    have hc : L.Contains i z.im := by
      unfold ClusterLayout.Contains
      exact ⟨by rw [← G.bottom_eq]; exact hi.2.2.1.le,
        by rw [← G.top_eq]; exact hi.2.2.2⟩
    have ht : z.im ∈ L.cellZeros hS H i :=
      (L.mem_cellZeros hS H i z.im).2
        ⟨(mem_closedZeroSet hS H z.im).2 ⟨hbound,hmult⟩,hc⟩
    exact hz (Finset.mem_image.mpr ⟨z.im,ht,he⟩)
  · simp [CountRectangle.regionOrderWeight,hi]

theorem RECTANGULAR_CELL_COUNT_EQ_AGGREGATE
    (hS : ZeroKernelSummable) (hRH : PrincipalStripRH)
    (H : ℕ) (L : ClusterLayout) (i : ℕ) (R : CountRectangle)
    (G : CellGeometry H L i R) (hAP : R.ArgumentPrinciple) :
    R.argumentCount = L.cellMass H i := by
  classical
  let S := L.cellZeros hS H i
  have hout : ∀ z ∉ S.image criticalPoint, R.regionOrderWeight z = 0 :=
    fun z hz => regionOrderWeight_zero_outside_cell hS hRH H L i R G z hz
  calc
    R.argumentCount = ∑' z : ℂ, R.regionOrderWeight z :=
      hAP.count_identity.tsum_eq.symm
    _ = ∑ z ∈ S.image criticalPoint, R.regionOrderWeight z := tsum_eq_sum hout
    _ = ∑ t ∈ S, R.regionOrderWeight (criticalPoint t) := by
      rw [Finset.sum_image criticalPoint_injective.injOn]
    _ = ∑ t ∈ S, (multiplicity principal t : ℝ) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [CountRectangle.regionOrderWeight,if_pos
        (cellZero_inside hS H L i R G hAP t ht)]
      rfl
    _ = L.cellMass H i := (L.CELL_MASS_EQ_FINITE_SUM hS H i).symm

/-- A numerical enclosure of the literal contour count. The radius
must be strictly below a half unit. -/
structure CellContourCertificate (H : ℕ) (L : ClusterLayout) (i : ℕ) where
  rectangle : CountRectangle
  geometry : CellGeometry H L i rectangle
  argument_principle : rectangle.ArgumentPrinciple
  numericalCount : ℝ
  countRadius : ℝ
  count_error : |numericalCount-rectangle.argumentCount| ≤ countRadius
  radius_lt_half : countRadius < 1/2

namespace CellContourCertificate
variable {H : ℕ} {L : ClusterLayout} {i : ℕ}
    (P : CellContourCertificate H L i)

theorem AGGREGATE_HALF_ERROR (hS : ZeroKernelSummable) (hRH : PrincipalStripRH) :
    |P.numericalCount-L.cellMass H i| < 1/2 := by
  rw [← RECTANGULAR_CELL_COUNT_EQ_AGGREGATE hS hRH H L i P.rectangle
    P.geometry P.argument_principle]
  exact P.count_error.trans_lt P.radius_lt_half

end CellContourCertificate

/-- No individual zero enumeration is supplied to the receiver. -/
def contourClusterReceipt (hS : ZeroKernelSummable) (hRH : PrincipalStripRH)
    (H : ℕ) (L : ClusterLayout)
    (P : ∀ i : ℕ, i ∈ L.cells → CellContourCertificate H L i) :
    ClusterCountReceipt H := by
  classical
  refine {layout := L, estimate := fun i => if hi : i ∈ L.cells then
    (P i hi).numericalCount else 0, half_error := ?_}
  intro i hi
  rw [dif_pos hi]
  exact (P i hi).AGGREGATE_HALF_ERROR hS hRH

end MasterPackage.WeilCellContourReceiptV47
