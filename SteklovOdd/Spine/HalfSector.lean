import Spine.HalfMirror
import Spine.HalfTransfer

/-! No boundary condition along a cut is imposed. The half-period
argument covers arbitrary measurable sectors and the full weight. -/

namespace SteklovOdd

open Set MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

theorem mirror_of_halfEstimate {Γ : Set ℝ} (hm : MeasurableSet Γ) (p : TrigPoly)
    {a b t : ℝ} (hab : a < b) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hw : (∫ y in -Real.pi..Real.pi, diskDensity Γ (mirrorArg a b y)) =
      2 * Real.pi * t)
    (hz : (∫ y in -Real.pi..Real.pi,
      diskDensity Γ (mirrorArg a b y) * trigEval p (mirrorArg a b y)) = 0)
    (hest : HalfEstimate (sectorWeight Γ a b) t) :
    (∫ y in -Real.pi..Real.pi,
      diskDensity Γ (mirrorArg a b y) * (trigEval p (mirrorArg a b y)) ^ 2) ≤
      oddCosRecip t * (2 * ∫ x in a..b, angularEnergy p x) := by
  have hc := (analyticOnNhd_trigEval p).continuous
  have hz' := mirror_twice hab (fun x => diskDensity Γ x * trigEval p x)
    (diskDensity_mul_integrable hm hc)
  have he := mirror_twice hab (fun x => diskDensity Γ x * (trigEval p x)^2)
    (diskDensity_mul_integrable hm (hc.pow 2))
  have hz₀ := (mul_eq_zero.mp (hz'.symm.trans hz)).resolve_left two_ne_zero
  have h := halfTrace_bound ht (sectorWeight_half hm hab hw) hest p hab hz₀
  refine he.le.trans ?_
  rw [mul_left_comm (oddCosRecip t)]
  exact mul_le_mul_of_nonneg_left h zero_lt_two.le

theorem mirror_full {Γ : Set ℝ} (hm : MeasurableSet Γ) (p : TrigPoly)
    {a b : ℝ} (hab : a < b)
    (hw : (∫ y in -Real.pi..Real.pi, diskDensity Γ (mirrorArg a b y)) = 2 * Real.pi)
    (hz : (∫ y in -Real.pi..Real.pi,
      diskDensity Γ (mirrorArg a b y) * trigEval p (mirrorArg a b y)) = 0) :
    (∫ y in -Real.pi..Real.pi,
      diskDensity Γ (mirrorArg a b y) * (trigEval p (mirrorArg a b y)) ^ 2) ≤
      2 * ∫ x in a..b, angularEnergy p x := by
  have hw' := hw.trans (mul_one (2 * Real.pi)).symm
  have h := mirror_of_halfEstimate hm p hab ⟨zero_lt_one, le_rfl⟩ hw' hz
    (halfEstimate_full (sectorWeight_half hm hab hw'))
  simpa only [oddCosRecip_one, one_mul] using h

/-- Only fractions strictly between zero and one are needed here. -/
theorem mirrorInequality_of_halfEstimate {Γ : Set ℝ} (hm : MeasurableSet Γ)
    (h : ∀ a b t : ℝ, a < b → b < a + 2 * Real.pi → t ∈ Ioo (0 : ℝ) 1 →
      HalfWeight (sectorWeight Γ a b) t → HalfEstimate (sectorWeight Γ a b) t) :
    MirrorInequality Γ := by
  intro p a b t hab hlen ht hw hz
  have hwt := sectorWeight_half hm hab hw
  apply mirror_of_halfEstimate hm p hab ht hw hz
  rcases ht.2.lt_or_eq with hlt | ht1
  · exact h a b t hab hlen ⟨ht.1, hlt⟩ hwt
  · subst t
    exact halfEstimate_full hwt

#print axioms mirror_full

end SteklovOdd
