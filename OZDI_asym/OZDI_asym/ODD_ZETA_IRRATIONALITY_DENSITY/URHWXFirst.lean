import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXResidual

/-!
# Propagate a single integrability estimate to every odd anchor

For zeros in the strip, one full divisor, the exact gap equations, and
integrability at the first anchor suffice. The Grand input can also use a
direct bound on the abscissae of its marks. No arithmetic reading is
defined by subtracting an unknown error.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open Filter MeasureTheory LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms

theorem axisKernel_measurable (b : ℝ) : Measurable (axisKernel b) := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.1 < b} :=
    ((isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_lt continuous_fst continuous_const)).measurableSet
  unfold axisKernel
  exact Measurable.ite hm (by fun_prop) measurable_const

/-- On x ≤ 1/2, going from 5/2 to 5/2 + 2j increases the numerator by
a factor of at most 1+j while the denominator cannot decrease. -/
theorem odd_kernel_le_first (j : ℕ) (p : ℝ × ℝ) (hx : p.1 ≤ 1/2) :
    axisKernel (oddAnchor j) p ≤ (1 + (j:ℝ)) * axisKernel (oddAnchor 0) p := by
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have hb : 2 ≤ oddAnchor 0 - p.1 := by
    simp only [oddAnchor, Nat.cast_zero]
    linarith
  have he : oddAnchor j - p.1 = oddAnchor 0 - p.1 + 2 * (j:ℝ) := by
    simp [oddAnchor]
    ring
  have hp : 0 < oddAnchor 0 - p.1 := by linarith
  have hq : oddAnchor 0 - p.1 ≤ oddAnchor j - p.1 := by linarith
  have hd : (oddAnchor 0 - p.1)^2 + p.2^2 ≤ (oddAnchor j - p.1)^2 + p.2^2 :=
    by linarith only [pow_le_pow_left₀ hp.le hq 2]
  have hn : oddAnchor j - p.1 ≤ (1 + (j:ℝ)) * (oddAnchor 0 - p.1) := by
    nlinarith only [he, mul_le_mul_of_nonneg_left hb hj]
  by_cases h : p.1 = 0
  · simp [axisKernel, h]
  rw [axisKernel, if_pos ⟨h, sub_pos.mp (hp.trans_le hq)⟩,
    axisKernel, if_pos ⟨h, sub_pos.mp hp⟩, ← mul_div_assoc]
  apply div_le_div₀ _ hn _ hd <;> positivity

variable {Z : ℂ → Prop}

/-- Only one integrability hypothesis on the fixed measure. -/
theorem CenteredDivisor.all_odd_integrable (D : CenteredDivisor Z)
    (bound : ∀ s, Z s → s.re ≤ 1)
    (first : Integrable (axisKernel (oddAnchor 0)) D.divisor) (j : ℕ) :
    Integrable (axisKernel (oddAnchor j)) D.divisor := by
  refine (first.const_mul (1 + (j:ℝ))).mono'
    (axisKernel_measurable _).aestronglyMeasurable ?_
  filter_upwards [D.support] with p hp
  obtain ⟨s, hs, he⟩ := hp
  rw [Real.norm_of_nonneg (axisKernel_nonneg _ _)]
  exact odd_kernel_le_first j p (by linarith [bound s hs])

/-- WX-04 and WX-05 on the odd sequence. Keep the two readings external. -/
def CenteredDivisor.odd_readout (D : CenteredDivisor Z)
    (bound : ∀ s, Z s → s.re ≤ 1)
    (first : Integrable (axisKernel (oddAnchor 0)) D.divisor)
    {R A : ℕ → ℝ}
    (gap : ∀ j, R j - A j = ∫ p, axisKernel (oddAnchor j) p ∂D.divisor) :
    AxisReadout Z oddAnchor R A :=
  D.readout oddAnchor_grows (D.all_odd_integrable bound first) gap

def strip_odd_readout {H : StripLFamily} (m : H.Object)
    (D : CenteredDivisor (H.marked.nontrivialZero m))
    (first : Integrable (axisKernel (oddAnchor 0)) D.divisor)
    {R A : ℕ → ℝ}
    (gap : ∀ j, R j - A j = ∫ p, axisKernel (oddAnchor j) p ∂D.divisor) :
    AxisReadout (H.marked.nontrivialZero m) oddAnchor R A :=
  D.odd_readout (fun _ hs => hs.1.2.le) first gap

theorem selected_iff_first_integrals (C : DownwardProviders selectedFamilies)
    (G : ∀ g, CenteredDivisor (selectedFamilies.grand.nontrivialZero g))
    (M : ∀ m, CenteredDivisor (selectedFamilies.motivic.marked.nontrivialZero m))
    (gb : ∀ g s, selectedFamilies.grand.nontrivialZero g s → s.re ≤ 1)
    (gi : ∀ g, Integrable (axisKernel (oddAnchor 0)) (G g).divisor)
    (mi : ∀ m, Integrable (axisKernel (oddAnchor 0)) (M m).divisor)
    {fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    {fM aM : selectedFamilies.motivic.Object → ℕ → ℝ}
    (gg : ∀ g j, fG g j - aG g j = ∫ p, axisKernel (oddAnchor j) p ∂(G g).divisor)
    (mg : ∀ m j, fM m j - aM m j = ∫ p, axisKernel (oddAnchor j) p ∂(M m).divisor) :
    UNIVERSAL_RH selectedUniversal ↔
      (∀ g, ∀ J : ℕ, ∃ j ≥ J, oddAnchor j * (fG g j - aG g j) ≤ 1) ∧
      (∀ m, ∀ J : ℕ, ∃ j ≥ J, oddAnchor j * (fM m j - aM m j) ≤ 1) :=
  selected_iff_sparse_budgets (bG := fun _ => oddAnchor) (bM := fun _ => oddAnchor)
    (fG := fG) (aG := aG) (fM := fM) (aM := aM) C
    (fun g => (G g).odd_readout (gb g) (gi g) (gg g))
    (fun m => strip_odd_readout (H := selectedFamilies.motivic) m (M m) (mi m) (mg m))

namespace Scope

/-- A concrete test of the logical strength of the family signature.
The Grand label here just repeats the literal trivial sector.
No claim is made about the intended arithmetic Grand family. -/
def testData : RHFamilyData where
  grand := {
    Datum := LiteralDedekindValue
    nontrivialZero := trivialHeckeSector.marked.nontrivialZero
    primeStatistic := fun _ _ _ => 0
    zeroStatistic := fun _ _ => 0 }
  hecke := trivialHeckeSector
  dedekind := literalDedekindFamily
  finiteHecke := trivialHeckeSector
  artin := ⟨Unit, fun _ _ => 0⟩
  motivic := leftFamily

def testProviders : DownwardProviders testData where
  hecke := fun L _ hz => ⟨L, hz⟩
  dedekind := trivialSector_cover
  classField := trivialSector_product

/-- No parametric proof of the universal line law can use just these
three structural suppliers. The example uses no family-data constant. -/
theorem structural_counterexample :
    ∃ F : RHFamilyData, Nonempty (DownwardProviders F) ∧
      ¬ UNIVERSAL_RH (canonicalFamily F) := by
  refine ⟨testData, ⟨testProviders⟩, ?_⟩
  intro hu
  have hm : UNIVERSAL_RH leftFamily.marked :=
    ((canonical_iff_grand_motivic testData testProviders).mp hu).2
  have he := hm () _ left_mark
  norm_num at he


/-- A single positive atom is enough to show why the six fields by
themselves cannot force the sparse upper estimate. This is a test
of the interface, with no claimed prime-statistic realization. -/
theorem readout_without_budget :
    ∃ (Z : ℂ → Prop) (R A : ℕ → ℝ), Nonempty (AxisReadout Z oddAnchor R A) ∧
      ¬ (∀ J : ℕ, ∃ j ≥ J, oddAnchor j * (R j - A j) ≤ 1) := by
  let Z : ℂ → Prop := fun s => s = (3:ℂ)/4
  let p : ℝ × ℝ := (1/4, 0)
  let R : ℕ → ℝ := fun j => axisKernel (oddAnchor j) p
  let W : AxisReadout Z oddAnchor R (fun _ => 0) := {
    divisor := Measure.dirac p
    grows := oddAnchor_grows
    atom := by
      intro s hs _
      change s = (3:ℂ)/4 at hs
      subst s
      refine ⟨0, ?_⟩
      have he : (|((3:ℂ)/4).re - 1/2|, (0:ℝ)) = p := by
        norm_num [p, abs_of_pos]
      rw [measureReal_def, he, Measure.dirac_apply_of_mem (Set.mem_singleton p)]
      simp
    support := by
      rw [ae_dirac_eq]
      change ∃ s : ℂ, Z s ∧ p.1 = s.re - 1/2
      exact ⟨(3:ℂ)/4, rfl, by norm_num [p]⟩
    integrable := fun _ => integrable_dirac (by simp)
    gap := by
      intro j
      simp [integral_dirac, R]
  }
  refine ⟨Z, R, fun _ => 0, ⟨W⟩, ?_⟩
  intro h
  have hn := W.sparse_iff_no_right.mp h ((3:ℂ)/4) rfl
  norm_num at hn

end Scope

#print axioms axisKernel_measurable
#print axioms odd_kernel_le_first
#print axioms CenteredDivisor.all_odd_integrable
#print axioms CenteredDivisor.odd_readout
#print axioms strip_odd_readout
#print axioms selected_iff_first_integrals
#print axioms Scope.structural_counterexample
#print axioms Scope.readout_without_budget
#print axioms productOfLiteralFactors
#print axioms productOfEuler
#print axioms productOfEuler_value
#print axioms literalCoverOfTrivialValues
#print axioms heckeCoverOfCompletion
#print axioms providersOfArithmetic
#print axioms AxisReadout.right_mark
#print axioms AxisReadout.iff_no_right
#print axioms AxisReadout.sparse_iff_no_right
#print axioms AxisReadout.sparse_of_logEnergy
#print axioms rightTransferOfStrip
#print axioms selected_iff_no_right
#print axioms selected_urh_of_logEnergy
#print axioms continuation_nonzero_on_strip
#print axioms trivialHeckeSector
#print axioms trivialSector_cover
#print axioms trivialSector_euler
#print axioms trivialSector_product
#print axioms trivialSector_product_value
#print axioms literalCover_iff_trivialSector
#print axioms literalProduct_iff_residual
#print axioms literal_of_odd_matches
#print axioms productOfOddMatches
#print axioms CenteredDivisor.reflectLeft
#print axioms selected_urh_of_residual_products
#print axioms AxisReadout.reflectLeft
#print axioms ReflectLeft.iff_no_right
#print axioms ReflectLeft.line_of_removal
#print axioms ReflectLeft.line_of_energy
#print axioms rightZeroFree_of_remaining
#print axioms ReflectLeft.line_of_remaining
#print axioms selected_urh_of_remaining
#print axioms sparse_of_characterProduct
#print axioms Scope.left_no_readout
#print axioms Scope.coverage_insufficient
#print axioms Scope.grand_no_readout
#print axioms summable_iff_log_prefix
#print axioms weightedL2_iff_logEnergy
#print axioms finiteArithmeticBound_iff_logEnergy
#print axioms rightZeroFree_of_logEnergy

end Secondgen.Admission.OddURH

end
