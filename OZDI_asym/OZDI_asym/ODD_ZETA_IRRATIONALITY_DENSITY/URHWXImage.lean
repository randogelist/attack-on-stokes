import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXFirst

/-!
# Cofinal radii and restriction to the right-zero transfer image

Revision 3 of the conditional register, BX-10 and the cofinal-radius
branch of BX-12. Arithmetic control can be restricted to a selected
subset of model objects, independently for each represented sector.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open Filter LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHAxiomTransport
open LanglandsAssembly.GrandRHNativeCircle LanglandsAssembly.GrandRHNativeAnalyticClosure
open scoped Topology

def PrefixEnergy (c : ℕ → ℂ) (b : ℝ) (n : ℕ) : ℝ :=
  logAverage (fun j => ∑ k ∈ Finset.range j, ‖weightedCoefficient c b k‖ ^ 2) n

/-- BX-10. No loss in the bound C when passing to the total square sum. -/
theorem total_energy_of_cofinal {c : ℕ → ℂ} {b C : ℝ}
    (h : ∃ᶠ n in atTop, PrefixEnergy c b n ≤ C) :
    Summable (fun k => ‖weightedCoefficient c b k‖ ^ 2) ∧ weightedEnergy c b ≤ C := by
  have hs : Summable (fun k => ‖weightedCoefficient c b k‖ ^ 2) :=
    (summable_iff_log_prefix (fun k => sq_nonneg ‖weightedCoefficient c b k‖)).mpr ⟨C,h⟩
  have ht : Tendsto (PrefixEnergy c b) atTop (𝓝 (weightedEnergy c b)) :=
    logAverage_tendsto hs.hasSum.tendsto_sum_nat
  refine ⟨hs, le_of_not_gt fun hgt => ?_⟩
  obtain ⟨_, hu, hl⟩ := (h.and_eventually (ht.eventually (Ioi_mem_nhds hgt))).exists
  exact hu.not_gt hl

theorem coefficient_of_cofinal {c : ℕ → ℂ} {b C : ℝ} (hb : 0 < b)
    (h : ∃ᶠ n in atTop, PrefixEnergy c b n ≤ C) :
    0 ≤ C ∧ ∀ k, ‖c k‖ ≤ Real.sqrt C * b ^ k := by
  obtain ⟨hs, hu⟩ := total_energy_of_cofinal h
  have hc := (weightedEnergy_nonneg c b).trans hu
  refine ⟨hc, fun k => ?_⟩
  have hk : ‖weightedCoefficient c b k‖ ^ 2 ≤ weightedEnergy c b := by
    have hh := Summable.sum_le_tsum ({k} : Finset ℕ)
      (fun j _ => sq_nonneg ‖weightedCoefficient c b j‖) hs
    simpa [weightedEnergy] using hh
  have hn : ‖weightedCoefficient c b k‖ ≤ Real.sqrt C := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt (hk.trans hu)
  rw [norm_weightedCoefficient c b hb k] at hn
  exact (div_le_iff₀ (pow_pos hb k)).mp hn

structure CofinalRadii (r : ℕ → ℝ) : Prop where
  above : ∀ m, 1 < r m
  cofinal : ∀ b : ℝ, 1 < b → ∃ m, r m ≤ b

def RadiusBounds (r : ℕ → ℝ) (c : ℕ → ℂ) : Prop :=
  ∀ m, ∃ C : ℝ, ∃ᶠ n in atTop, PrefixEnergy c (r m) n ≤ C

theorem logEnergy_iff_radii {r : ℕ → ℝ} (hr : CofinalRadii r) (c : ℕ → ℂ) :
    LogEnergy c ↔ RadiusBounds r c := by
  constructor
  · intro h m
    exact h _ (hr.above m)
  · intro h
    apply (weightedL2_iff_logEnergy c).mp
    apply (weightedL2_iff_subexponential c).mpr
    intro b hb
    obtain ⟨m, hm⟩ := hr.cofinal b hb
    obtain ⟨C,hC⟩ := h m
    have hp : 0 < r m := lt_trans zero_lt_one (hr.above m)
    have hc := (coefficient_of_cofinal hp hC).2
    exact ⟨Real.sqrt C, Real.sqrt_nonneg C, fun k =>
      (hc k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hm k)
        (Real.sqrt_nonneg C))⟩

/-- One explicit countable family of radii works for both sectors. -/
theorem reciprocal_radii : CofinalRadii (fun m => 1 + 1 / ((m:ℝ) + 1)) where
  above := fun m => lt_add_of_pos_right _ (by positivity)
  cofinal := by
    intro b hb
    have hp : 0 < b - 1 := sub_pos.mpr hb
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (b - 1))
    have hmul := (div_lt_iff₀ hp).mp hm
    refine ⟨m, ?_⟩
    change 1 + 1 / ((m:ℝ) + 1) ≤ b
    have he : 1 / ((m:ℝ) + 1) ≤ b - 1 := by
      apply (div_le_iff₀ (by positivity : 0 < (m:ℝ) + 1)).mpr
      nlinarith
    linarith

#print axioms reciprocal_radii

/-- Only the image of the right-hand transfer matters. -/
def RightImage (Z : ℂ → Prop) (T : AutomorphicData) (I : Set T.Datum) : Prop :=
  ∀ s : ℂ, Z s → 1/2 < s.re → ∃ d ∈ I, ∃ t : ℂ, NontrivialZero T d t ∧ 1/2 < t.re

/-- BX-12. Neither equality of abscissae nor closure of I under duality is used. -/
theorem ReflectLeft.line_of_image {Z : ℂ → Prop} (h : ReflectLeft Z)
    {T : AutomorphicData} {I : Set T.Datum} (image : RightImage Z T I)
    (tail : ExponentialTail T) (obs : TaylorObstruction T)
    {r : ℕ → ℝ} (hr : CofinalRadii r)
    (energy : ∀ d ∈ I, RadiusBounds r (finitePrimeLaguerre T d)) :
    ∀ s, Z s → s.re = (1:ℝ)/2 := by
  apply h.iff_no_right.mpr
  intro s hs hp
  obtain ⟨d,hd,t,ht,htp⟩ := image s hs hp
  have he := (logEnergy_iff_radii hr _).mpr (energy d hd)
  have hg := (weightedL2_iff_subexponential _).mp ((weightedL2_iff_logEnergy _).mpr he)
  exact rightZeroFreeAt_of_taylorBound T d obs
    (subexponential_transfer (boundedDifference_of_exponentialTail T tail d) hg) t ht htp

theorem AxisReadout.sparse_of_image {Z : ℂ → Prop} {B R A : ℕ → ℝ}
    (W : AxisReadout Z B R A)
    {T : AutomorphicData} {I : Set T.Datum} (image : RightImage Z T I)
    (tail : ExponentialTail T) (obs : TaylorObstruction T)
    {r : ℕ → ℝ} (hr : CofinalRadii r)
    (energy : ∀ d ∈ I, RadiusBounds r (finitePrimeLaguerre T d)) :
    ∀ J : ℕ, ∃ j ≥ J, B j * (R j - A j) ≤ 1 := by
  simpa only [frequently_atTop] using
    W.iff_sparse.mp (W.reflectLeft.line_of_image image tail obs hr energy)

theorem selected_urh_of_images (C : DownwardProviders selectedFamilies)
    (G : ∀ g, ReflectLeft (selectedFamilies.grand.nontrivialZero g))
    (M : ∀ m, ReflectLeft (selectedFamilies.motivic.marked.nontrivialZero m))
    {S T : AutomorphicData} {I : Set S.Datum} {J : Set T.Datum}
    (gmatch : ∀ g, RightImage (selectedFamilies.grand.nontrivialZero g) S I)
    (mmatch : ∀ m, RightImage (selectedFamilies.motivic.marked.nontrivialZero m) T J)
    (gp : PrimeCayleyContinuationInputs S) (mp : PrimeCayleyContinuationInputs T)
    {r q : ℕ → ℝ} (hr : CofinalRadii r) (hq : CofinalRadii q)
    (ge : ∀ d ∈ I, RadiusBounds r (finitePrimeLaguerre S d))
    (me : ∀ d ∈ J, RadiusBounds q (finitePrimeLaguerre T d)) :
    UNIVERSAL_RH selectedUniversal :=
  (selected_iff_grand_motivic C).mpr
    ⟨fun g => (G g).line_of_image (gmatch g) gp.exponentialTail gp.taylorObstruction hr ge,
     fun m => (M m).line_of_image (mmatch m) mp.exponentialTail mp.taylorObstruction hq me⟩

#print axioms total_energy_of_cofinal
#print axioms coefficient_of_cofinal
#print axioms logEnergy_iff_radii
#print axioms ReflectLeft.line_of_image
#print axioms AxisReadout.sparse_of_image
#print axioms selected_urh_of_images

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
