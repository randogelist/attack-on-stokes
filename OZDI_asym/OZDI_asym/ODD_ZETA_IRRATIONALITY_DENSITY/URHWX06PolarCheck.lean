import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06EvenCases
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXCheck

/-!
# WX-06 PreLean. Direct finite-pole route to the selected root

Exercise the concrete downward providers and the common-test character
alternative. Reconstruction and the cell comparisons remain arguments.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open scoped Topology
open MeasureTheory TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel LanglandsAssembly.GrandRHPoleRegularization
open LanglandsAssembly.AHVRPNTSharpCutoff
open scoped CompactlySupported

variable {S : AutomorphicData} {I : Set S.Datum}

theorem selected_urh_of_even_probes (down : DownwardProviders selectedFamilies)
    (rhoG : ∀ g, ReflectLeft (selectedFamilies.grand.nontrivialZero g))
    (P : PrimeCayleyContinuationInputs S)
    (image : ∀ g, RightImage (selectedFamilies.grand.nontrivialZero g) S I)
    (test : ResidualProbes P I EvenTest) (orders : ∀ m, WX05.OrderCase m) :
    UNIVERSAL_RH selectedUniversal :=
  WX05.selected_shared_of_orders down rhoG (GrandImage.of_even P image test) orders

def MixedPoles (S : AutomorphicData) (I : Set S.Datum) (f : TestFunction) : Prop :=
  ∀ d ∈ residualImage S I, FinitePoleTest S d ∨
    (EvenPoleTest S d ∧ InitialSeries S d) ∨ LiteralEven S d f

theorem MixedPoles.no_right {f : TestFunction} (test : MixedPoles S I f)
    (C : CayleyHolomorphicContinuation S) (cx : AHVRPNT_UNCONDITIONAL)
    (image : ∀ g, RightImage (selectedFamilies.grand.nontrivialZero g) S I)
    (g : selectedFamilies.grand.Datum) (s : ℂ)
    (hs : selectedFamilies.grand.nontrivialZero g s) : ¬ 1/2 < s.re := by
  intro hr
  obtain ⟨d, hd, t, ht, ht'⟩ := restrict_image (image g) s hs hr
  obtain ⟨w, hw, hz⟩ := continuation_rightZeroReadout S C d t ht ht'
  rcases test d hd with h | ⟨h, hi⟩ | h
  · exact h.disk_nonzero C w hw hz
  · exact h.disk_nonzero C hi w hw hz
  · exact h.disk_nonzero C cx w hw hz

theorem selected_grand_sparse_of_mixed_poles
    {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (C : CayleyHolomorphicContinuation S) (cx : AHVRPNT_UNCONDITIONAL)
    (image : ∀ g, RightImage (selectedFamilies.grand.nontrivialZero g) S I)
    {f : TestFunction} (test : MixedPoles S I f) :
    ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1 :=
  fun g => (h4 g).sparse_iff_no_right.mpr (test.no_right C cx image g)

theorem selected_urh_of_mixed_poles
    (G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero)
    (liftL : ∀ L : selectedFamilies.hecke.Object, ∃ g : selectedFamilies.grand.Datum,
      Nonempty (WX01.GammaLift (selectedFamilies.hecke.value L) (G.data g)))
    (E : WX02.EulerRealization selectedFamilies.hecke)
    (M : WX03.MixedSupply selectedFamilies.finiteHecke)
    (C : CayleyHolomorphicContinuation S)
    (image : ∀ g, RightImage (selectedFamilies.grand.nontrivialZero g) S I)
    (cx : AHVRPNT_UNCONDITIONAL) (f : TestFunction)
    (test : MixedPoles S I f)
    (orders : ∀ m, WX05.OrderCase m) :
    UNIVERSAL_RH selectedUniversal := by
  let down := WX01.selected_providers G liftL (WX02.selected_h2 E) (WX03.mixedProduct M)
  have grand : ∀ g s, selectedFamilies.grand.nontrivialZero g s → s.re = (1:ℝ)/2 :=
    fun g => (divisorOfPLSI G g).reflectLeft.iff_no_right.mpr (test.no_right C cx image g)
  exact (selected_iff_grand_motivic down).mpr ⟨grand, motivic_of_orders down grand orders⟩

#check SquareRootError.abel_analytic
#check PoleList.row_series
#check sampleCorrection_of_poles
#check PoleGerm.outputs
#check PoleGerm.mellin
#check TwoReadings.change_main
#check finitePoleTest_of_continuous
#check FinitePoleTest.disk_nonzero
#check GrandImage.of_poles
#check selected_grand_sparse_of_poles
#check selected_urh_of_poles
#check localLogLaw_of_LFunction
#check CharacterModel.of_readings
#check CharacterModel.of_real_sharp
#check twiceReal_LSeries
#check MellinMatch.nonzero_of_even
#check ResidualProbes.of_even_span
#check ResidualProbes.even_estimate
#check GrandImage.of_even
#check nonzero_of_real_increments
#check PoleGerm.nonzero_of_even
#check imageEstimate_of_even_poles
#check CharacterModel.nonzero_of_single_cell
#check MixedPoles.no_right
#check selected_urh_of_even_probes
#check selected_grand_sparse_of_mixed_poles
#check selected_urh_of_mixed_poles

#print axioms mellinMatch_of_continuation
#print axioms mellinMatch_of_center
#print axioms norm_abelTerm_le
#print axioms SquareRootError.abel_summable
#print axioms abelTerm_diff
#print axioms SquareRootError.abel_analytic
#print axioms PoleList.powerRow_term
#print axioms PoleList.poleRow_series
#print axioms PoleList.main_zero
#print axioms PoleList.main_one
#print axioms PoleList.main_step
#print axioms PoleList.regular_analytic
#print axioms PoleList.row_series
#print axioms SquareRootError.increment_summable
#print axioms polarError_zero
#print axioms polarError_step
#print axioms eulerSeries_decomposition
#print axioms cayley_re_near_center
#print axioms cayley_ne_on_disk
#print axioms SquareRootError.correction_analytic
#print axioms sampleCorrection_of_poles
#print axioms sparseEnergy_of_polarError
#print axioms PoleGerm.of_factor
#print axioms cayley_tendsto_three
#print axioms PoleGerm.outputs
#print axioms LocalLogLaw.eulerCenter
#print axioms PoleGerm.mellin
#print axioms TwoReadings.squareRoot
#print axioms FinitePoleTest.disk_nonzero
#print axioms FinitePoleTest.no_right
#print axioms PolarImage.probes
#print axioms selected_no_right_of_poles
#print axioms selected_grand_sparse_of_poles
#print axioms selected_urh_of_poles
#print axioms primitive_star
#print axioms character_factor
#print axioms CharacterModel.of_exact_factor
#print axioms CharacterModel.of_readings
#print axioms character_pair_of_cells
#print axioms CharacterModel.of_sharp
#print axioms CharacterModel.of_real_sharp
#print axioms LiteralTest.finitePoleTest
#print axioms polarImage_of_mixed
#print axioms TwoReadings.of_components
#print axioms TwoReadings.change_main
#print axioms PoleList.continuousMain_step
#print axioms PoleList.row_succ
#print axioms PoleList.cell_error
#print axioms closeSteps_continuous
#print axioms finitePoleTest_of_continuous
#print axioms applies
#print axioms reflect_tendsto_zero
#print axioms reflected_argument
#print axioms reflected_product_ode
#print axioms even_halfBound
#print axioms MellinMatch.nonzero_of_even
#print axioms ResidualProbes.of_even_span
#print axioms ResidualProbes.even_estimate
#print axioms nonzero_of_real_increments
#print axioms initialSeries_of_inputs
#print axioms PoleGerm.nonzero_of_even
#print axioms EvenPoleTest.disk_nonzero
#print axioms imageEstimate_of_even_poles
#print axioms CharacterModel.initial
#print axioms CharacterModel.evenTest
#print axioms CharacterModel.nonzero_of_single_cell
#print axioms LiteralEven.disk_nonzero
#print axioms selected_urh_of_even_probes
#print axioms MixedPoles.no_right
#print axioms selected_grand_sparse_of_mixed_poles
#print axioms selected_urh_of_mixed_poles
#print axioms GrandImage.of_poles
#print axioms GrandImage.of_even

end Secondgen.Admission.OddURH.WX06

end
