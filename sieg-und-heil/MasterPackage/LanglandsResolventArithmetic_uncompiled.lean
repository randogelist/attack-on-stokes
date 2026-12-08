import MasterPackage.LanglandsDiagonalResolvent_uncompiled

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory
open scoped ENNReal BigOperators Topology

namespace MasterPackage.LanglandsResolventArithmetic

open LanglandsAssembly LanglandsAssembly.NativeImports
open PoissonLelongTopLevel PLSIAxiomatic
open LanglandsDiagonalOperator LanglandsDiagonalResolvent LanglandsSpectralMeasure

/-! SOURCE PREPARED / UNCOMPILED.

At z=iB the imaginary part of each diagonal resolvent entry is the
positive Poisson kernel B/(B^2+t^2). The integral below is a spectral
counting-measure readout, not an asserted trace-class result for the full
complex resolvent. Its finiteness follows from the registered resolvent
decomposition and the measure identity under conservation.
-/

def imaginaryAnchor (B : ℝ) : ℂ := (B : ℂ) * Complex.I

theorem imaginaryAnchor_im (B : ℝ) : (imaginaryAnchor B).im = B := by
  simp [imaginaryAnchor, Complex.mul_im]

def poissonResolventKernel (B t : ℝ) : ℝ :=
  (((t : ℂ) - imaginaryAnchor B)⁻¹).im

theorem POISSON_RESOLVENT_KERNEL_EQ (B t : ℝ) :
    poissonResolventKernel B t = criticalResolventWeight B t := by
  have hre : ((t : ℂ) - imaginaryAnchor B).re = t := by
    simp [imaginaryAnchor, Complex.sub_re, Complex.mul_re]
  have him : ((t : ℂ) - imaginaryAnchor B).im = -B := by
    simp [Complex.sub_im, imaginaryAnchor_im]
  unfold poissonResolventKernel criticalResolventWeight
  rw [Complex.inv_im, Complex.normSq_apply, hre, him]
  simp only [neg_neg, neg_mul_neg, pow_two]
  rw [add_comm]

def zeroBasisVector (D : PoissonLelong.Datum) (i : ZeroCopy D) : ZeroHilbert D := by
  classical
  exact lp.single 2 i (1 : ℂ)

theorem ZERO_BASIS_RESOLVENT_ENTRY
    (D : PoissonLelong.Datum) (z : ℂ)
    (R : ZeroHilbert D →L[ℂ] ZeroHilbert D)
    (hR : ResolventInverse (ordinate D) z R) (i : ZeroCopy D) :
    inner ℂ (zeroBasisVector D i) (R (zeroBasisVector D i)) =
      ((i.1 : ℂ) - z)⁻¹ := by
  classical
  unfold zeroBasisVector
  rw [lp.inner_single_left, inverse_readout (ordinate D) z R hR,
    lp.single_apply_self]
  simp [RCLike.inner_apply, ordinate]

theorem ZERO_BASIS_POISSON_ENTRY
    (D : PoissonLelong.Datum) (B : ℝ)
    (R : ZeroHilbert D →L[ℂ] ZeroHilbert D)
    (hR : ResolventInverse (ordinate D) (imaginaryAnchor B) R)
    (i : ZeroCopy D) :
    (inner ℂ (zeroBasisVector D i) (R (zeroBasisVector D i))).im =
      criticalResolventWeight B i.1 := by
  rw [ZERO_BASIS_RESOLVENT_ENTRY D _ R hR i]
  exact POISSON_RESOLVENT_KERNEL_EQ B i.1

def poissonSpectralReadout (D : PoissonLelong.Datum) (B : ℝ) : ℝ :=
  ∫ t : ℝ, poissonResolventKernel B t ∂(fullOrdinateMeasure D)

theorem POISSON_READOUT_EQ_CRITICAL
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D)
    (h : PoissonLelong.SpectralConservation D) (B : ℝ) :
    poissonSpectralReadout D B = criticalResolvent D B := by
  unfold poissonSpectralReadout criticalResolvent
  rw [← criticalTrace_eq_fullOrdinate_of_conservation D A h]
  apply integral_congr_ae
  exact Eventually.of_forall (POISSON_RESOLVENT_KERNEL_EQ B)

theorem POISSON_KERNEL_INTEGRABLE
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D)
    (h : PoissonLelong.SpectralConservation D) (B : ℝ)
    (H : ResolventDecomposition D B) :
    Integrable (poissonResolventKernel B) (fullOrdinateMeasure D) := by
  rw [← criticalTrace_eq_fullOrdinate_of_conservation D A h]
  have he : poissonResolventKernel B = criticalResolventWeight B :=
    funext (POISSON_RESOLVENT_KERNEL_EQ B)
  rw [he]
  exact H.critical_integrable

theorem POISSON_READOUT_EQ_FULL_RESOLVENT
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D)
    (h : PoissonLelong.SpectralConservation D) (B : ℝ)
    (H : ResolventDecomposition D B) :
    poissonSpectralReadout D B = fullResolvent D B := by
  have hz := (AHVR_RESOLVENT_DEFECT_NULL_IFF_CRITICAL_LINE D A B H).mpr
    ((PoissonLelong.PLSI_SPECTRAL_CONSERVATION_IFF_CRITICAL_LINE D A).mp h)
  change fullResolvent D B - criticalResolvent D B = 0 at hz
  exact (POISSON_READOUT_EQ_CRITICAL D A h B).trans (sub_eq_zero.mp hz).symm

/-- All operator and arithmetic readouts at the very same registered anchor. -/
def AnchorCertificate
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (i : C.langlandsFamily.Datum) : Prop :=
  let D := M.globalAdapter.data i
  let B := M.weightedReadout.anchor i
  ∃ R : ZeroHilbert D →L[ℂ] ZeroHilbert D,
    ResolventInverse (ordinate D) (imaginaryAnchor B) R ∧
    ‖R‖ ≤ B⁻¹ ∧
    (∀ j : ZeroCopy D,
      (inner ℂ (zeroBasisVector D j) (R (zeroBasisVector D j))).im =
        criticalResolventWeight B j.1) ∧
    Integrable (poissonResolventKernel B) (fullOrdinateMeasure D) ∧
    poissonSpectralReadout D B = M.weightedReadout.arithmeticLimit i ∧
    poissonSpectralReadout D B = fullResolvent D B

theorem ANCHOR_CERTIFICATE_OF_CONSERVATION
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (h : GlobalConservation M.globalAdapter) (i : C.langlandsFamily.Datum) :
    AnchorCertificate C M i := by
  let D := M.globalAdapter.data i
  let B := M.weightedReadout.anchor i
  have H : ResolventDecomposition D B := M.weightedReadout.decomposition i
  have hB : 0 < B := H.anchor_pos
  have hIm : (imaginaryAnchor B).im ≠ 0 := by
    rw [imaginaryAnchor_im]
    exact ne_of_gt hB
  obtain ⟨R, hR, hnorm⟩ := nonreal_resolvent (ordinate D) (imaginaryAnchor B) hIm
  rw [imaginaryAnchor_im, abs_of_pos hB] at hnorm
  refine ⟨R, hR, hnorm, ZERO_BASIS_POISSON_ENTRY D B R hR, ?_, ?_, ?_⟩
  · exact POISSON_KERNEL_INTEGRABLE D (M.globalAdapter.analytic i) (h i) B H
  · exact (POISSON_READOUT_EQ_CRITICAL D (M.globalAdapter.analytic i) (h i) B).trans
      (AHVRPNT_WEIGHTED_READOUT_EXACT M.weightedReadout i).symm
  · exact POISSON_READOUT_EQ_FULL_RESOLVENT D (M.globalAdapter.analytic i) (h i) B H

structure ExactSpectrumCertificate (D : PoissonLelong.Datum) : Prop where
  diagonal : DiagonalCertificate D
  nonrealInverse : ∀ z : ℂ, z.im ≠ 0 →
    ∃ R : ZeroHilbert D →L[ℂ] ZeroHilbert D,
      ResolventInverse (ordinate D) z R ∧ ‖R‖ ≤ |z.im|⁻¹
  spectrum : ∀ z : ℂ, z ∈ graphSpectrum (ordinate D) ↔ D.F (z * Complex.I) = 0

theorem EXACT_SPECTRUM_CERTIFICATE_OF_CONSERVATION
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D)
    (h : PoissonLelong.SpectralConservation D) :
    ExactSpectrumCertificate D where
  diagonal := diagonalCertificateOfConservation D A h
  nonrealInverse := nonreal_resolvent (ordinate D)
  spectrum := ZERO_GRAPH_SPECTRUM_IFF_COMPLETED_ZERO D A h

/-- This family output requires no separate nonprincipal AHVR operator
provider. The zero-derived operator is reconstructed from the PLSI datum. -/
structure ResolventFamilyCertificate (P : IndependentLanglandsClosure.Providers) : Prop where
  spectrum : ∀ i, ExactSpectrumCertificate (P.langlands.globalAdapter.data i)
  anchor : ∀ i, AnchorCertificate P.context P.langlands i

theorem ROOT_TO_RESOLVENT_FAMILY
    (P : IndependentLanglandsClosure.Providers)
    (h : IndependentLanglandsClosure.Root P) :
    ResolventFamilyCertificate P := by
  have hg := (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH
    P.context.langlandsFamily P.langlands.globalAdapter).mpr
    ((LanglandsIntegration.UNIVERSAL_PLSI_IFF_GRAND_RH
      P.context P.langlands P.grandEmbedding).mp h.1)
  exact ⟨fun i => EXACT_SPECTRUM_CERTIFICATE_OF_CONSERVATION
      (P.langlands.globalAdapter.data i) (P.langlands.globalAdapter.analytic i) (hg i),
    ANCHOR_CERTIFICATE_OF_CONSERVATION P.context P.langlands hg⟩

theorem ROOT_IFF_CONSEQUENCES_AND_RESOLVENT_FAMILY
    (P : IndependentLanglandsClosure.Providers)
    (X : IndependentLanglandsClosure.Coverage P) :
    IndependentLanglandsClosure.Root P ↔
      IndependentLanglandsClosure.Consequences P X ∧ ResolventFamilyCertificate P :=
  ⟨fun h => ⟨IndependentLanglandsClosure.ROOT_TO_CONSEQUENCES P X h,
      ROOT_TO_RESOLVENT_FAMILY P h⟩,
    fun h => (IndependentLanglandsClosure.ROOT_IFF_CONSEQUENCES P X).mpr h.1⟩

end MasterPackage.LanglandsResolventArithmetic

#print axioms MasterPackage.LanglandsResolventArithmetic.ZERO_BASIS_POISSON_ENTRY
#print axioms MasterPackage.LanglandsResolventArithmetic.ANCHOR_CERTIFICATE_OF_CONSERVATION
#print axioms MasterPackage.LanglandsResolventArithmetic.ROOT_IFF_CONSEQUENCES_AND_RESOLVENT_FAMILY
