import MasterPackage.IndependentLanglandsClosure_uncompiled

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MasterPackage.LanglandsSpectralMeasure

open LanglandsAssembly LanglandsAssembly.NativeImports
open PoissonLelongTopLevel PLSIAxiomatic
open LanglandsAHVRCompletion

/-!
The measure-level zero-divisor certificate is distinct from an operator's
actual spectrum and spectral multiplicity. These theorems use the existing
positive divisor, atom exactness and conservation providers, without a new
completeness predicate supplied by fiat.
-/

def criticalAxis : Set PoissonLelong.Plane := {p | p.1 = 0}
def fullOrdinateMeasure (D : PoissonLelong.Datum) : Measure ℝ :=
  Measure.map Prod.snd D.divisor

theorem offAxis_null_of_conservation
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D)
    (h : PoissonLelong.SpectralConservation D) :
    D.divisor criticalAxisᶜ = 0 := by
  have hl := (PoissonLelong.PLSI_SPECTRAL_CONSERVATION_IFF_CRITICAL_LINE D A).mp h
  have hs : criticalAxisᶜ ⊆ PoissonLelong.offZero D := by
    intro p hp
    change D.F (Complex.mk p.1 p.2) ≠ 0
    intro hz
    have hc : p.1 = 0 := hl (Complex.mk p.1 p.2) hz
    exact hp hc
  exact le_antisymm ((measure_mono hs).trans_eq A.offzero_null) zero_le

theorem criticalTrace_eq_fullOrdinate_of_conservation
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D)
    (h : PoissonLelong.SpectralConservation D) :
    criticalTraceMeasure D = fullOrdinateMeasure D := by
  have hae : ∀ᵐ p ∂D.divisor, p ∈ criticalAxis :=
    ae_iff.mpr (offAxis_null_of_conservation D A h)
  have hr : D.divisor.restrict criticalAxis = D.divisor :=
    Measure.restrict_eq_self_of_ae_mem hae
  change Measure.map Prod.snd (D.divisor.restrict criticalAxis) =
    Measure.map Prod.snd D.divisor
  rw [hr]

/-- Restricting to the vertical axis makes each ordinate fiber a singleton.
No infinite summation over zeros is needed for this exact atomic identity. -/
theorem criticalTrace_singleton_multiplicity
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D) (t : ℝ) :
    criticalTraceMeasure D {t} = (D.multiplicity (Complex.mk 0 t) : ℝ≥0∞) := by
  unfold criticalTraceMeasure
  rw [Measure.map_apply measurable_snd (MeasurableSet.singleton t)]
  rw [Measure.restrict_apply (measurable_snd (MeasurableSet.singleton t))]
  have he : Prod.snd ⁻¹' ({t} : Set ℝ) ∩
      {p : PoissonLelong.Plane | p.1 = 0} =
      ({(0, t)} : Set PoissonLelong.Plane) := by
    ext p
    change p.2 = t ∧ p.1 = 0 ↔ p = (0, t)
    constructor
    · rintro ⟨ht, hb⟩
      exact Prod.ext hb ht
    · rintro rfl
      exact ⟨rfl, rfl⟩
  rw [he]
  simpa only [Complex.mk_re, Complex.mk_im] using A.atom_multiplicity (Complex.mk 0 t)

theorem criticalTrace_positive_atom_iff_zero
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D) (t : ℝ) :
    0 < criticalTraceMeasure D {t} ↔ D.F (Complex.mk 0 t) = 0 := by
  rw [criticalTrace_singleton_multiplicity D A t, A.multiplicity_exact] <;> simp

/-- At every represented datum the existing AHVR spectral measure has the
exact critical-line atom masses, without introducing abstract Prop fields. -/
theorem AHVR_SPECTRAL_ATOM_MULTIPLICITY
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (O : NonprincipalOperatorProvider C M) (i : C.langlandsFamily.Datum) (t : ℝ) :
    (familyOperator C M O i).spectralMeasure {t} =
      ((M.globalAdapter.data i).multiplicity (Complex.mk 0 t) : ℝ≥0∞) := by
  rw [familyOperator_spectralMeasure_eq]
  exact criticalTrace_singleton_multiplicity (M.globalAdapter.data i) (M.globalAdapter.analytic i) t

/-- Under the spectral root, the supplied AHVR measure equals the pushforward
of the full zero divisor, not merely its restricted critical part. -/
theorem AHVR_SPECTRAL_MEASURE_EQ_FULL_DIVISOR
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (O : NonprincipalOperatorProvider C M)
    (h : GlobalConservation M.globalAdapter) (i : C.langlandsFamily.Datum) :
    (familyOperator C M O i).spectralMeasure = fullOrdinateMeasure (M.globalAdapter.data i) :=
  (familyOperator_spectralMeasure_eq C M O i).trans
    (criticalTrace_eq_fullOrdinate_of_conservation
      (M.globalAdapter.data i) (M.globalAdapter.analytic i) (h i))

/-- The measure-level completion certificate is now derived, not a premise.
It asserts full-divisor equality and exact atom masses, and explicitly does
not certify a genuine self-adjoint operator or its eigenspaces. -/
structure MeasureCertificate
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (O : NonprincipalOperatorProvider C M) : Prop where
  fullMeasure : ∀ i, (familyOperator C M O i).spectralMeasure =
    fullOrdinateMeasure (M.globalAdapter.data i)
  atomMultiplicity : ∀ i t, (familyOperator C M O i).spectralMeasure {t} =
    ((M.globalAdapter.data i).multiplicity (Complex.mk 0 t) : ℝ≥0∞)

theorem INDEPENDENT_ROOT_TO_MEASURE_CERTIFICATE
    (P : IndependentLanglandsClosure.Providers)
    (O : NonprincipalOperatorProvider P.context P.langlands)
    (h : IndependentLanglandsClosure.Root P) :
    MeasureCertificate P.context P.langlands O := by
  have hg := (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH
    P.context.langlandsFamily P.langlands.globalAdapter).mpr
    ((LanglandsIntegration.UNIVERSAL_PLSI_IFF_GRAND_RH
      P.context P.langlands P.grandEmbedding).mp h.1)
  exact ⟨AHVR_SPECTRAL_MEASURE_EQ_FULL_DIVISOR P.context P.langlands O hg,
    AHVR_SPECTRAL_ATOM_MULTIPLICITY P.context P.langlands O⟩

end MasterPackage.LanglandsSpectralMeasure

#print axioms MasterPackage.LanglandsSpectralMeasure.criticalTrace_eq_fullOrdinate_of_conservation
#print axioms MasterPackage.LanglandsSpectralMeasure.criticalTrace_singleton_multiplicity
#print axioms MasterPackage.LanglandsSpectralMeasure.INDEPENDENT_ROOT_TO_MEASURE_CERTIFICATE
