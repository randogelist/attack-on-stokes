import CanonicalURH.Spine.Contract
import CanonicalURH.Spine.Langlands
import CanonicalURH.Spine.Downward
import CanonicalURH.Spine.Herglotz
import CanonicalURH.Spine.Comparison
import CanonicalURH.Spine.Covariance
import CanonicalURH.Spine.Germs
import CanonicalURH.Spine.Kernel
import CanonicalURH.Spine.Local
import CanonicalURH.Spine.Orders
import CanonicalURH.Spine.Sample

/-! Exact family interface. Identification is a named input only
for transfer to an external represented family. -/
set_option autoImplicit false
namespace CanonicalURH
open LanglandsAssembly TheEndOfRH URHCXSpine.Reciprocal

theorem CANONICAL_ARITHMETIC_ADMISSION {J : Type*} (G : J → ℂ → Prop) :
    (BKQRHDualHB.FullURH (admission G) ↔ ∀ j z, G j z → z.re = 1/2) ∧
    (BKQRHDualHB.FullURH (admission G) ↔ UNIVERSAL_RH (imageFamily G)) ∧
    (∀ U : UniversalCompletedLFamily, Identification J G U →
      (BKQRHDualHB.FullURH (admission G) ↔ UNIVERSAL_RH U)) :=
  ⟨full_singletons G, full_image G, fun _ e => full_identified G e⟩

variable {D : Type*} (R : Registry D)

/-- The primitive zero-family comparison and the analytic totality condition
are separated. The registry, sector inputs and norm twists are parameters. -/
theorem CANONICAL_URH (s : R.Inputs) (c : R.ClassicalTotal)
    (h : Twists (R.zeros .cusp)) :
    (R.Arithmetic ↔ UNIVERSAL_RH (imageFamily R.marks)) ∧
    (R.CompleteURH ↔ R.MotiveTotal ∧ R.zeros .cusp = H ∧
      reSet (R.zeros .motive) ⊆ reSet (R.zeros .cusp)) ∧
    (R.CompleteURH ↔ R.MotiveTotal ∧ observation (R.zeros .cusp) 0 < 1 ∧
      Line (R.zeros .motive \ R.zeros .cusp)) := by
  refine ⟨full_image R.marks, ?_, ?_⟩
  · rw [R.complete_split s c, line_iff_critical h, motive_cover h]
  · rw [R.complete_split s c, initial_gap h 0]

theorem PRESENTED_CANONICAL_URH (s : R.Inputs) (h : Twists (R.zeros .cusp))
    (hr : regularRows (R.rows .cusp)) (hp : R.ProductPresentation .motive .cusp)
    (ht : R.Total) :
    R.CompleteURH ↔ observation (R.zeros .cusp) 0 = 0 := by
  rw [R.signed_motive hr hp s, and_iff_right ht, observation_zero h 0]

theorem LOCAL_CANONICAL_URH (s : R.Inputs) (c : R.ClassicalTotal)
    (hr : regularRows (R.rows .cusp)) (p : R.LocalProducts) (h : Twists (R.zeros .cusp)) :
    (R.CompleteURH ↔ R.Arithmetic) ∧ (R.Arithmetic ↔ Line (R.zeros .cusp)) ∧
      (R.CompleteURH ↔ observation (R.zeros .cusp) 0 = 0) := by
  obtain ⟨e,f⟩ := R.local_iff s c hr p
  exact ⟨e,f,e.trans (f.trans (observation_zero h 0))⟩

/-- Version using the registry rows, right-half-plane translation laws
and dual sector closure. Reflection of zeros follows from the functional
equations and analytic continuation. -/
theorem CANONICAL_URH_OF_GERMS (p : R.ClassicalData) (c : R.ClassicalTotal)
    (laws : R.CuspLaws) (seed : ∃ z ∈ R.zeros .cusp, z.re = 1/2) :
    (R.CompleteURH ↔ R.MotiveTotal ∧ observation (R.zeros .cusp) 0 < 1 ∧
      Line (R.zeros .motive \ R.zeros .cusp)) ∧
    (R.LocalProducts → (R.CompleteURH ↔ observation (R.zeros .cusp) 0 = 0)) := by
  have s := R.classical_inputs p
  have t := R.cusp_twists c laws seed
  exact ⟨(CANONICAL_URH R s c t).2.2, fun q => (LOCAL_CANONICAL_URH R s c p.regular q t).2.2⟩

#print axioms CANONICAL_URH_OF_GERMS
#print axioms alarm_series
#print axioms PRESENTED_CANONICAL_URH
#print axioms CANONICAL_ARITHMETIC_ADMISSION
#print axioms CANONICAL_URH
#print axioms LOCAL_CANONICAL_URH
#print axioms Registry.compare_selected
#print axioms Registry.beyond_selected
#print axioms Registry.same_descriptor
#print axioms Registry.signed_row
#print axioms sector_reduction
#print axioms initial_gap
#print axioms kernel_admission
end CanonicalURH

/- Frozen public surface. Print dependencies from this integrated build. -/
#print axioms URH.Family
#print axioms URH.Registry
#print axioms URH.Descriptor
#print axioms URH.Completion
#print axioms URH.Admissible
#print axioms URH.Identification
#print axioms URH.ZeroCover
#print axioms URH.Mark
#print axioms URH.Line
#print axioms URH.Total
#print axioms URH.Arithmetic
#print axioms URH.Selected
#print axioms URH.Full
#print axioms URH.Canonical
#print axioms URH.admission_iff
#print axioms URH.identification_iff
#print axioms URH.total_iff
#print axioms URH.sector_reduction
#print axioms URH.classical_reduction
#print axioms URH.motivic_reduction
#print axioms URH.selected_residual_iff
#print axioms URH.canonical_iff
#print axioms URH.Herglotz.model
#print axioms URH.Herglotz.observation
#print axioms URH.Herglotz.energy
#print axioms URH.Herglotz.dichotomy
#print axioms URH.Herglotz.canonical_iff
#print axioms URH.Langlands.Realization
#print axioms URH.Langlands.Functoriality
#print axioms URH.Langlands.Statement
#print axioms URH.Langlands.to_urh
#print axioms URH.to_RH
#print axioms URH.to_GRH
#print axioms URH.to_DedekindGRH
#print axioms URH.to_ArtinRH
#print axioms URH.to_GrandRH
#print axioms URH.to_MotivicRH
#print axioms URH.to_Selected
