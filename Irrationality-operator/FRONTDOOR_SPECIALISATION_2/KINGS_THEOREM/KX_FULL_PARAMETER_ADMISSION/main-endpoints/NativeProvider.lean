import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.«main-endpoints».ConditionalProvider
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.supplication_01.FullCodeAdmission_uncompiled
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.supplication_02.FullSummability_uncompiled

/-! KX01 unconditional source receiver. Its two mathematical conditions
are supplied by existing FRONTDOOR and FDSP_2 AX04 theorem terms.
Native evidence is bound to the exact compiled source. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2

/-- Exact stable aligned KX01 endpoint, with both conditions supplied. -/
theorem kx01_native : KX01Endpoint :=
  kx01_endpoint_of_conditions
    kx01_admission_from_frontdoor
    kx01_summability_from_ax04

/-- Transport the code without changing its digit sequence. -/
def kx01_fullCode (b : ℕ) (σ : ℝ) (hb : 2 ≤ b)
    (hs : 0 ≤ σ) (ht : σ ≤ 1) (c : FrontdoorCode b σ) :
    FrontdoorCode b 1 :=
  ⟨c.val, kx01_native.admission b σ hb hs ht c.val c.property⟩

/-- The parameter readout is exactly preserved under admission. -/
theorem kx01_fullCode_value (b : ℕ) (σ : ℝ) (hb : 2 ≤ b)
    (hs : 0 ≤ σ) (ht : σ ≤ 1) (c : FrontdoorCode b σ) :
    NumberTheory.Frontdoor.value b (kx01_fullCode b σ hb hs ht c).val =
      NumberTheory.Frontdoor.value b c.val :=
  rfl

/-- Every deformed Dirichlet readout is exactly preserved. -/
theorem kx01_fullCode_dirichletLSeries (b : ℕ) (σ : ℝ) (hb : 2 ≤ b)
    (hs : 0 ≤ σ) (ht : σ ≤ 1) (c : FrontdoorCode b σ)
    (i : DirichletLIndex) :
    dirichletLSeries b 1 (kx01_fullCode b σ hb hs ht c) i =
      dirichletLSeries b σ c i :=
  rfl

/-- Stronger norm-summability supply for subsequent analytical nodes. -/
theorem kx01_absoluteSummability (b : ℕ) (σ : ℝ) (hb : 2 ≤ b)
    (c : FrontdoorCode b σ) (i : DirichletLIndex) :
    Summable (fun j : ℕ => ‖dirichletLTerm b σ c i j‖) :=
  ax04_worker03_outer_norm_summable b σ hb c i

end NumberTheory.FrontdoorSpecialisation2.Kings
