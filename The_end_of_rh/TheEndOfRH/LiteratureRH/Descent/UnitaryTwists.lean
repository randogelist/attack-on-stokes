import TheEndOfRH.LiteratureRH.Descent.DirichletProductTransfer
import TheEndOfRH.LiteratureRH.Descent.ProviderRH09

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.UnitaryTwists
open LanglandsAssembly CanonicalProviders

def shift (t : ℝ) (s : ℂ) : ℂ := s + (t : ℂ) * Complex.I

@[simp] theorem re_shift (t : ℝ) (s : ℂ) : (shift t s).re = s.re := by
  simp [shift, Complex.mul_I_re]

@[simp] theorem strip_shift (t : ℝ) (s : ℂ) :
    InCriticalStrip (shift t s) ↔ InCriticalStrip s := by
  simp [InCriticalStrip]

def twists (H : StripLFamily) : StripLFamily where
  Object := H.Object × ℝ
  value := fun L s => H.value L.1 (shift L.2 s)
  holomorphic := by
    intro L
    have hd : Differentiable ℂ (shift L.2) := by unfold shift; fun_prop
    exact (H.holomorphic L.1).comp hd.differentiableOn
      (fun z hz => (strip_shift L.2 z).mpr hz)
  nonzero := by
    intro L
    obtain ⟨s, hs, hn⟩ := H.nonzero L.1
    let z := s - (L.2 : ℂ) * Complex.I
    have he : shift L.2 z = s := sub_add_cancel _ _
    exact ⟨z, (strip_shift L.2 z).mp (by rw [he]; exact hs), by rw [he]; exact hn⟩

theorem twist_iff (H : StripLFamily) : CX_RH10 (twists H) ↔ CX_RH06 H := by
  constructor
  · rintro ⟨⟨L⟩, h⟩
    change H.Object × ℝ at L
    refine ⟨⟨L.1⟩, ?_⟩
    intro D s hz
    change InCriticalStrip s ∧ H.value D s = 0 at hz
    apply h (D, (0 : ℝ)) s
    change InCriticalStrip s ∧ H.value D (shift 0 s) = 0
    simpa [shift] using hz
  · rintro ⟨⟨L⟩, h⟩
    refine ⟨⟨(L, (0 : ℝ))⟩, ?_⟩
    intro D s hz
    change H.Object × ℝ at D
    change InCriticalStrip s ∧ H.value D.1 (shift D.2 s) = 0 at hz
    have he := h D.1 (shift D.2 s)
      (show InCriticalStrip (shift D.2 s) ∧ H.value D.1 (shift D.2 s) = 0 from
        ⟨(strip_shift D.2 s).mpr hz.1, hz.2⟩)
    simpa only [re_shift] using he

theorem rational_iff : CX_RH10 (twists DirichletAllLevels.allLevels) ↔ CX_RH02 :=
  (twist_iff _).trans DirichletProductTransfer.levels_iff

/-- Includes arbitrary unitary translations of the original finite Hecke data.
The nonempty carrier is the only residual premise. -/
theorem finiteSector (F : RHFamilyData) (hu : UNIVERSAL_RH (root F)) :
    CX_RH10 (twists F.finiteHecke) ↔ Nonempty F.finiteHecke.Object := by
  rw [twist_iff]
  exact ⟨fun h => h.1, fun h => URH_to_CX_RH06 ((finite_iff F).2 h) hu⟩

theorem rational (F : RHFamilyData) (hu : UNIVERSAL_RH (root F)) :
    CX_RH10 (twists DirichletAllLevels.allLevels) :=
  rational_iff.mpr (direct F hu).2.1

#print axioms twist_iff
#print axioms rational_iff
#print axioms finiteSector
#print axioms rational
end TheEndOfRH.LiteratureRH.Descent.UnitaryTwists
