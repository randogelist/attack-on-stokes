import TheEndOfRH.LiteratureRH.Descent.ProviderRH21

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.Frobenius
open LanglandsAssembly

/-- A common normed space is not required across different objects. -/
structure Model (a : ℂ) (c : ℝ) where
  V : Type
  [normGroup : NormedAddCommGroup V]
  [space : NormedSpace ℂ V]
  T : V →ₗ[ℂ] V
  v : V
  nonzero : v ≠ 0
  eigen : T v = a • v
  scaling : ∀ x : V, ‖T x‖ ^ 2 = c * ‖x‖ ^ 2

def Geometry (G : WeilFamily) : Prop :=
  Nonempty G.Object ∧ ∀ L : G.Object,
    Nonempty (Model (G.eigenvalue L) ((G.q L : ℝ) ^ G.degree L))

theorem cancel {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (T : V →ₗ[ℂ] V) (v : V) (a : ℂ) (c : ℝ)
    (hv : v ≠ 0) (he : T v = a • v)
    (hs : ∀ x, ‖T x‖ ^ 2 = c * ‖x‖ ^ 2) : ‖a‖ ^ 2 = c := by
  have h := hs v
  rw [he, norm_smul, mul_pow] at h
  exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)) h

theorem squared {G : WeilFamily} (p : Geometry G) : ProviderRH21.Squared G := by
  refine ⟨p.1, ?_⟩
  intro L
  obtain ⟨m⟩ := p.2 L
  letI : NormedAddCommGroup m.V := m.normGroup
  letI : NormedSpace ℂ m.V := m.space
  exact cancel m.T m.v _ _ m.nonzero m.eigen m.scaling

theorem purity {G : WeilFamily} (p : Geometry G) : CX_RH21 G :=
  ProviderRH21.descent.mpr (squared p)

#print axioms cancel
#print axioms purity
end TheEndOfRH.LiteratureRH.Descent.Frobenius
