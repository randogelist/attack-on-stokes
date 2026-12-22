import TheEndOfRH.LiteratureRH.Descent.CanonicalProviders
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Analytic.Uniqueness

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ProviderRH10
open LanglandsAssembly CanonicalProviders DirichletCharacter Filter Set
open scoped Topology

theorem punctured (D : PrimitiveDirichletFactor) :
    DifferentiableOn ℂ D.value ({1}ᶜ : Set ℂ) := by
  letI := D.nonzero
  intro s hs
  exact (differentiableAt_LFunction D.character s (.inl hs)).differentiableWithinAt

theorem witness (D : PrimitiveDirichletFactor) :
    ∃ z, InCriticalStrip z ∧ D.value z ≠ 0 := by
  letI := D.nonzero
  by_contra! h
  have ha := (punctured D).analyticOnNhd isOpen_compl_singleton
  have hb : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) ({1}ᶜ : Set ℂ) :=
    fun _ _ => analyticAt_const
  have hc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have ho : IsOpen {s : ℂ | InCriticalStrip s} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hm : (((1 / 2 : ℝ) : ℂ)) ∈ {s : ℂ | InCriticalStrip s} := by
    change InCriticalStrip ((1 / 2 : ℝ) : ℂ)
    norm_num [InCriticalStrip]
  have he : D.value =ᶠ[𝓝 (((1 / 2 : ℝ) : ℂ))] (fun _ => (0 : ℂ)) := by
    filter_upwards [ho.mem_nhds hm] with s hs
    exact h s hs
  have hmid : (((1 / 2 : ℝ) : ℂ)) ∈ ({1}ᶜ : Set ℂ) := by
    change ((1 / 2 : ℝ) : ℂ) ≠ 1
    intro eq
    have := congrArg Complex.re eq
    norm_num at this
  have htwo : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  exact LFunction_ne_zero_of_one_le_re D.character (s := 2)
    (.inr (by norm_num)) (by norm_num)
    (ha.eqOn_of_preconnected_of_eventuallyEq hb hc hmid he htwo)

def family : StripLFamily where
  Object := PrimitiveDirichletFactor
  value := PrimitiveDirichletFactor.value
  holomorphic := by
    intro D
    apply (punctured D).mono
    intro s hs
    change s ≠ 1
    intro he
    have hu := (show InCriticalStrip s from hs).2
    rw [he, Complex.one_re] at hu
    exact lt_irrefl _ hu
  nonzero := witness

def levelOne : family.Object :=
  (⟨1, inferInstance, 1, isPrimitive_one_level_one⟩ : PrimitiveDirichletFactor)

theorem provider (F : RHFamilyData) : StripCover (root F) family :=
  ⟨⟨levelOne⟩, dirichlet F⟩

theorem represented (F : RHFamilyData) (embed : family.Object → F.hecke.Object) :
    StripCover (root F) F.hecke :=
  (general_iff F).2 ⟨embed levelOne⟩

#print axioms witness
#print axioms provider
#print axioms represented
end TheEndOfRH.LiteratureRH.Descent.ProviderRH10
