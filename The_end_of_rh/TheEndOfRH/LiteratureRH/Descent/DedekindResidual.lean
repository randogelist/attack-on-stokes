import TheEndOfRH.LiteratureRH.Descent.DedekindEdge
import TheEndOfRH.LiteratureRH.Descent.TwistedDedekind

/-! Exact residual for the three field providers. A representative may
have arbitrary assigned values at isolated points. The only order checks
are strictly to the left of the abscissa of convergence. -/
set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.DedekindResidual
open DedekindEdge CanonicalProviders TheEndOfRH.RHAxioms ProviderRH08Dirichlet
open scoped Topology

variable {K : Type} [Field K] [NumberField K]

def domain : Set ℂ := {1}ᶜ

def Left (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ f : ℂ → ℂ, Agrees K f ∧ MeromorphicOn f domain ∧
    ∀ s : ℂ, s.re < 1 → 0 ≤ meromorphicOrderAt f s

theorem no_poles {f : ℂ → ℂ} (e : Agrees K f) (hm : MeromorphicOn f domain)
    (hl : ∀ s : ℂ, s.re < 1 → 0 ≤ meromorphicOrderAt f s) :
    AnalyticOnNhd ℂ (toMeromorphicNFOn f domain) domain := by
  intro s hs
  have hn := meromorphicNFOn_toMeromorphicNFOn f domain hs
  apply hn.meromorphicOrderAt_nonneg_iff_analyticAt.mp
  rw [meromorphicOrderAt_congr (hm.toMeromorphicNFOn_eq_self_on_nhdsNE hs)]
  rcases lt_trichotomy s.re 1 with h | h | h
  · exact hl s h
  · exact boundary e h hs (hm s hs)
  · exact (right_analytic e h).meromorphicOrderAt_nonneg

def continuation (f : ℂ → ℂ) (e : Agrees K f) (hm : MeromorphicOn f domain)
    (hl : ∀ s : ℂ, s.re < 1 → 0 ≤ meromorphicOrderAt f s) : DedekindContinuation K where
  value := toMeromorphicNFOn f domain
  holomorphic := (no_poles e hm hl).differentiableOn
  euler_agreement := by
    intro s hs
    have hne : s ∈ domain := by
      change s ≠ 1
      intro he
      rw [he, Complex.one_re] at hs
      exact lt_irrefl _ hs
    have hn := meromorphicNFOn_toMeromorphicNFOn f domain hne
    have he := (hn.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      (right_analytic e hs).meromorphicNFAt).mp (hm.toMeromorphicNFOn_eq_self_on_nhdsNE hne)
    exact he.eq_of_nhds.trans (e s hs)

theorem left_iff : Left K ↔ Nonempty (DedekindContinuation K) := by
  constructor
  · rintro ⟨f, e, hm, hl⟩
    exact ⟨continuation f e hm hl⟩
  · rintro ⟨D⟩
    have ha : AnalyticOnNhd ℂ D.value domain :=
      D.holomorphic.analyticOnNhd isOpen_compl_singleton
    refine ⟨D.value, D.euler_agreement, ha.meromorphicOn, ?_⟩
    intro s hs
    have hn : s ≠ 1 := by
      intro h
      rw [h, Complex.one_re] at hs
      exact lt_irrefl _ hs
    exact (ha s hn).meromorphicOrderAt_nonneg

/-- Eliminate both degree one and every field with a unitary product identity. -/
def Residual (K : Type) [Field K] [NumberField K] : Prop :=
  Module.finrank ℚ K ≠ 1 ∧
  ¬ ∃ (n : ℕ) (D : Fin n → Label) (t : Fin n → ℝ), TwistedDedekind.Euler K D t

theorem reduce : Nonempty (DedekindContinuation K) ↔ (Residual K → Left K) := by
  refine ⟨fun h _ => left_iff.mpr h, fun h => ?_⟩
  by_cases hd : Module.finrank ℚ K = 1
  · exact ⟨DedekindDegreeOne.continuation hd⟩
  by_cases he : ∃ (n : ℕ) (D : Fin n → Label) (t : Fin n → ℝ), TwistedDedekind.Euler K D t
  · obtain ⟨_, _, _, hE⟩ := he
    exact ⟨TwistedDedekind.continuation hE⟩
  exact left_iff.mp (h ⟨hd, he⟩)

theorem real_iff (hu : UNIVERSAL_RH selectedUniversal) :
    CX_RH03 ↔ ∀ (k : Type) [Field k] [NumberField k],
      NumberField.IsTotallyReal k → Residual k → Left k := by
  rw [ProviderRH03.real_iff selectedFamilies hu]
  exact ⟨fun h k _ _ hk => reduce.mp (h k hk), fun h k _ _ hk => reduce.mpr (h k hk)⟩

theorem cm_iff (hu : UNIVERSAL_RH selectedUniversal) :
    CX_RH04 ↔ ∀ (k : Type) [Field k] [NumberField k],
      NumberField.IsCMField k → Residual k → Left k := by
  rw [ProviderRH04.cm_iff selectedFamilies hu]
  exact ⟨fun h k _ _ hk => reduce.mp (h k hk), fun h k _ _ hk => reduce.mpr (h k hk)⟩

theorem all_iff (hu : UNIVERSAL_RH selectedUniversal) :
    CX_RH05 ↔ ∀ (k : Type) [Field k] [NumberField k], Residual k → Left k := by
  rw [(selected_reductions hu).1]
  exact ⟨fun h k _ _ => reduce.mp (h k), fun h k _ _ => reduce.mpr (h k)⟩

#print axioms no_poles
#print axioms left_iff
#print axioms reduce
#print axioms real_iff
#print axioms cm_iff
#print axioms all_iff
end TheEndOfRH.LiteratureRH.Descent.DedekindResidual
