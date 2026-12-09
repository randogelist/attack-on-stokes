import TheEndOfRH.Endpoints.DedekindRH.Statement
import TheEndOfRH.Endpoints.UniversalRH.Statement
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Analytic.Uniqueness

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped Topology

namespace TheEndOfRH

open LanglandsAssembly

/-- Two genuine continuations coincide away from the pole, by the
identity theorem. No RH or zero-distribution hypothesis is used. -/
theorem DedekindContinuation.eqOn_punctured
    {K : Type} [Field K] [NumberField K]
    (f g : DedekindContinuation K) :
    Set.EqOn f.value g.value ({1}ᶜ : Set ℂ) := by
  have hf := f.holomorphic.analyticOnNhd isOpen_compl_singleton
  have hg := g.holomorphic.analyticOnNhd isOpen_compl_singleton
  have hc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hE : f.value =ᶠ[𝓝 (2 : ℂ)] g.value := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
    filter_upwards [hopen.mem_nhds hmem] with z hz
    exact (f.euler_agreement z hz).trans (g.euler_agreement z hz).symm
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hc h2 hE

theorem DedekindContinuation.eq_of_strip
    {K : Type} [Field K] [NumberField K]
    (f g : DedekindContinuation K) {ρ : ℂ} (hρ : InCriticalStrip ρ) :
    f.value ρ = g.value ρ := by
  apply f.eqOn_punctured g
  change ρ ≠ 1
  intro heq
  have hhi := hρ.2
  rw [heq, Complex.one_re] at hhi
  exact (lt_irrefl (1 : ℝ)) hhi

/-- It suffices to prove the zero-line law for ONE genuine continuation.
The endpoint quantifies over all continuations and asserts existence. -/
theorem DEDEKIND_FIELD_RH_OF_ONE_CONTINUATION
    {K : Type} [Field K] [NumberField K]
    (f : DedekindContinuation K)
    (h : ∀ ρ : ℂ, InCriticalStrip ρ → f.value ρ = 0 →
      ρ.re = (1 : ℝ) / 2) : DedekindFieldRH K := by
  refine ⟨⟨f⟩, ?_⟩
  intro g ρ hρ hz
  exact h ρ hρ ((f.eq_of_strip g hρ).trans hz)

/-- The literal function carrier is small even though the collection of
all number field TYPES is in a larger universe. Membership requires actual
Euler-series agreement and holomorphic continuation, not a chosen zero set.
Different field presentations with the same function need not be distinguished. -/
def IsDedekindValue (v : ℂ → ℂ) : Prop :=
  ∃ (K : Type) (f : Field K) (nf : @NumberField K f)
    (D : @DedekindContinuation K f nf), D.value = v

def LiteralDedekindValue : Type := {v : ℂ → ℂ // IsDedekindValue v}

def literalDedekindFamily : DedekindFamily where
  Field := LiteralDedekindValue
  nontrivialZero := fun L ρ => InCriticalStrip ρ ∧ L.val ρ = 0

def DedekindContinuation.toLiteralValue
    {K : Type} [Field K] [NumberField K] (f : DedekindContinuation K) :
    LiteralDedekindValue :=
  ⟨f.value, ⟨K, ‹Field K›, ‹NumberField K›, f, rfl⟩⟩

/-- Analytic continuation existence is the classical external input.
It is independent of RH and is not constructed in this module. -/
def AllDedekindContinuationsExist : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Nonempty (DedekindContinuation K)

/-- The canonical literal family needs no external all-field zero cover. -/
theorem ALL_FIELD_DEDEKIND_OF_LITERAL
    (E : AllDedekindContinuationsExist)
    (h : REPRESENTED_DEDEKIND_RH literalDedekindFamily) :
    ALL_FIELD_DEDEKIND_RH := by
  intro K _ _
  refine ⟨E K, ?_⟩
  intro f ρ hs hz
  exact h f.toLiteralValue ρ ⟨hs, hz⟩

/-- Fix this extension BEFORE Master. It contains actual functions, not
an all-field RH axiom. -/
def withLiteralDedekind (U : UniversalCompletedLFamily) :
    UniversalCompletedLFamily where
  Object := U.Object ⊕ LiteralDedekindValue
  nontrivialZero := fun L ρ =>
    match L with
    | Sum.inl M => U.nontrivialZero M ρ
    | Sum.inr D => literalDedekindFamily.nontrivialZero D ρ

theorem literalDedekind_cover (U : UniversalCompletedLFamily) :
    ZeroCover (dedekindMarked literalDedekindFamily) (withLiteralDedekind U) := by
  intro L ρ hL
  exact ⟨Sum.inr L, hL⟩

theorem EXTENDED_UNIVERSAL_TO_ALL_FIELD_DEDEKIND
    (U : UniversalCompletedLFamily) (E : AllDedekindContinuationsExist)
    (h : UNIVERSAL_RH (withLiteralDedekind U)) :
    ALL_FIELD_DEDEKIND_RH :=
  ALL_FIELD_DEDEKIND_OF_LITERAL E
    (restrictRH (literalDedekind_cover U) h)

end TheEndOfRH
