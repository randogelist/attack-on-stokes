import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO01Artin.Spine.Artin
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO03Grand.main

/-!
Direct descent from a cofinal degree-one match. This gives another route
to the literal field conclusion. It does not derive a prime estimate.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O01

open NumberField LanglandsAssembly TheEndOfRH Infrastructure SplitPNT

variable {T : Tower} {A : NativeArtinMeromorphicFamily}
    {U : GrandRHArithmeticSkeleton.AutomorphicUniverse}

/-- Only the relative-factor part of the eventual background is used. -/
def TailFactors (T : Tower) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ¬ Embedded K →
    Nonempty (DedekindContinuation K) → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      (K →ₐ[ℚ] (T.stage j).K) → PuncturedFactor K (T.stage j).K

theorem factors_of_background (h : TowerBackground T) : TailFactors T := by
  intro K fld nf hem hd
  obtain ⟨J, tail⟩ := h K hem hd
  exact ⟨J, fun j hj i => (tail j hj i).2⟩

theorem factors_of_artin (p : TailProducts T A) (cx : CX_ARTIN_HOLOMORPHY A) :
    TailFactors T := by
  intro K fld nf hem hd
  obtain ⟨J, tail⟩ := p K hem hd
  exact ⟨J, fun j hj i => (tail j hj i).factor cx⟩

/-- A continuation at the chosen upper level suffices. It need not
come with a gamma product or a functional equation. -/
def CofinalMatches (T : Tower) (U : GrandRHArithmeticSkeleton.AutomorphicUniverse) : Prop :=
  UnboundedLevels (fun j => ∃ D : DedekindContinuation (T.stage j).K,
    ∃ k : U.NumberField, ∃ π : U.Cuspidal k 1,
      WX01.OmitsFactors D.value (U.standardL k 1 π))

theorem matches_of_completions (D : ∀ j, FieldCompletion (T.stage j).K)
    (trivial : UnboundedLevels (fun j => ∃ k : U.NumberField, ∃ π : U.Cuspidal k 1,
      WX01.OmitsFactors (D j).continuation.value (U.standardL k 1 π))) :
    CofinalMatches T U := by
  intro J
  obtain ⟨j, hJ, hj, h⟩ := trivial J
  exact ⟨j, hJ, hj, (D j).continuation, h⟩

/-- An upper zero is used directly, with no passage through the prime side. -/
theorem line_of_cofinal_matches (factors : TailFactors T)
    (models : CofinalMatches T U) (cx : O04.GL1_GRH U)
    {K : Type} [Field K] [NumberField K] (D : DedekindContinuation K)
    (s : ℂ) (hs : InCriticalStrip s) (hz : D.value s = 0) : s.re = (1:ℝ)/2 := by
  by_cases hem : Embedded K
  · exact (Embedded.field hem).2 D s hs hz
  obtain ⟨J, tail⟩ := factors K hem ⟨D⟩
  obtain ⟨B, embeds⟩ := T.covers K
  obtain ⟨j, hj, _, E, k, π, matchL⟩ := models (max J B)
  obtain ⟨i⟩ := embeds j ((le_max_right J B).trans hj)
  have fac := tail j ((le_max_left J B).trans hj) i
  have he := transfer_of_factor fac D E hs hz
  exact cx k π s hs ((matchL.zero_iff hs).mp he)

theorem literal_of_cofinal_matches (factors : TailFactors T)
    (models : CofinalMatches T U) (cx : O04.GL1_GRH U) :
    REPRESENTED_DEDEKIND_RH literalDedekindFamily := by
  intro L s hz
  change InCriticalStrip s ∧ L.val s = 0 at hz
  obtain ⟨K, f, nf, D, hD⟩ := L.property
  letI : Field K := f
  letI : NumberField K := nf
  apply line_of_cofinal_matches factors models cx D s hz.1
  rw [hD]
  exact hz.2

end Secondgen.Admission.OddURH.O01

end
