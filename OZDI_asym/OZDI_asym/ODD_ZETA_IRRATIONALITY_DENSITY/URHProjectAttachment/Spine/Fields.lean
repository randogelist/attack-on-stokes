import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSelectedRealization.main
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSpine

/-!
# From selected Hecke rows to all-field continuation

A row can have a single exceptional point on Re s = 1. Its nonzero
principal-class residue pins that point to 1. This argument uses a
row for each field independently of the existence of a continuation.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.ProjectAttachment

open Filter LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open scoped Topology
open WX02.ClassTest SelectedRealization

theorem continuation_of_exact {H : StripLFamily} (v : Row H)
    {K : Type} [Field K] [NumberField K]
    (hl : Same v.coeff (WX01.idealCounts K)) :
    Nonempty (DedekindContinuation K) := by
  have hc : Same v.coeff (coefficient (1 : ClassCharacter K)) :=
    fun n hn => (hl n hn).trans (ideal_counts K n hn)
  obtain ⟨p, _, hol⟩ := v.regular
  have hp : p = 1 := by
    by_contra hn
    have hm : (1:ℂ) ∈ ({p}ᶜ : Set ℂ) := Ne.symm hn
    have ht : ContinuousAt v.standard 1 :=
      (hol.differentiableAt (isOpen_compl_singleton.mem_nhds hm)).continuousAt
    let D : Boundary v.standard := {
      T := v.standard
      B := fun _ => 1
      cont := ht
      diff := differentiableAt_const _
      right := fun _ _ => (one_mul _).symm
      strip := fun _ _ => (one_mul _).symm }
    have hz := D.cancel (v.scaled_tendsto hc)
    change (1:ℂ) * mainTerm (1 : ClassCharacter K) = 0 at hz
    rw [one_mul] at hz
    exact ((mainTerm_ne_zero_iff (1 : ClassCharacter K)).mpr rfl) hz
  subst p
  refine ⟨⟨v.standard, hol, ?_⟩⟩
  intro s hs
  exact (v.expansion s hs).LSeries_eq.symm.trans
    ((hc.expansion hs).LSeries_eq.trans (series_one K hs))

variable {A : Completions}

/-- The field quantifier has no continuation premise. -/
def AllIdealRows (r : Lifts A) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ L, Same (r L).row.coeff (WX01.idealCounts K)

theorem all_iff (r : Lifts A) :
    AllIdealRows r ↔ IdealRows r ∧ AllDedekindContinuationsExist := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro K f nf _
      exact h K
    intro K f nf
    obtain ⟨L, hl⟩ := h K
    exact continuation_of_exact (r L).row hl
  · rintro ⟨hi, e⟩ K f nf
    exact hi K (e K)

theorem all_iff_tests (r : Lifts A) :
    AllIdealRows r ↔ ∀ (K : Type) [Field K] [NumberField K],
      ∃ L, Approx K (r L).row.coeff ∧ Pass K (r L).row.coeff := by
  constructor
  · intro h K f nf
    obtain ⟨L, hl⟩ := h K
    exact ⟨L, (approx_iff K _).mpr hl⟩
  · intro h K f nf
    obtain ⟨L, hl⟩ := h K
    exact ⟨L, (approx_iff K _).mp hl⟩

/-- Convert exact coefficients back to the cleared value required by W18. -/
theorem rows_of_ideal (r : Lifts A) (hi : IdealRows r) : Rows r := by
  intro K f nf hK
  obtain ⟨L, hl⟩ := hi K hK
  have hc : Same (r L).row.coeff (coefficient (1 : ClassCharacter K)) :=
    fun n hn => (hl n hn).trans (ideal_counts K n hn)
  have hz := (r L).boundary.cancel ((r L).row.scaled_tendsto hc)
  exact ⟨L, ((approx_iff K _).mpr hl).1,
    (mul_eq_zero.mp hz).resolve_right ((mainTerm_ne_zero_iff (1 : ClassCharacter K)).mpr rfl)⟩

def AllFieldRows (r : Lifts A) (p : ∀ g, Polar (A g)) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ L, Approx K (r L).row.coeff ∧ ∃ i, (p (r L).g).B.loc i = 1

theorem all_fitted_iff (r : Lifts A) (p : ∀ g, Polar (A g))
    (hn : NoOne) : AllFieldRows r p ↔ AllIdealRows r := by
  constructor
  · intro h K f nf
    obtain ⟨L, ha, hp⟩ := h K
    exact ⟨L, ((r L).counts_iff_pole (p (r L).g) hn ha).mpr hp⟩
  · intro h K f nf
    obtain ⟨L, hl⟩ := h K
    have ha := ((approx_iff K _).mpr hl).1
    exact ⟨L, ha, ((r L).counts_iff_pole (p (r L).g) hn ha).mp hl⟩

#print axioms continuation_of_exact
#print axioms all_iff
#print axioms all_iff_tests
#print axioms rows_of_ideal
#print axioms all_fitted_iff

end Secondgen.Admission.OddURH.ProjectAttachment

end
