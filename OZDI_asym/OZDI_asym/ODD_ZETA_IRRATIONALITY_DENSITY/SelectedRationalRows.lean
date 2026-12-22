import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSelectedRealization.Spine.URHSelectedRealization
import TheEndOfRH.LiteratureRH.Descent.CarrierObstruction
import TheEndOfRH.LiteratureRH.Descent.DedekindDegreeOne

/-! Exact ideal rows force the pole without any zero law. Over a field of
class number one, cofinal fits suffice. The selected labels are never changed. -/
set_option autoImplicit false
noncomputable section
namespace Secondgen.Admission.OddURH.SelectedRealization.RationalRows
open Filter NumberField LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open TheEndOfRH.LiteratureRH TheEndOfRH.LiteratureRH.Descent
open WX02.ClassTest

variable {K : Type} [Field K] [NumberField K] {A : Completions} {L : Label}

theorem one_iff (hK : classNumber K = 1) (a : ℕ → ℂ) :
    Approx K a ↔ Same a (WX01.idealCounts K) := by
  refine ⟨fun h => (approx_iff K a).mp ⟨h, ?_⟩, fun h => ((approx_iff K a).mpr h).1⟩
  exact pass_of_classNumber_one hK ((approx_iff_member K a).mp h)

/-- The positive residue already gives a root and the exact first-order identity.
The completed function is allowed to vanish at one here. -/
theorem first_order (r : Lift A L) (hs : Same r.row.coeff (WX01.idealCounts K)) :
    r.B 1 = 0 ∧ r.T 1 = deriv r.B 1 * (dedekindZeta_residue K : ℂ) := by
  have hc : Same r.row.coeff (coefficient (1 : ClassCharacter K)) :=
    fun n hn => (hs n hn).trans (ideal_counts K n hn)
  have hl := r.row.scaled_tendsto hc
  have hn := (mainTerm_ne_zero_iff (1 : ClassCharacter K)).mpr rfl
  have hz : r.B 1 = 0 := (mul_eq_zero.mp (r.boundary.cancel hl)).resolve_right hn
  rw [← mainTerm_one K]
  exact ⟨hz, r.boundary.first_order hz hl⟩

theorem fields_of_ideal (r : Lifts A) (p : ∀ g, Polar (A g)) (h : IdealRows r) :
    FieldRows r p := by
  intro K f nf hK
  obtain ⟨L, hs⟩ := h K hK
  exact ⟨L, ((approx_iff K _).mpr hs).1,
    ((r L).root_iff (p (r L).g)).mp (first_order (r L) hs).1⟩

/-- Only fields of class number greater than one need an extra point test. -/
theorem reduced_iff (r : Lifts A) : IdealRows r ↔
    ∀ (K : Type) [Field K] [NumberField K], Nonempty (DedekindContinuation K) →
      ∃ L, Approx K (r L).row.coeff ∧ (classNumber K ≠ 1 → Pass K (r L).row.coeff) := by
  constructor
  · intro h K f nf hK
    obtain ⟨L, hs⟩ := h K hK
    obtain ⟨ha, hp⟩ := (approx_iff K _).mpr hs
    exact ⟨L, ha, fun _ => hp⟩
  · intro h K f nf hK
    obtain ⟨L, ha, hp⟩ := h K hK
    by_cases h1 : classNumber K = 1
    · exact ⟨L, (one_iff h1 _).mp ha⟩
    · exact ⟨L, (approx_iff K _).mp ⟨ha, hp h1⟩⟩

/-- A fixed finite list may switch labels as accuracy increases. -/
theorem finite_fits (hK : classNumber K = 1) (r : Lifts A)
    {m : ℕ} (d : Fin m → Label)
    (h : ∃ᶠ N : ℕ in atTop, ∃ i ∈ (Finset.univ : Finset (Fin m)),
      Fits K (r (d i)).row.coeff N) :
    ∃ i, Same (r (d i)).row.coeff (WX01.idealCounts K) ∧ (r (d i)).B 1 = 0 := by
  obtain ⟨i, _, hi⟩ := (frequently_exists_finset Finset.univ).mp h
  have hs := (one_iff hK (r (d i)).row.coeff).mp hi
  exact ⟨i, hs, (first_order (r (d i)) hs).1⟩

theorem rational (r : Lift A L) (ha : Approx ℚ r.row.coeff) (p : Polar (A r.g)) :
    Same r.row.coeff (WX01.idealCounts ℚ) ∧ ∃ i, p.B.loc i = 1 := by
  have hs := (one_iff Rat.classNumber_eq _).mp ha
  exact ⟨hs, (r.root_iff p).mp (first_order r hs).1⟩

theorem simple (r : Lift A L) (hs : Same r.row.coeff (WX01.idealCounts K))
    (hu : UNIVERSAL_RH selectedUniversal) : deriv r.B 1 ≠ 0 := by
  have ht : r.T 1 ≠ 0 := by
    refine mul_ne_zero (r.unit 1 (by norm_num)) ?_
    intro h
    have e := (CarrierObstruction.selectedLaws hu).2.2 r.g 1 (((A r.g).marks 1).mpr h)
    norm_num at e
  exact left_ne_zero_of_mul (ne_of_eq_of_ne (first_order r hs).2.symm ht)

theorem selected (r : Lifts A) (h : IdealRows r) (hu : UNIVERSAL_RH selectedUniversal) :
    CX_RH10 selectedFamilies.hecke ∧ CX_RH18 selectedFamilies.grand := by
  obtain ⟨L, _⟩ := h ℚ ⟨DedekindDegreeOne.continuation (K := ℚ) (by simp)⟩
  have hred := CanonicalProviders.selected_reductions hu
  exact ⟨hred.2.2.1.mpr ⟨L⟩, hred.2.2.2.mpr ⟨(r L).g⟩⟩

#print axioms first_order
#print axioms fields_of_ideal
#print axioms reduced_iff
#print axioms finite_fits
#print axioms rational
#print axioms simple
#print axioms selected
end Secondgen.Admission.OddURH.SelectedRealization.RationalRows
