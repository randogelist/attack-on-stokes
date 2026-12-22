import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindClassEndpoints
import TheEndOfRH.LiteratureRH.Descent.DedekindDegreeOne

/-! A class row with the ideal counts constructs its own continuation.
No Dedekind continuation is an input to the row recognition step. -/
set_option autoImplicit false
noncomputable section
namespace Secondgen.Admission.OddURH.WX02.ClassTest.Continuation
open Filter NumberField LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open TheEndOfRH.LiteratureRH TheEndOfRH.LiteratureRH.Descent
open scoped Topology

variable {H : StripLFamily} {K : Type} [Field K] [NumberField K]

theorem singular (r : Row H) (h : Same r.coeff (WX01.idealCounts K)) :
    ¬ ContinuousAt r.standard 1 := by
  intro hc
  have ha : Same r.coeff (coefficient (1 : ClassCharacter K)) :=
    fun n hn => (h n hn).trans (ideal_counts K n hn)
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt :
      ContinuousWithinAt (fun x : ℝ => (x : ℂ)) (Set.Ioi 1) 1).tendsto
  have hz : Tendsto (scaled r.standard) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    change Tendsto (fun x : ℝ => ((x : ℂ) - 1) * r.standard x) _ _
    simpa only [Function.comp_def, sub_self, zero_mul] using
      (ht.sub_const (1 : ℂ)).mul (hc.tendsto.comp ht)
  exact (mainTerm_ne_zero_iff (1 : ClassCharacter K)).mpr rfl
    (tendsto_nhds_unique (r.scaled_tendsto ha) hz)

theorem pole (r : Row H) (h : Same r.coeff (WX01.idealCounts K))
    {p : ℂ} (hd : DifferentiableOn ℂ r.standard ({p}ᶜ : Set ℂ)) : p = 1 := by
  by_contra hp
  have hm : (1 : ℂ) ∈ ({p}ᶜ : Set ℂ) := Ne.symm hp
  exact singular r h ((hd.differentiableAt (isOpen_compl_singleton.mem_nhds hm)).continuousAt)

def ofIdeal (r : Row H) (h : Same r.coeff (WX01.idealCounts K)) :
    DedekindContinuation K where
  value := r.standard
  holomorphic := by
    obtain ⟨p, _, hd⟩ := r.regular
    rwa [pole r h hd] at hd
  euler_agreement := by
    intro s hs
    have ha : Same r.coeff (coefficient (1 : ClassCharacter K)) :=
      fun n hn => (h n hn).trans (ideal_counts K n hn)
    exact (r.expansion s hs).LSeries_eq.symm.trans
      ((ha.expansion hs).LSeries_eq.trans (series_one K hs))

/-- The list may change its chosen index infinitely often. Only fields of
nontrivial class group require a separate sample inequality. -/
def Cofinal (H : StripLFamily) (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ (m : ℕ) (rows : Fin m → Row H), ∃ᶠ N : ℕ in atTop,
    ∃ i ∈ (Finset.univ : Finset (Fin m)), Fits K (rows i).coeff N ∧
      (classNumber K ≠ 1 → Pass K (rows i).coeff)

theorem cofinal_iff : Cofinal H K ↔ ∃ r : Row H, Same r.coeff (WX01.idealCounts K) := by
  constructor
  · rintro ⟨m, rows, hl⟩
    obtain ⟨i, _, hi⟩ := (frequently_exists_finset Finset.univ).mp hl
    have ha : Approx K (rows i).coeff := hi.mono fun _ hh => hh.1
    obtain ⟨_, _, hp⟩ := hi.exists
    refine ⟨rows i, (approx_iff K _).mp ⟨ha, ?_⟩⟩
    by_cases h1 : classNumber K = 1
    · exact pass_of_classNumber_one h1 ((approx_iff_member K _).mp ha)
    · exact hp h1
  · rintro ⟨r, hr⟩
    obtain ⟨ha, hp⟩ := (approx_iff K _).mpr hr
    refine ⟨1, fun _ => r, ?_⟩
    unfold Approx at ha
    exact ha.mono fun _ hn => ⟨0, Finset.mem_univ _, hn, fun _ => hp⟩

theorem exists_of_cofinal (h : Cofinal H K) : Nonempty (DedekindContinuation K) := by
  obtain ⟨r, hr⟩ := cofinal_iff.mp h
  exact ⟨ofIdeal r hr⟩

def EveryField (H : StripLFamily) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k], Cofinal H k

/-- State the exact cost of removing the guard in Supply. -/
theorem everyField_iff (H : StripLFamily) :
    EveryField H ↔ AllDedekindContinuationsExist ∧ Supply H := by
  constructor
  · intro h
    refine ⟨fun K _ _ => exists_of_cofinal (h K), ?_⟩
    intro K f nf _
    obtain ⟨r, hr⟩ := cofinal_iff.mp (h K)
    exact ⟨r, (checked_iff K _).mpr hr⟩
  · rintro ⟨hc, hs⟩ K f nf
    obtain ⟨r, hr⟩ := hs K (hc K)
    exact cofinal_iff.mpr ⟨r, (checked_iff K _).mp hr⟩

theorem trivial_iff :
    EveryField trivialHeckeSector ↔ AllDedekindContinuationsExist := by
  rw [everyField_iff]
  exact ⟨And.left, fun h => ⟨h, trivial_supply⟩⟩

theorem selected_iff (hu : UNIVERSAL_RH selectedUniversal) :
    CX_RH05 ↔ EveryField trivialHeckeSector :=
  (CanonicalProviders.selected_reductions hu).1.trans trivial_iff.symm

theorem selected_finite (h : EveryField selectedFamilies.finiteHecke)
    (hu : UNIVERSAL_RH selectedUniversal) :
    (CX_RH03 ∧ CX_RH04 ∧ CX_RH05) ∧ CX_RH06 selectedFamilies.finiteHecke := by
  obtain ⟨r, _⟩ := cofinal_iff.mp (h ℚ)
  exact ⟨CanonicalProviders.selected_dedekind ((everyField_iff _).mp h).1 hu,
    (CanonicalProviders.selected_reductions hu).2.1.mpr ⟨r.label⟩⟩

#print axioms ofIdeal
#print axioms cofinal_iff
#print axioms everyField_iff
#print axioms selected_iff
#print axioms selected_finite
end Secondgen.Admission.OddURH.WX02.ClassTest.Continuation
