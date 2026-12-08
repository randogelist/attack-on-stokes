import MasterPackage.QualitativeMixedPatternTransport_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.ExactPrimeWordEdges

open LanglandsAssembly
open ChallengerDefinitions ArithmeticSpecialisations
open FiniteLocalObstruction MixedPrimeCompositePatterns
open QualitativeFiniteWitnessMaster QualitativeMixedPatternTransport

/-!
SOURCE ONLY — UNCOMPILED.
A finite admissible set of desired shifts can be realized as the exact
prime support in a bounded translated interval. In particular every
positive even gap occurs cofinally between consecutive primes under
Dickson. The stronger qualitative master is another sufficient input.
The converse from Polignac to Dickson is NOT asserted.
-/

def shiftForm (h : ℕ) : AffineForm := ⟨1,h⟩

@[simp] theorem shiftForm_eval (h n : ℕ) :
    (shiftForm h).eval n = n+h := by simp [shiftForm, AffineForm.eval]

def excludedShiftForms (H : ShiftPattern) (D : ℕ) : List AffineForm :=
  ((Finset.range (D+1)).filter (fun h => h ∉ H.shifts)).toList.map shiftForm

theorem shiftForm_mem (H : ShiftPattern) (h : ℕ) (hh : h ∈ H.shifts) :
    shiftForm h ∈ H.toAffineSystem.forms := by
  exact Finset.mem_image.mpr ⟨h,hh,rfl⟩

theorem excludedShiftForms_slopes (H : ShiftPattern) (D : ℕ) :
    ∀ K ∈ excludedShiftForms H D, 0 < K.slope := by
  intro K hK
  unfold excludedShiftForms at hK
  obtain ⟨h, _, rfl⟩ := List.mem_map.mp hK
  norm_num [shiftForm]

theorem excludedShiftForms_separated (H : ShiftPattern) (D : ℕ) :
    ∀ K ∈ excludedShiftForms H D, SeparatedFrom H.toAffineSystem K := by
  classical
  intro K hK
  unfold excludedShiftForms at hK
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hK
  have hFin : h ∈ (Finset.range (D+1)).filter (fun j => j ∉ H.shifts) := by
    simpa using hh
  have hnot := (Finset.mem_filter.mp hFin).2
  intro L hL he
  change L ∈ H.shifts.image (fun a => (⟨1,a⟩ : AffineForm)) at hL
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hL
  have hh' : h = a := by simpa [shiftForm] using he
  apply hnot
  rw [hh']
  exact ha

def ExactPrimeWordAt (H : ShiftPattern) (D n : ℕ) : Prop :=
  ∀ h : ℕ, h ≤ D → ((n+h).Prime ↔ h ∈ H.shifts)

theorem EXACT_PRIME_WORD_OF_MIXED_LAW
    (hMixed : MixedPatternLaw) (H : ShiftPattern) (D R : ℕ)
    (hne : H.Nonempty) (hadm : H.Admissible) :
    ∃ n : ℕ, R ≤ n ∧ ExactPrimeWordAt H D n := by
  classical
  obtain ⟨n, hn, hPrime, hNo⟩ := hMixed H.toAffineSystem
    (shiftPattern_eligible H hne hadm) (excludedShiftForms H D)
    (excludedShiftForms_slopes H D) (excludedShiftForms_separated H D) R
  refine ⟨n, hn, ?_⟩
  intro h hh
  constructor
  · intro hp
    by_contra hnot
    have hmem : shiftForm h ∈ excludedShiftForms H D := by
      unfold excludedShiftForms
      apply List.mem_map.mpr
      refine ⟨h, ?_, rfl⟩
      have hf : h ∈ (Finset.range (D+1)).filter (fun a => a ∉ H.shifts) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnot⟩
      simpa using hf
    exact hNo _ hmem (by simpa only [shiftForm_eval] using hp)
  · intro hm
    simpa only [shiftForm_eval] using hPrime (shiftForm h) (shiftForm_mem H h hm)

theorem DICKSON_TO_EXACT_PRIME_WORDS
    (hD : FiniteAffineSystem.DicksonConjecture)
    (H : ShiftPattern) (D R : ℕ) (hne : H.Nonempty) (hadm : H.Admissible) :
    ∃ n : ℕ, R ≤ n ∧ ExactPrimeWordAt H D n :=
  EXACT_PRIME_WORD_OF_MIXED_LAW (MIXED_PATTERN_LAW_OF_DICKSON hD) H D R hne hadm

/-- A word with adjacent selected shifts yields a literal consecutive gap. -/
def ConsecutivePrimePairAt (n d : ℕ) : Prop :=
  n.Prime ∧ (n+d).Prime ∧
    ∀ j : ℕ, 0 < j → j < d → ¬ (n+j).Prime

theorem consecutive_pair_of_exact_word
    (H : ShiftPattern) (D n a b : ℕ)
    (hWord : ExactPrimeWordAt H D n) (ha : a ∈ H.shifts)
    (hb : b ∈ H.shifts) (hab : a < b) (hbD : b ≤ D)
    (hAdjacent : ∀ t : ℕ, a < t → t < b → t ∉ H.shifts) :
    ConsecutivePrimePairAt (n+a) (b-a) := by
  refine ⟨(hWord a (by omega)).mpr ha, ?_, ?_⟩
  · have he : n+a+(b-a) = n+b := by omega
    rw [he]
    exact (hWord b hbD).mpr hb
  · intro j hj hjb hp
    have hAj : a < a+j := by omega
    have hJb : a+j < b := by omega
    have hNot := hAdjacent (a+j) hAj hJb
    apply hNot
    apply (hWord (a+j) (by omega)).mp
    simpa only [Nat.add_assoc] using hp

/-- Elementary pair eligibility for every positive even gap. This proof
depends only on the finite obstruction layer, not a correlation asymptotic. -/
theorem even_pair_admissible (d : ℕ) (he : 2 ∣ d) :
    (pairPattern d).Admissible := by
  classical
  let S := (pairPattern d).toAffineSystem
  have hPrim : PrimitiveForms S := by
    intro L hL
    change L ∈ ({0,d} : Finset ℕ).image (fun a => (⟨1,a⟩ : AffineForm)) at hL
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hL
    simp
  have hCard : S.forms.card ≤ 2 := by
    change (({0,d} : Finset ℕ).image (fun a => (⟨1,a⟩ : AffineForm))).card ≤ 2
    apply Finset.card_image_le.trans
    by_cases hd : d = 0
    · simp [hd]
    · have hne : (0 : ℕ) ≠ d := Ne.symm hd
      simp [hne]
  change S.Admissible
  intro p hp
  by_cases hp2 : p = 2
  · subst p
    refine ⟨1, by decide, ?_⟩
    intro L hL
    change L ∈ ({0,d} : Finset ℕ).image (fun a => (⟨1,a⟩ : AffineForm)) at hL
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hL
    have hh : a = 0 ∨ a = d := by simpa using ha
    obtain hd | hd := hh
    · simp [AffineForm.eval, hd]
    · have hz : d % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp he
      simp only [AffineForm.eval, one_mul, hd]
      omega
  · exact avoiding_residue_of_card_lt_prime S hPrim p hp
      (hCard.trans_lt (by have := hp.two_le; omega))

/-- Polignac's conjecture in literal positive-even-gap form. -/
def ConsecutiveEvenGapLaw : Prop :=
  ∀ d : ℕ, 0 < d → 2 ∣ d →
    ∀ R : ℕ, ∃ n : ℕ, R ≤ n ∧ ConsecutivePrimePairAt n d

theorem DICKSON_TO_POLIGNAC_CONSECUTIVE_GAPS
    (hD : FiniteAffineSystem.DicksonConjecture) : ConsecutiveEvenGapLaw := by
  intro d hd he R
  have hne : (pairPattern d).Nonempty := by
    simp [pairPattern, ShiftPattern.Nonempty]
  obtain ⟨n, hn, hWord⟩ := DICKSON_TO_EXACT_PRIME_WORDS hD
    (pairPattern d) d R hne (even_pair_admissible d he)
  refine ⟨n, hn, ?_, ?_, ?_⟩
  · simpa only [add_zero] using
      (hWord 0 (Nat.zero_le _)).mpr (by simp [pairPattern])
  · exact (hWord d le_rfl).mpr (by simp [pairPattern])
  · intro j hj hjd hp
    have hmem := (hWord j hjd.le).mp hp
    have hj' : j = 0 ∨ j = d := by simpa [pairPattern] using hmem
    omega

theorem QUALITATIVE_MASTER_TO_POLIGNAC
    (U : UniversalCompletedLFamily) (h : QualitativeFiniteSmallness U) :
    ConsecutiveEvenGapLaw :=
  DICKSON_TO_POLIGNAC_CONSECUTIVE_GAPS
    (QUALITATIVE_FINITE_SMALLNESS_TO_DICKSON U h)

#print axioms EXACT_PRIME_WORD_OF_MIXED_LAW
#print axioms consecutive_pair_of_exact_word
#print axioms even_pair_admissible
#print axioms DICKSON_TO_POLIGNAC_CONSECUTIVE_GAPS
#print axioms QUALITATIVE_MASTER_TO_POLIGNAC

end MasterPackage.ExactPrimeWordEdges
