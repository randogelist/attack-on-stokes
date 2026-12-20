import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Recognition

/-!
# WX-03. The smallest complete level for a selected Dirichlet factor

When each object has a Dirichlet presentation, an arbitrary containing
list for a full cyclotomic field forces a list at the prescribed object's
own conductor. The residual problem permits other number fields.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open TheEndOfRH DirichletCharacter
open scoped Classical

variable {H : StripLFamily}

/-- No relation among the objects, and no closure under taking powers. -/
structure DirichletModel (H : StripLFamily) where
  label : H.Object → Label
  identify : ∀ L, StripMatch (H.value L) (label L).value

/-- All possible lists and orders of slots are allowed for a given field. -/
def AtLevel (H : StripLFamily) (L : H.Object) (n : ℕ) [NeZero n] : Prop :=
  ∃ (k : ℕ) (f : Fin k → H.Object), (∃ i, f i = L) ∧
    ∀ s, InCriticalStrip s → (∏ i, H.value (f i) s) = Cyclotomic.total n s

private theorem list_from_slots {L : H.Object} {n : ℕ} [NeZero n]
    (χ : DirichletCharacter ℂ n)
    (first : StripMatch (H.value L) (Cyclotomic.factor χ).value)
    (others : ∀ ψ : DirichletCharacter ℂ n, ψ ≠ χ →
      ∃ A : H.Object, StripMatch (H.value A) (Cyclotomic.factor ψ).value) :
    AtLevel H L n := by
  have slots : ∀ ψ : DirichletCharacter ℂ n, ∃ A : H.Object,
      (ψ = χ → A = L) ∧ StripMatch (H.value A) (Cyclotomic.factor ψ).value := by
    intro ψ
    by_cases he : ψ = χ
    · subst ψ
      exact ⟨L, fun _ => rfl, first⟩
    · obtain ⟨A, ha⟩ := others ψ he
      exact ⟨A, fun eq => (he eq).elim, ha⟩
  choose f hf using slots
  let e := Cyclotomic.listing n
  refine ⟨Fintype.card (DirichletCharacter ℂ n), fun i => f (e i),
    ⟨e.symm χ, (hf _).1 (e.apply_symm_apply χ)⟩, fun s hs => ?_⟩
  refine Eq.trans ?_ (Cyclotomic.listed_product n s).symm
  exact Finset.prod_congr rfl fun i _ =>
    (hf (e i)).2.eq (H.holomorphic (f (e i))) (Cyclotomic.regular _) hs

theorem LevelAt.realize {L : H.Object} (h : LevelAt H L) :
    ∃ (n : ℕ) (hn : NeZero n), @AtLevel H L n hn := by
  obtain ⟨n, hn, χ, first, others⟩ := h
  exact ⟨n, hn, list_from_slots χ first others⟩

namespace DirichletModel

variable (M : DirichletModel H) (L : H.Object)

theorem value {s : ℂ} (hs : InCriticalStrip s) : H.value L s = (M.label L).value s :=
  (M.identify L).eq (H.holomorphic L) (M.label L).regular hs

/-- A specified list can be checked solely at its moduli. -/
theorem test {k n : ℕ} [NeZero n] (f : Fin k → H.Object) :
    (∀ s, InCriticalStrip s → (∏ i, H.value (f i) s) = Cyclotomic.total n s) ↔
      Cyclotomic.Passes n (fun i => M.label (f i)) := by
  rw [← Cyclotomic.product_iff]
  have hh (s : ℂ) (hs : InCriticalStrip s) :
      (∏ i, H.value (f i) s) = ∏ i, (M.label (f i)).value s :=
    Finset.prod_congr rfl fun i _ => M.value (f i) hs
  exact ⟨fun h s hs => (hh s hs).symm.trans (h s hs), fun h s hs => (hh s hs).trans (h s hs)⟩

def Ready : Prop :=
  (M.label L).Full ∧ ∀ ψ : DirichletCharacter ℂ (M.label L).core.modulus,
    ∃ A : H.Object, (M.label A).Full ∧
      (M.label A).core = @Cyclotomic.factor _ (M.label L).core.nonzero ψ

/-- The designated slot forces conductor divisibility. Every character
of that conductor lifts to the larger level and hence has a selected slot. -/
theorem necessary {n : ℕ} [NeZero n] (h : AtLevel H L n) :
    (M.label L).core.modulus ∣ n ∧ M.Ready L := by
  obtain ⟨k, f, ⟨i, hi⟩, he⟩ := h
  obtain ⟨⟨e, heq⟩, hf⟩ := (M.test (n := n) f).mp he
  have slots (ψ : DirichletCharacter ℂ n) :
      ∃ A : H.Object, (M.label A).Full ∧ (M.label A).core = Cyclotomic.factor ψ := by
    let j := (Cyclotomic.listing n).symm ψ
    refine ⟨f (e j), hf _, (heq j).trans ?_⟩
    rw [show Cyclotomic.listing n j = ψ from (Cyclotomic.listing n).apply_symm_apply ψ]
  have hd : (M.label L).core.modulus ∣ n := by
    obtain ⟨j, hj⟩ := e.surjective i
    have hc : (M.label L).core = Cyclotomic.factor (Cyclotomic.listing n j) := by
      rw [← hi, ← hj]
      exact heq j
    rw [hc]
    exact (Cyclotomic.listing n j).conductor_dvd_level
  refine ⟨hd, ?_, ?_⟩
  · rw [← hi]
    exact hf i
  intro ψ
  let _ : NeZero (M.label L).core.modulus := (M.label L).core.nonzero
  obtain ⟨A, ha, hA⟩ := slots (changeLevel hd ψ)
  exact ⟨A, ha, hA.trans (Cyclotomic.factor_raise hd ψ)⟩

private theorem matches_core (h : (M.label L).Full) :
    StripMatch (H.value L) (M.label L).core.value :=
  match_of_strip fun _ hs => (M.value L hs).trans ((M.label L).value_of_full h (strip_avoids_pole hs))

theorem conductor_slots (h : M.Ready L) :
    letI : NeZero (M.label L).core.modulus := (M.label L).core.nonzero
    ∃ χ : DirichletCharacter ℂ (M.label L).core.modulus,
      StripMatch (H.value L) (Cyclotomic.factor χ).value ∧
      ∀ ψ : DirichletCharacter ℂ (M.label L).core.modulus, ψ ≠ χ →
        ∃ A : H.Object, StripMatch (H.value A) (Cyclotomic.factor ψ).value := by
  let _ : NeZero (M.label L).core.modulus := (M.label L).core.nonzero
  refine ⟨(M.label L).core.character, ?_, ?_⟩
  · rw [Cyclotomic.factor_self (M.label L).core]
    exact M.matches_core L h.1
  · intro ψ _
    obtain ⟨A, ha, he⟩ := h.2 ψ
    refine ⟨A, ?_⟩
    rw [← he]
    exact M.matches_core A ha

theorem level_iff : LevelAt H L ↔ M.Ready L := by
  constructor
  · intro h
    obtain ⟨n, hn, he⟩ := h.realize
    exact (M.necessary L he).2
  · intro h
    exact ⟨(M.label L).core.modulus, (M.label L).core.nonzero, M.conductor_slots L h⟩

theorem at_conductor (h : M.Ready L) :
    @AtLevel H L (M.label L).core.modulus (M.label L).core.nonzero := by
  let _ : NeZero (M.label L).core.modulus := (M.label L).core.nonzero
  obtain ⟨χ, first, others⟩ := M.conductor_slots L h
  exact list_from_slots χ first others

theorem minimal {n : ℕ} [NeZero n] (h : AtLevel H L n) :
    (M.label L).core.modulus ∣ n ∧
      @AtLevel H L (M.label L).core.modulus (M.label L).core.nonzero :=
  ⟨(M.necessary L h).1, M.at_conductor L (M.necessary L h).2⟩

/-- On failure of the conductor test the witness must differ on the
strip from every full cyclotomic zeta function, even at larger levels. -/
def OtherFields : Prop :=
  ∀ L : H.Object, (¬ ∃ d : LiteralDedekindValue,
    ∀ s, InCriticalStrip s → d.val s = H.value L s) → ¬ M.Ready L →
    ∃ (d : LiteralDedekindValue) (k : ℕ) (f : Fin k → H.Object),
      (∃ i, f i = L) ∧ (∀ s, InCriticalStrip s → d.val s = ∏ i, H.value (f i) s) ∧
      ∀ (n : ℕ) [NeZero n], ¬ ∀ s, InCriticalStrip s → d.val s = Cyclotomic.total n s

theorem outside_iff : OutsideLevels H ↔ M.OtherFields := by
  constructor
  · intro h L h1 hr
    obtain ⟨d, k, f, hf, he⟩ := h L h1 (fun hL => hr ((M.level_iff L).mp hL))
    refine ⟨d, k, f, hf, he, fun n hn hd => ?_⟩
    have ha : AtLevel H L n :=
      ⟨k, f, hf, fun s hs => (he s hs).symm.trans (hd s hs)⟩
    exact hr (M.necessary L ha).2
  · intro h L h1 hl
    obtain ⟨d, k, f, hf, he, _⟩ := h L h1 (fun hr => hl ((M.level_iff L).mpr hr))
    exact ⟨d, k, f, hf, he⟩

theorem literal_iff :
    (∃ P : FiniteHeckeDedekindProduct literalDedekindFamily H,
      ∀ d : LiteralDedekindValue, P.dedekindValue d = d.val) ↔ M.OtherFields :=
  (literal_iff_outside H).trans M.outside_iff

theorem of_ready (h : ∀ L, M.Ready L) : M.OtherFields :=
  fun L _ hr => (hr (h L)).elim

end DirichletModel

end Secondgen.Admission.OddURH.WX03

end
