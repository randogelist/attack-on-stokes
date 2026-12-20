import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03SubfieldTest

/-!
# WX-03. The shortest containing list among all subgroup targets

Allow the level and the intermediate field to vary. One successful
list supplies exactly the matches needed for the cyclic subgroup at
the generator's own conductor. The remaining literal task excludes
every function agreeing with a subgroup product on the strip.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.DirichletModel

open TheEndOfRH
open scoped Classical

variable {H : StripLFamily} (M : DirichletModel H) (L : H.Object)

theorem ready_implies_power (h : M.Ready L) : M.PowerReady L :=
  ⟨h.1, fun ψ _ => h.2 ψ⟩

private theorem full_match (h : (M.label L).Full) :
    StripMatch (H.value L) (M.label L).core.value :=
  match_of_strip fun _ hs => (M.value L hs).trans ((M.label L).value_of_full h (strip_avoids_pole hs))

private theorem power_matches (h : M.PowerReady L) :
    letI : NeZero (M.label L).core.modulus := (M.label L).core.nonzero
    StripMatch (H.value L) (Cyclotomic.factor (M.label L).core.character).value ∧
      ∀ ψ ∈ Subgroup.zpowers (M.label L).core.character, ψ ≠ (M.label L).core.character →
        ∃ A : H.Object, StripMatch (H.value A) (Cyclotomic.factor ψ).value := by
  let _ : NeZero (M.label L).core.modulus := (M.label L).core.nonzero
  constructor
  · rw [Cyclotomic.factor_self (M.label L).core]
    exact M.full_match L h.1
  · intro ψ hψ _
    obtain ⟨A, ha, he⟩ := h.2 ψ hψ
    rw [← he]
    exact ⟨A, M.full_match A ha⟩

theorem at_order (h : M.PowerReady L) :
    @SubgroupList H L (M.label L).core.modulus (M.label L).core.nonzero
      (Subgroup.zpowers (M.label L).core.character) (orderOf (M.label L).core.character) := by
  let _ : NeZero (M.label L).core.modulus := (M.label L).core.nonzero
  obtain ⟨first, others⟩ := M.power_matches L h
  exact list_of_powers (M.label L).core.character first others

theorem power_iff : PowerAt H L ↔ M.PowerReady L := by
  constructor
  · intro h
    obtain ⟨n, hn, χ, hχ⟩ := h.realize
    exact (M.forced (Subgroup.zpowers χ) L hχ).2.2
  · intro h
    exact ⟨_, (M.label L).core.nonzero, (M.label L).core.character, M.power_matches L h⟩

theorem subgroup_iff :
    (∃ (n : ℕ) (hn : NeZero n) (X : Subgroup (DirichletCharacter ℂ n)) (k : ℕ),
      @SubgroupList H L n hn X k) ↔ M.PowerReady L := by
  constructor
  · rintro ⟨n, hn, X, k, hk⟩
    exact (M.forced X L hk).2.2
  · intro h
    exact ⟨_, (M.label L).core.nonzero, _, _, M.at_order L h⟩

theorem shortest {n k : ℕ} [NeZero n] {X : Subgroup (DirichletCharacter ℂ n)}
    (h : SubgroupList H L X k) :
    (M.label L).core.modulus ∣ n ∧ orderOf (M.label L).core.character ∣ k ∧
      orderOf (M.label L).core.character ≤ k ∧
      @SubgroupList H L (M.label L).core.modulus (M.label L).core.nonzero
        (Subgroup.zpowers (M.label L).core.character) (orderOf (M.label L).core.character) := by
  obtain ⟨hd, hk, hr⟩ := M.forced X L h
  obtain ⟨_, ⟨i, _⟩, _⟩ := h
  exact ⟨hd, hk, Nat.le_of_dvd (Nat.zero_lt_of_lt i.isLt) hk, M.at_order L hr⟩

def BeyondSubfields : Prop :=
  ∀ L : H.Object, (¬ ∃ d : LiteralDedekindValue,
    ∀ s, InCriticalStrip s → d.val s = H.value L s) → ¬ M.PowerReady L →
    ∃ (d : LiteralDedekindValue) (k : ℕ) (f : Fin k → H.Object),
      (∃ i, f i = L) ∧ (∀ s, InCriticalStrip s → d.val s = ∏ i, H.value (f i) s) ∧
      ∀ (n : ℕ) [NeZero n] (X : Subgroup (DirichletCharacter ℂ n)),
        ¬ ∀ s, InCriticalStrip s → d.val s = Abelian.total X s

theorem beyond_iff : OutsidePowers H ↔ M.BeyondSubfields := by
  constructor
  · intro h L h1 hr
    obtain ⟨d, k, f, hf, he⟩ := h L h1 (fun hp => hr ((M.power_iff L).mp hp))
    refine ⟨d, k, f, hf, he, fun n hn X hx => ?_⟩
    have hl : SubgroupList H L X k :=
      ⟨f, hf, fun s hs => (he s hs).symm.trans (hx s hs)⟩
    exact hr (M.forced X L hl).2.2
  · intro h L h1 hp
    obtain ⟨d, k, f, hf, he, _⟩ := h L h1 (fun hr => hp ((M.power_iff L).mpr hr))
    exact ⟨d, k, f, hf, he⟩

theorem literal_iff_beyond :
    (∃ P : FiniteHeckeDedekindProduct literalDedekindFamily H,
      ∀ d : LiteralDedekindValue, P.dedekindValue d = d.val) ↔ M.BeyondSubfields :=
  (literal_iff_powers H).trans M.beyond_iff

theorem of_powers (h : ∀ L, M.PowerReady L) : M.BeyondSubfields :=
  fun L _ hr => (hr (h L)).elim

/-- Choose only the list. The field, the reading and the length are
specified before the choice and remain visible in the provider. -/
def powerField : LiteralDedekindValue :=
  @Abelian.literal (M.label L).core.modulus (M.label L).core.nonzero
    (Subgroup.zpowers (M.label L).core.character)

def shortestProduct (h : ∀ L, M.PowerReady L) :
    FiniteHeckeDedekindProduct literalDedekindFamily H where
  extension := M.powerField
  dedekindValue := fun d => d.val
  count := fun L => orderOf (M.label L).core.character
  factor := fun L => Classical.choose (M.at_order L (h L))
  contains := fun L => (Classical.choose_spec (M.at_order L (h L))).1
  product_identity := fun L s hs => ((Classical.choose_spec (M.at_order L (h L))).2 s hs).symm
  zero_readout := fun _ _ hs hz => ⟨hs, hz⟩

theorem count_dvd (h : ∀ L, M.PowerReady L) {n k : ℕ} [NeZero n]
    {X : Subgroup (DirichletCharacter ℂ n)} (hx : SubgroupList H L X k) :
    (M.shortestProduct h).count L ∣ k :=
  (M.shortest L hx).2.1

end Secondgen.Admission.OddURH.WX03.DirichletModel

end
