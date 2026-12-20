import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Unique
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Shortest

/-!
# WX-03. Classification of literal products for Dirichlet-labelled families

The target may range over all literal Dedekind values. A proposed list
has a finite character test. For a designated object, representation of
its primitive powers is necessary and sufficient, and its character
order is the least possible count.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open TheEndOfRH

def AtLength (H : StripLFamily) (L : H.Object) (k : ℕ) : Prop :=
  ∃ (d : LiteralDedekindValue) (f : Fin k → H.Object), (∃ i, f i = L) ∧
    ∀ s, InCriticalStrip s → d.val s = ∏ i, H.value (f i) s

variable {H : StripLFamily} {k : ℕ}

theorem provider_length (P : FiniteHeckeDedekindProduct literalDedekindFamily H)
    (hp : ∀ d : LiteralDedekindValue, P.dedekindValue d = d.val) (L : H.Object) :
    AtLength H L (P.count L) :=
  ⟨P.extension L, P.factor L, P.contains L, fun s hs =>
    (congrFun (hp (P.extension L)) s).symm.trans (P.product_identity L s hs)⟩

namespace DirichletModel

variable (M : DirichletModel H) (L : H.Object)

def labels (f : Fin k → H.Object) : Fin k → Label := fun i => M.label (f i)

private theorem product_eq (f : Fin k → H.Object) {s : ℂ} (hs : InCriticalStrip s) :
    (∏ i, H.value (f i) s) = ∏ i, (M.labels f i).value s :=
  Finset.prod_congr rfl fun i _ => M.value (f i) hs

theorem test_literal (f : Fin k → H.Object) :
    (∃ d : LiteralDedekindValue, ∀ s, InCriticalStrip s → d.val s = ∏ i, H.value (f i) s) ↔
      Descent.Table (M.labels f) (Descent.divides_level (M.labels f)) := by
  rw [← Descent.table_iff]
  constructor
  · rintro ⟨d, h⟩
    exact ⟨d, fun s hs => ((h s hs).trans (M.product_eq f hs)).symm⟩
  · rintro ⟨d, h⟩
    exact ⟨d, fun s hs => ((M.product_eq f hs).trans (h s hs)).symm⟩

/-- This equivalence preserves the length and the occurrence of L. -/
theorem length_iff :
    AtLength H L k ↔ ∃ f : Fin k → H.Object, (∃ i, f i = L) ∧
      Descent.Table (M.labels f) (Descent.divides_level (M.labels f)) := by
  constructor
  · rintro ⟨d, f, hf, he⟩
    exact ⟨f, hf, (M.test_literal f).mp ⟨d, he⟩⟩
  · rintro ⟨f, hf, ht⟩
    obtain ⟨d, he⟩ := (M.test_literal f).mpr ht
    exact ⟨d, f, hf, he⟩

theorem literal_forces (h : AtLength H L k) :
    M.PowerReady L ∧ orderOf (M.label L).core.character ∣ k ∧
      orderOf (M.label L).core.character ≤ k := by
  obtain ⟨d, f, hf, he⟩ := h
  have hm : Descent.Matches (M.labels f) d.val :=
    fun s hs => ((he s hs).trans (M.product_eq f hs)).symm
  obtain ⟨X, hx⟩ := Descent.capture _ (Descent.divides_level (M.labels f)) d hm
  have hl : SubgroupList H L X k := ⟨f, hf, fun s hs => (he s hs).symm.trans (hx s hs)⟩
  obtain ⟨_, hd, hr⟩ := M.forced X L hl
  obtain ⟨i, _⟩ := hf
  exact ⟨hr, hd, Nat.le_of_dvd (Nat.zero_lt_of_lt i.isLt) hd⟩

theorem literalList_iff : LiteralList H L ↔ M.PowerReady L := by
  constructor
  · rintro ⟨d, k, f, hf, he⟩
    exact (M.literal_forces L (k := k) ⟨d, f, hf, he⟩).1
  · let _ : NeZero (M.label L).core.modulus := (M.label L).core.nonzero
    exact fun hr => (M.at_order L hr).literalList

theorem least (hr : M.PowerReady L) :
    IsLeast {k | AtLength H L k} (orderOf (M.label L).core.character) := by
  refine ⟨?_, fun k hk => (M.literal_forces L hk).2.2⟩
  obtain ⟨f, hf, he⟩ := M.at_order L hr
  exact ⟨M.powerField L, f, hf, fun s hs => (he s hs).symm⟩

theorem literal_iff_ready :
    (∃ P : FiniteHeckeDedekindProduct literalDedekindFamily H,
      ∀ d : LiteralDedekindValue, P.dedekindValue d = d.val) ↔ ∀ L, M.PowerReady L := by
  constructor
  · rintro ⟨P, hp⟩ L
    exact (M.literal_forces L (provider_length P hp L)).1
  · exact fun h => ⟨M.shortestProduct h, fun _ => rfl⟩

theorem beyond_iff_ready : M.BeyondSubfields ↔ ∀ L, M.PowerReady L :=
  M.literal_iff_beyond.symm.trans M.literal_iff_ready

theorem shortest_all (h : ∀ L, M.PowerReady L)
    (P : FiniteHeckeDedekindProduct literalDedekindFamily H)
    (hp : ∀ d : LiteralDedekindValue, P.dedekindValue d = d.val) :
    (M.shortestProduct h).count L ∣ P.count L ∧ (M.shortestProduct h).count L ≤ P.count L :=
  (M.literal_forces L (provider_length P hp L)).2

def Tables : Prop :=
  ∀ L : H.Object, ∃ (k : ℕ) (f : Fin k → H.Object), (∃ i, f i = L) ∧
    Descent.Table (M.labels f) (Descent.divides_level (M.labels f))

theorem tables_iff : M.Tables ↔ ∀ L, M.PowerReady L := by
  constructor
  · intro h L
    obtain ⟨k, hk⟩ := h L
    exact (M.literal_forces L ((M.length_iff L).mpr hk)).1
  · intro h L
    exact ⟨orderOf (M.label L).core.character, (M.length_iff L).mp (M.least L (h L)).1⟩

end DirichletModel

end Secondgen.Admission.OddURH.WX03

end
