import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03BlockTest
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find

/-!
# WX-03. Shortest containing products with whole selected objects

The general constructor minimizes the number of selected objects.
At a common level the same minimum is the least element of an explicit
finite set of lengths. The field degree counts individual characters.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.BlockModel

open TheEndOfRH
open scoped Classical

variable {H : StripLFamily} (M : BlockModel H)

def Supply : Prop :=
  ∀ L : H.Object, ∃ (k : ℕ) (f : Fin k → H.Object), (∃ i, f i = L) ∧ M.Passes f

theorem supply_iff : M.Supply ↔ ∀ L : H.Object, ∃ k, AtLength H L k := by
  unfold Supply
  exact forall_congr' fun L => exists_congr fun _ => (M.length_iff L).symm

variable (h : M.Supply)

def minimum (L : H.Object) := Nat.find (M.supply_iff.mp h L)

theorem minimum_spec (L : H.Object) : AtLength H L (M.minimum h L) :=
  Nat.find_spec (M.supply_iff.mp h L)

theorem minimum_le (L : H.Object) {k : ℕ} (hk : AtLength H L k) : M.minimum h L ≤ k :=
  Nat.find_min' (M.supply_iff.mp h L) hk

def shortest : FiniteHeckeDedekindProduct literalDedekindFamily H where
  extension := fun L => Classical.choose (M.minimum_spec h L)
  dedekindValue := fun d => d.val
  count := M.minimum h
  factor := fun L => Classical.choose (Classical.choose_spec (M.minimum_spec h L))
  contains := fun L => (Classical.choose_spec (Classical.choose_spec (M.minimum_spec h L))).1
  product_identity := fun L => (Classical.choose_spec (Classical.choose_spec (M.minimum_spec h L))).2
  zero_readout := fun _ _ hs hz => ⟨hs, hz⟩

theorem shortest_le (L : H.Object)
    (P : FiniteHeckeDedekindProduct literalDedekindFamily H)
    (hp : ∀ d : LiteralDedekindValue, P.dedekindValue d = d.val) :
    (M.shortest h).count L ≤ P.count L :=
  M.minimum_le h L (provider_length P hp L)

theorem literal_iff :
    (∃ P : FiniteHeckeDedekindProduct literalDedekindFamily H,
      ∀ d : LiteralDedekindValue, P.dedekindValue d = d.val) ↔ M.Supply := by
  constructor
  · rintro ⟨P, hp⟩
    exact M.supply_iff.mpr fun L => ⟨P.count L, provider_length P hp L⟩
  · exact fun hs => ⟨M.shortest hs, fun _ => rfl⟩

variable {n : ℕ} [NeZero n] (hn : M.Fits n)

def Complete : Prop :=
  (∀ L, M.Good hn L) ∧
    ∀ B ∈ M.catalogue hn, (ExactCover.lengths (M.catalogue hn) B).Nonempty

theorem complete_iff : M.Complete hn ↔ M.Supply := by
  rw [M.supply_iff]
  constructor
  · rintro ⟨hall, hcat⟩ L
    have hb := (M.mem_catalogue hn).mpr ⟨L, hall L, rfl⟩
    obtain ⟨k, hk⟩ := hcat _ hb
    exact ⟨k, (M.length_test hn L).mpr ⟨hall L, hk⟩⟩
  · intro hs
    have hl (L : H.Object) : M.Good hn L ∧ (M.lengths hn L).Nonempty := by
      obtain ⟨k, hk⟩ := hs L
      obtain ⟨hg, hm⟩ := (M.length_test hn L).mp hk
      exact ⟨hg, k, hm⟩
    refine ⟨fun L => (hl L).1, fun B hb => ?_⟩
    obtain ⟨L, _, rfl⟩ := (M.mem_catalogue hn).mp hb
    exact (hl L).2

include h in
theorem nonempty_lengths (L : H.Object) : (M.lengths hn L).Nonempty :=
  ⟨_, ((M.length_test hn L).mp (M.minimum_spec h L)).2⟩

theorem count_eq_min (L : H.Object) :
    (M.shortest h).count L = (M.lengths hn L).min' (M.nonempty_lengths h hn L) := by
  obtain ⟨hg, hm⟩ := (M.length_test hn L).mp (M.minimum_spec h L)
  apply le_antisymm
  · exact M.minimum_le h L ((M.length_test hn L).mpr
      ⟨hg, Finset.min'_mem _ (M.nonempty_lengths h hn L)⟩)
  · exact Finset.min'_le _ _ hm

theorem literal_iff_complete :
    (∃ P : FiniteHeckeDedekindProduct literalDedekindFamily H,
      ∀ d : LiteralDedekindValue, P.dedekindValue d = d.val) ↔ M.Complete hn :=
  M.literal_iff.trans (M.complete_iff hn).symm

end Secondgen.Admission.OddURH.WX03.BlockModel

end
