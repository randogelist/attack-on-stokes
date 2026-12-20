import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03SplitSpectrum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find

/-!
# WX-03. From a successful search to a literal provider

Minimize the count in the selected family itself. All models and
all sufficient choices of indices recover the same set of lengths.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open TheEndOfRH
open scoped Classical

def ListsExist (H : StripLFamily) : Prop := ∀ L, ∃ k, AtLength H L k

namespace ListsExist

variable {H : StripLFamily} (p : ListsExist H)

def least (L : H.Object) := Nat.find (p L)

theorem spec (L : H.Object) : AtLength H L (p.least L) := Nat.find_spec (p L)

theorem minimal (L : H.Object) {k : ℕ} (h : AtLength H L k) : p.least L ≤ k :=
  Nat.find_min' (p L) h

def shortest : FiniteHeckeDedekindProduct literalDedekindFamily H where
  extension L := Classical.choose (p.spec L)
  dedekindValue d := d.val
  count := p.least
  factor L := Classical.choose (Classical.choose_spec (p.spec L))
  contains L := (Classical.choose_spec (Classical.choose_spec (p.spec L))).1
  product_identity L := (Classical.choose_spec (Classical.choose_spec (p.spec L))).2
  zero_readout _ _ hs hz := ⟨hs, hz⟩

theorem shortest_le (L : H.Object)
    (Q : FiniteHeckeDedekindProduct literalDedekindFamily H)
    (hq : ∀ d : LiteralDedekindValue, Q.dedekindValue d = d.val) :
    p.shortest.count L ≤ Q.count L :=
  p.minimal L (provider_length Q hq L)

theorem literal_iff :
    (∃ Q : FiniteHeckeDedekindProduct literalDedekindFamily H,
      ∀ d : LiteralDedekindValue, Q.dedekindValue d = d.val) ↔ ListsExist H := by
  constructor
  · rintro ⟨Q, hq⟩ L
    exact ⟨_, provider_length Q hq L⟩
  · exact fun h => ⟨h.shortest, fun _ => rfl⟩

end ListsExist

namespace EulerModel

variable {H : StripLFamily} (M : EulerModel H)

def Covers (B : Type) [Field B] [NumberField B] : Prop :=
  ∀ L, ∃ (k : ℕ) (f : Fin k → H.Object), (∃ i, f i = L) ∧ M.Hits B f

variable {B : Type} [Field B] [NumberField B] [IsGalois ℚ B] (h : M.Over B)
    (hf : M.FiniteRows) {S : Finset ℕ} (hs : M.Sufficient B S)

include h in
theorem covers_iff : M.Covers B ↔ ListsExist H :=
  forall_congr' fun L => exists_congr fun _ => (M.length_iff h L).symm

include h hs in
theorem complete_iff :
    (∀ L, (M.preview hf B S L).Nonempty) ↔ ListsExist H :=
  forall_congr' fun L => exists_congr fun _ => M.mem_exact h hf hs L

include h hs in
theorem literal_iff :
    (∃ Q : FiniteHeckeDedekindProduct literalDedekindFamily H,
      ∀ d : LiteralDedekindValue, Q.dedekindValue d = d.val) ↔
      ∀ L, (M.preview hf B S L).Nonempty :=
  ListsExist.literal_iff.trans (M.complete_iff h hf hs).symm

include h hs in
theorem count_min (p : ListsExist H) (L : H.Object) :
    IsLeast (↑(M.preview hf B S L) : Set ℕ) (p.shortest.count L) := by
  exact ⟨(M.mem_exact h hf hs L).mpr (p.spec L),
    fun _ hk => p.minimal L ((M.mem_exact h hf hs L).mp hk)⟩

include h hs in
theorem spectrum_eq (N : EulerModel H) {T : Type} [Field T] [NumberField T] [IsGalois ℚ T]
    (ht : N.Over T) (hg : N.FiniteRows) {U : Finset ℕ} (hu : N.Sufficient T U) (L : H.Object) :
    M.preview hf B S L = N.preview hg T U L := by
  ext k
  rw [M.mem_exact h hf hs L, N.mem_exact ht hg hu L]

end EulerModel

end Secondgen.Admission.OddURH.WX03

end
