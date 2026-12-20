import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03SplitProvider
import Mathlib.Data.Finset.Lattice.Fold

/-!
# WX-03. Finite rejections and a uniform stabilization theorem

At an arbitrary cutoff all genuine lengths survive. Increasing the
cutoff can only remove lengths. A single cutoff works for every
object once the set of coefficient rows is finite.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.EulerModel

open TheEndOfRH Descent Probes
open scoped Classical

variable {H : StripLFamily} (M : EulerModel H) {B : Type} [Field B] [NumberField B]
    [IsGalois ℚ B] (h : M.Over B) (hf : M.FiniteRows) {S T : Finset ℕ}
    (L : H.Object) {k : ℕ}

include h in
theorem survives (hk : AtLength H L k) : k ∈ M.preview hf B S L := by
  obtain ⟨f, hi, hh⟩ := (M.length_iff h L).mp hk
  refine (M.mem_preview h hf L).mpr ⟨(M.bound h f hh).2, f, hi, ?_⟩
  obtain ⟨F, he⟩ := hh
  exact ⟨F, (M.target h f he).1, congrArg (sample S) he⟩

include h in
theorem antitone (hst : S ⊆ T) : M.preview hf B T L ⊆ M.preview hf B S L := by
  intro j hj
  obtain ⟨hb, f, hi, F, hw, he⟩ := (M.mem_preview h hf L).mp hj
  refine (M.mem_preview h hf L).mpr ⟨hb, f, hi, F, hw, ?_⟩
  funext m
  exact congrFun he ⟨m.val, hst m.property⟩

def through (n : ℕ) := (Finset.range (n + 1)).filter IsPrimePow

include h in
theorem stabilizes :
    ∃ b : ℕ, ∀ t ≥ b, ∀ A k, k ∈ M.preview hf B (through t) A ↔ AtLength H A k := by
  obtain ⟨U, hp, _, hs⟩ := M.probe_bound B hf
  refine ⟨U.sup id, fun t ht A j => ?_⟩
  have hu : U ⊆ through t := by
    intro m hm
    have hl : m ≤ U.sup id := Finset.le_sup (f := id) hm
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hl.trans ht)), hp m hm⟩
  exact ⟨fun hj => (M.mem_exact h hf hs A).mp (M.antitone h hf A hu hj),
    M.survives h hf A⟩

include h in
theorem prefix_iff :
    AtLength H L k ↔ ∀ n, k ∈ M.preview hf B (through n) L := by
  obtain ⟨b, hb⟩ := M.stabilizes h hf
  exact ⟨fun hk _ => M.survives h hf L hk, fun hs => (hb b le_rfl L k).mp (hs b)⟩

include h in
theorem rejection_iff :
    ¬ ListsExist H ↔ ∃ n L, M.preview hf B (through n) L = ∅ := by
  constructor
  · intro hn
    obtain ⟨b, hb⟩ := M.stabilizes h hf
    obtain ⟨A, ha⟩ := not_forall.mp (show ¬ ∀ A, ∃ k, AtLength H A k from hn)
    refine ⟨b, A, Finset.eq_empty_iff_forall_notMem.mpr fun j hj => ?_⟩
    exact ha ⟨j, (hb b le_rfl A j).mp hj⟩
  · rintro ⟨n, A, he⟩ p
    have hm := M.survives h hf A (S := through n) (p.spec A)
    rw [he] at hm
    exact Finset.notMem_empty _ hm

end Secondgen.Admission.OddURH.WX03.EulerModel

end
