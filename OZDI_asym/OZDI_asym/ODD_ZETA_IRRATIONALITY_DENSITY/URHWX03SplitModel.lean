import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03EulerRows
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03GaloisCapture
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Classification

/-!
# WX-03. The all-field criterion from splitting data

Over a common Galois field each object has a positive integral trace
at almost every completely split prime. A successful list then has a
specific degree. Its target embeds into the common field.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.EulerModel

open TheEndOfRH NumberField Descent
open scoped Classical

variable {H : StripLFamily} (M : EulerModel H)

def ConstantAt (B : Type) [Field B] [NumberField B] (L : H.Object) : Prop :=
  ∃ S : Finset Nat.Primes, ∀ p ∉ S, Split B p → (M.row L).coeff p.val = (M.width L : ℂ)

def Over (B : Type) [Field B] [NumberField B] : Prop := ∀ L, M.ConstantAt B L

variable {B : Type} [Field B] [NumberField B] [IsGalois ℚ B] (h : M.Over B)
    {k : ℕ} (f : Fin k → H.Object)

def weight := ∑ i, M.width (f i)

theorem length_le : k ≤ M.weight f := by
  have hp (i : Fin k) : 1 ≤ M.width (f i) := M.positive _
  simpa [weight] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)

omit [IsGalois ℚ B] in
theorem split_sum (hb : M.Over B) :
    ∃ S : Finset Nat.Primes, ∀ p ∉ S, Split B p →
      (M.total f).coeff p.val = (M.weight f : ℂ) := by
  choose S hs using fun i => hb (f i)
  refine ⟨Finset.univ.biUnion S, fun p hp hb => ?_⟩
  rw [M.total_coeff, weight, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i hi => hs i p
    (fun hx => hp (Finset.mem_biUnion.mpr ⟨i, hi, hx⟩)) hb

include h in
theorem target {K : Type} [Field K] [NumberField K]
    (he : (M.total f).coeff = fieldRow K) :
    M.weight f = Module.finrank ℚ K ∧ Nonempty (K →ₐ[ℚ] B) := by
  obtain ⟨S, hs⟩ := M.split_sum f h
  rw [he] at hs
  exact capture_of_split K B S hs

def Hits (B : Type) [Field B] [NumberField B] {k : ℕ} (f : Fin k → H.Object) : Prop :=
  ∃ F : IntermediateField ℚ B, (M.total f).coeff = fieldRow F

theorem hits_iff (B : Type) [Field B] [NumberField B] :
    M.Hits B f ↔ ∃ F : IntermediateField ℚ B, ∀ m, IsPrimePow m →
      (∑ i, (M.row (f i)).coeff m) = fieldRow F m := by
  unfold Hits
  apply exists_congr
  intro F
  constructor
  · intro he m _
    exact (M.total_coeff f m).symm.trans (congrFun he m)
  · intro hh
    funext m
    by_cases hm : IsPrimePow m
    · exact (M.total_coeff f m).trans (hh m hm)
    · rw [(M.total f).support m hm, row_support F hm]

theorem literal_of_hits {B : Type} [Field B] [NumberField B] (hp : M.Hits B f) :
    ∃ d : LiteralDedekindValue, ∀ s, InCriticalStrip s → d.val s = ∏ i, H.value (f i) s := by
  obtain ⟨F, he⟩ := hp
  obtain ⟨D, hD⟩ := (M.fixed_iff f F).mpr he
  exact ⟨D.toLiteralValue, hD⟩

include h in
theorem test :
    (∃ d : LiteralDedekindValue, ∀ s, InCriticalStrip s → d.val s = ∏ i, H.value (f i) s) ↔
      M.Hits B f := by
  refine ⟨?_, M.literal_of_hits f⟩
  rintro ⟨d, hd⟩
  obtain ⟨K, fk, nk, D, he⟩ := d.property
  let _ : Field K := fk
  let _ : NumberField K := nk
  have hn := (M.fixed_iff f K).mp ⟨D, fun s hs => (congrFun he s).trans (hd s hs)⟩
  obtain ⟨e⟩ := (M.target h f hn).2
  exact ⟨e.fieldRange, hn.trans (row_congr e.equivFieldRange)⟩

include h in
theorem bound (hp : M.Hits B f) :
    M.weight f ∣ Module.finrank ℚ B ∧ k ≤ Module.finrank ℚ B := by
  obtain ⟨F, he⟩ := hp
  have hd : M.weight f ∣ Module.finrank ℚ B := by
    rw [(M.target h f he).1]
    exact Module.finrank_dvd_finrank_right ℚ F B
  exact ⟨hd, (M.length_le f).trans (Nat.le_of_dvd Module.finrank_pos hd)⟩

include h in
theorem length_iff (L : H.Object) :
    AtLength H L k ↔ ∃ g : Fin k → H.Object, (∃ i, g i = L) ∧ M.Hits B g := by
  constructor
  · rintro ⟨d, g, hg, he⟩
    exact ⟨g, hg, (M.test h g).mp ⟨d, he⟩⟩
  · rintro ⟨g, hg, hh⟩
    obtain ⟨d, he⟩ := M.literal_of_hits g hh
    exact ⟨d, g, hg, he⟩

end Secondgen.Admission.OddURH.WX03.EulerModel

end
