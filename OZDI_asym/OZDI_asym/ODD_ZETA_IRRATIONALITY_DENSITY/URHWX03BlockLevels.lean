import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03BlockFinite
import Mathlib.Data.Nat.Factorial.Basic

/-!
# WX-03. A sequence of finite catalogues for unbounded levels

Keep all objects whose original moduli divide n. A literal list is
finite and therefore occurs in one such subfamily. Along the factorial
levels every realized length eventually persists, and the least length
stabilizes as soon as one shortest list is available.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.BlockModel

open TheEndOfRH
open scoped Classical

variable {H : StripLFamily} (M : BlockModel H)

def allowed (n : ℕ) (L : H.Object) : Prop := ∀ j, (M.labels L j).q ∣ n

def part (n : ℕ) : StripLFamily where
  Object := {L : H.Object // M.allowed n L}
  value L := H.value L.val
  holomorphic L := H.holomorphic L.val
  nonzero L := H.nonzero L.val

def restrictTo (n : ℕ) : BlockModel (M.part n) where
  width := fun L : {A : H.Object // M.allowed n A} => M.width L.val
  pos := fun L : {A : H.Object // M.allowed n A} => M.pos L.val
  labels := fun L : {A : H.Object // M.allowed n A} => M.labels L.val
  identify := fun L : {A : H.Object // M.allowed n A} => M.identify L.val

theorem fits_part (n : ℕ) : (M.restrictTo n).Fits n :=
  fun L : {A : H.Object // M.allowed n A} => L.property

def atLevel (n : ℕ) (L : H.Object) : Finset ℕ :=
  if hn : n ≠ 0 then
    letI : NeZero n := ⟨hn⟩
    if h : M.allowed n L then (M.restrictTo n).spectrum (M.fits_part n) ⟨L, h⟩ else ∅
  else ∅

variable {k n : ℕ} (L : H.Object)

theorem mem_atLevel :
    k ∈ M.atLevel n L ↔ n ≠ 0 ∧
      ∃ (d : LiteralDedekindValue) (f : Fin k → H.Object), (∃ i, f i = L) ∧
        (∀ i, M.allowed n (f i)) ∧ ∀ s, InCriticalStrip s → d.val s = ∏ i, H.value (f i) s := by
  constructor
  · intro hk
    by_cases hn : n ≠ 0
    · let _ : NeZero n := ⟨hn⟩
      by_cases hL : M.allowed n L
      · simp only [atLevel, dif_pos hn, dif_pos hL] at hk
        obtain ⟨d, g, ⟨i, hi⟩, he⟩ :=
          ((M.restrictTo n).mem_spectrum (M.fits_part n) ⟨L, hL⟩).mp hk
        change Fin k → {A : H.Object // M.allowed n A} at g
        exact ⟨hn, d, fun j => (g j).val, ⟨i, congrArg Subtype.val hi⟩, fun j => (g j).property, he⟩
      · simp [atLevel, hn, hL] at hk
    · simp [atLevel, hn] at hk
  · rintro ⟨hn, d, f, ⟨i, hi⟩, hf, he⟩
    let _ : NeZero n := ⟨hn⟩
    have hL : M.allowed n L := hi ▸ hf i
    simp only [atLevel, dif_pos hn, dif_pos hL]
    exact ((M.restrictTo n).mem_spectrum (M.fits_part n) ⟨L, hL⟩).mpr
      ⟨d, fun j => ⟨f j, hf j⟩, ⟨i, Subtype.ext hi⟩, he⟩

theorem monotone {m : ℕ} (hm : m ≠ 0) (hd : n ∣ m) : M.atLevel n L ⊆ M.atLevel m L := by
  intro j hj
  obtain ⟨_, d, f, hi, hf, he⟩ := (M.mem_atLevel L).mp hj
  exact (M.mem_atLevel L).mpr ⟨hm, d, f, hi, fun i t => (hf i t).trans hd, he⟩

theorem length_at_iff : AtLength H L k ↔ ∃ n, k ∈ M.atLevel n L := by
  constructor
  · rintro ⟨d, f, hi, he⟩
    let b := fun i => Descent.level (M.labels (f i))
    have hb : (∏ i, b i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
      (Descent.level_neZero (M.labels (f i))).out
    refine ⟨_, (M.mem_atLevel L).mpr ⟨hb, d, f, hi, fun i j => ?_, he⟩⟩
    exact (Descent.divides_level (M.labels (f i)) j).trans (Finset.dvd_prod_of_mem b (Finset.mem_univ i))
  · rintro ⟨n, hk⟩
    obtain ⟨_, d, f, hi, _, he⟩ := (M.mem_atLevel L).mp hk
    exact ⟨d, f, hi, he⟩

theorem persistent :
    AtLength H L k ↔ ∃ b : ℕ, ∀ t ≥ b, k ∈ M.atLevel t.factorial L := by
  rw [M.length_at_iff L]
  constructor
  · rintro ⟨n, hk⟩
    have hn := ((M.mem_atLevel L).mp hk).1
    exact ⟨n, fun t ht => M.monotone L (Nat.factorial_ne_zero t)
      (Nat.dvd_factorial (Nat.pos_of_ne_zero hn) ht) hk⟩
  · rintro ⟨b, hb⟩
    exact ⟨_, hb b le_rfl⟩

def Stages : Prop := ∀ L, ∃ t : ℕ, (M.atLevel t.factorial L).Nonempty

theorem stages_iff : M.Stages ↔ M.Supply := by
  rw [M.supply_iff]
  constructor
  · intro h A
    obtain ⟨t, k, hk⟩ := h A
    exact ⟨k, (M.length_at_iff A).mpr ⟨t.factorial, hk⟩⟩
  · intro h A
    obtain ⟨k, hk⟩ := h A
    obtain ⟨b, hb⟩ := (M.persistent A).mp hk
    exact ⟨b, k, hb b le_rfl⟩

theorem stabilizes (h : M.Supply) :
    ∃ b : ℕ, ∀ t ≥ b, IsLeast (↑(M.atLevel t.factorial L) : Set ℕ) ((M.shortest h).count L) := by
  obtain ⟨b, hb⟩ := (M.persistent L).mp (M.minimum_spec h L)
  refine ⟨b, fun t ht => ⟨hb t ht, ?_⟩⟩
  intro j hj
  exact M.minimum_le h L ((M.length_at_iff L).mpr ⟨t.factorial, hj⟩)

end Secondgen.Admission.OddURH.WX03.BlockModel

end
