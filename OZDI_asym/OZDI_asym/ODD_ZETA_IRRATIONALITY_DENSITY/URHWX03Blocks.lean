import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Classification
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Grouped
import Mathlib.Data.Fintype.BigOperators

/-!
# WX-03. Selected functions represented by finite Dirichlet products

An object occupies one selected slot regardless of its number of
Dirichlet factors. There is no common level assumption in this file.
Each object may have its own moduli and its own strip match.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open TheEndOfRH

structure BlockModel (H : StripLFamily) where
  width : H.Object → ℕ
  pos : ∀ L, 0 < width L
  labels : ∀ L, Fin (width L) → Label
  identify : ∀ L, StripMatch (H.value L) (fun s => ∏ j, (labels L j).value s)

variable {H : StripLFamily}

def DirichletModel.asBlocks (M : DirichletModel H) : BlockModel H where
  width _ := 1
  pos _ := Nat.one_pos
  labels L _ := M.label L
  identify L := match_of_strip fun s hs => by
    rw [Fin.prod_univ_one]
    exact M.value L hs

namespace BlockModel

variable (M : BlockModel H)

theorem value (L : H.Object) {s : ℂ} (hs : InCriticalStrip s) :
    H.value L s = ∏ j, (M.labels L j).value s :=
  (M.identify L).eq (H.holomorphic L)
    (DifferentiableOn.fun_finsetProd fun j _ => (M.labels L j).regular) hs

theorem width_eq (N : BlockModel H) (L : H.Object) : M.width L = N.width L :=
  Lists.length_eq (M.labels L) (N.labels L) fun _ hs =>
    (M.value L hs).symm.trans (N.value L hs)

theorem single_iff : Nonempty (DirichletModel H) ↔ ∀ L, M.width L = 1 := by
  constructor
  · rintro ⟨N⟩ L
    exact M.width_eq N.asBlocks L
  · intro h
    refine ⟨⟨fun L => M.labels L ⟨0, M.pos L⟩, fun L => match_of_strip fun s hs => ?_⟩⟩
    rw [M.value L hs]
    have hall (j : Fin (M.width L)) : j = ⟨0, M.pos L⟩ := by
      apply Fin.ext
      have hj : j.val < 1 := lt_of_lt_of_eq j.isLt (h L)
      exact Nat.le_zero.mp (Nat.le_of_lt_succ hj)
    rw [Finset.prod_eq_single (⟨0, M.pos L⟩ : Fin (M.width L))]
    · intro j _ hj
      exact (hj (hall j)).elim
    · simp

variable {k : ℕ} (f : Fin k → H.Object)

abbrev Slots := ExactCover.Positions (fun i => M.width (f i))

def orderSlots : Fin (Fintype.card (M.Slots f)) ≃ M.Slots f :=
  (Fintype.equivFin _).symm

def flat (t : Fin (Fintype.card (M.Slots f))) : Label :=
  M.labels (f (M.orderSlots f t).1) (M.orderSlots f t).2

theorem size : Fintype.card (M.Slots f) = ∑ i, M.width (f i) := by
  simp only [Slots, ExactCover.Positions, Fintype.card_sigma, Fintype.card_fin]

theorem flatten_product (s : ℂ) :
    (∏ i, ∏ j, (M.labels (f i) j).value s) = ∏ t, (M.flat f t).value s := by
  calc
    _ = ∏ p : M.Slots f, (M.labels (f p.1) p.2).value s :=
      (Fintype.prod_sigma' (fun i j => (M.labels (f i) j).value s)).symm
    _ = _ := (Fintype.prod_equiv (M.orderSlots f) (fun t => (M.flat f t).value s)
      (fun p => (M.labels (f p.1) p.2).value s) fun _ => rfl).symm

theorem product_eq {s : ℂ} (hs : InCriticalStrip s) :
    (∏ i, H.value (f i) s) = ∏ t, (M.flat f t).value s :=
  (Finset.prod_congr rfl fun i _ => M.value (f i) hs).trans (M.flatten_product f s)

def Passes : Prop := Descent.Table (M.flat f) (Descent.divides_level (M.flat f))

theorem test :
    (∃ d : LiteralDedekindValue, ∀ s, InCriticalStrip s → d.val s = ∏ i, H.value (f i) s) ↔
      M.Passes f := by
  rw [Passes, ← Descent.table_iff]
  constructor
  · rintro ⟨d, h⟩
    exact ⟨d, fun s hs => ((h s hs).trans (M.product_eq f hs)).symm⟩
  · rintro ⟨d, h⟩
    exact ⟨d, fun s hs => ((M.product_eq f hs).trans (h s hs)).symm⟩

theorem length_iff (L : H.Object) :
    AtLength H L k ↔ ∃ g : Fin k → H.Object, (∃ i, g i = L) ∧ M.Passes g := by
  constructor
  · rintro ⟨d, g, hg, he⟩
    exact ⟨g, hg, (M.test g).mp ⟨d, he⟩⟩
  · rintro ⟨g, hg, ht⟩
    obtain ⟨d, he⟩ := (M.test g).mpr ht
    exact ⟨d, g, hg, he⟩

theorem field_degree {K : Type} [Field K] [NumberField K] (D : DedekindContinuation K)
    (h : ∀ s, InCriticalStrip s → D.value s = ∏ i, H.value (f i) s) :
    Module.finrank ℚ K = (∑ i, M.width (f i)) ∧ IsAbelianGalois ℚ K := by
  have hm : Descent.Matches (M.flat f) D.value :=
    fun s hs => ((h s hs).trans (M.product_eq f hs)).symm
  have hd := (Descent.field_of_list _ (Descent.divides_level (M.flat f)) D hm).1
  exact ⟨hd.symm.trans (M.size f), Descent.abelian _ D hm⟩

end BlockModel

end Secondgen.Admission.OddURH.WX03

end
