import FRONTIER10C.BorelCH.Spine.Statements

namespace FRONTIER10C.BorelCH

set_option autoImplicit false

/-- At most the first uncountable cardinal many forbidden successors. -/
def Thin {I : Type} (s : Set I) : Prop :=
  Cardinal.mk s ≤ Cardinal.aleph 1

theorem thin_union {I J : Type} (hJ : Cardinal.mk J ≤ Cardinal.aleph 1)
    (s : J → Set I) (hs : ∀ j, Thin (s j)) : Thin (⋃ j, s j) := by
  unfold Thin at hs ⊢
  calc
    _ ≤ Cardinal.sum (fun j => Cardinal.mk ↥(s j)) :=
      Cardinal.mk_iUnion_le_sum_mk (f := s)
    _ ≤ Cardinal.sum (fun _ : J => Cardinal.aleph 1) :=
      Cardinal.sum_le_sum _ _ hs
    _ = Cardinal.mk J * Cardinal.aleph 1 := Cardinal.sum_const' _ _
    _ ≤ Cardinal.aleph 1 * Cardinal.aleph 1 := mul_le_mul' hJ le_rfl
    _ = Cardinal.aleph 1 := Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph 1)

theorem nat_le_one : Cardinal.mk ℕ ≤ Cardinal.aleph 1 := by
  rw [Cardinal.mk_nat]
  exact Cardinal.aleph0_le_aleph 1

theorem outside_thin {I : Type} (hI : Cardinal.mk I = Cardinal.aleph 2)
    {s : Set I} (hs : Thin s) : ∃ a : I, a ∉ s := by
  by_contra h
  have hu : s = Set.univ := Set.eq_univ_of_forall fun a =>
    Classical.byContradiction fun ha => h ⟨a, ha⟩
  unfold Thin at hs
  rw [hu, Cardinal.mk_univ, hI, ← one_add_one_eq_two, ← Cardinal.succ_aleph] at hs
  exact (Order.lt_succ _).not_ge hs

theorem large_embedding {I : Type} (hI : Cardinal.mk I = Cardinal.aleph 2)
    {s : Set I} (hs : ¬ Thin s) :
    ∃ f : I → I, Function.Injective f ∧ ∀ a, f a ∈ s := by
  unfold Thin at hs
  have hcard : Cardinal.mk I ≤ Cardinal.mk s := by
    rw [hI, ← one_add_one_eq_two, ← Cardinal.succ_aleph]
    exact Order.succ_le_of_lt (lt_of_not_ge hs)
  obtain ⟨e⟩ := (Cardinal.le_def I ↥s).mp hcard
  exact ⟨fun a => (e a).1, fun _ _ h => e.injective (Subtype.ext h), fun a => (e a).2⟩

end FRONTIER10C.BorelCH
