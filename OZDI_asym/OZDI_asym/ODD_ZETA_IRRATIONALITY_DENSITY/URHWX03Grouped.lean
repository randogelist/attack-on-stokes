import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03ExactCover

/-!
# WX-03. Keeping the positions inside each selected factor

Separate injectivity within a block, injectivity of the list of
supports, and disjointness of different supports. All three are needed
when passing from indexed factors to a finite set of subsets.
-/

set_option autoImplicit false

namespace Secondgen.Admission.OddURH.WX03.ExactCover

variable {G : Type} [Group G] [DecidableEq G] {k m : ℕ} {r : Fin k → ℕ}

abbrev Positions (r : Fin k → ℕ) := Σ i : Fin k, Fin (r i)

def support {d : ℕ} (u : Fin d → G) : Finset G := Finset.univ.image u

omit [Group G] in
theorem mem_support {d : ℕ} {u : Fin d → G} {x : G} :
    x ∈ support u ↔ ∃ j, u j = x := by simp [support]

variable (a : ∀ i, Fin (r i) → G) (e : Fin m ≃ Positions r)

def blocks (i : Fin k) := support (a i)

def flat (l : Fin m) : G := a (e l).1 (e l).2

omit [Group G] [DecidableEq G] in
theorem flat_symm (i : Fin k) (j : Fin (r i)) :
    flat a e (e.symm ⟨i, j⟩) = a i j := by
  unfold flat
  rw [Equiv.apply_symm_apply]

theorem mem_union_iff {x : G} :
    x ∈ unionOf (listed (blocks a)) ↔ ∃ l, flat a e l = x := by
  rw [mem_unionOf]
  constructor
  · rintro ⟨B, hb, hx⟩
    obtain ⟨i, rfl⟩ := mem_listed.mp hb
    obtain ⟨j, rfl⟩ := mem_support.mp hx
    exact ⟨_, flat_symm a e i j⟩
  · rintro ⟨l, rfl⟩
    exact ⟨_, mem_listed.mpr ⟨(e l).1, rfl⟩, mem_support.mpr ⟨(e l).2, rfl⟩⟩

def Table (u : Fin m → G) : Prop :=
  0 < m ∧ Function.Injective u ∧ ∀ i j, ∃ l, u l = u i * (u j)⁻¹

private theorem position_eq (hi : Function.Injective (flat a e))
    {i j : Fin k} {s : Fin (r i)} {t : Fin (r j)} (h : a i s = a j t) :
    (⟨i, s⟩ : Positions r) = ⟨j, t⟩ :=
  e.symm.injective (hi ((flat_symm a e i s).trans (h.trans (flat_symm a e j t).symm)))

theorem grouped_iff (hr : ∀ i, 0 < r i) :
    Table (flat a e) ↔
      (∀ i, Function.Injective (a i)) ∧ Function.Injective (blocks a) ∧
      Exact (listed (blocks a)) := by
  have listed_mem (i : Fin k) : blocks a i ∈ listed (blocks a) := mem_listed.mpr ⟨i, rfl⟩
  have nonempty (i : Fin k) : (blocks a i).Nonempty :=
    ⟨_, mem_support.mpr ⟨⟨0, hr i⟩, rfl⟩⟩
  constructor
  · rintro ⟨hm, hi, hq⟩
    have uniqueBlock (i j : Fin k) (x : G) (hx : x ∈ blocks a i) (hy : x ∈ blocks a j) : i = j := by
      obtain ⟨s, hs⟩ := mem_support.mp hx
      obtain ⟨t, ht⟩ := mem_support.mp hy
      exact congrArg Sigma.fst (position_eq a e hi (hs.trans ht.symm))
    refine ⟨?_, ?_, ⟨_, listed_mem (e ⟨0, hm⟩).1⟩, ?_, ?_, ?_⟩
    · intro i s t h
      simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using position_eq a e hi h
    · intro i j h
      obtain ⟨x, hx⟩ := nonempty i
      exact uniqueBlock i j x hx (h ▸ hx)
    · intro B hb
      obtain ⟨i, rfl⟩ := mem_listed.mp hb
      exact nonempty i
    · intro B hb E he x hx hy
      obtain ⟨i, rfl⟩ := mem_listed.mp hb
      obtain ⟨j, rfl⟩ := mem_listed.mp he
      exact congrArg (blocks a) (uniqueBlock i j x hx hy)
    · intro x hx y hy
      obtain ⟨i, rfl⟩ := (mem_union_iff a e).mp hx
      obtain ⟨j, rfl⟩ := (mem_union_iff a e).mp hy
      exact (mem_union_iff a e).mpr (hq i j)
  · rintro ⟨hi, hb, ⟨B, hB⟩, _, disj, hq⟩
    obtain ⟨i, rfl⟩ := mem_listed.mp hB
    refine ⟨Nat.zero_lt_of_lt (e.symm ⟨i, ⟨0, hr i⟩⟩).isLt, ?_, ?_⟩
    · have inj : Function.Injective (fun t : Positions r => a t.1 t.2) := by
        rintro ⟨j, s⟩ ⟨l, t⟩ h
        change a j s = a l t at h
        have he : j = l := hb (disj _ (listed_mem j) _ (listed_mem l) (a l t)
          (mem_support.mpr ⟨s, h⟩) (mem_support.mpr ⟨t, rfl⟩))
        subst l
        rw [hi j h]
      exact inj.comp e.injective
    · intro j l
      exact (mem_union_iff a e).mp (hq _ ((mem_union_iff a e).mpr ⟨j, rfl⟩)
        _ ((mem_union_iff a e).mpr ⟨l, rfl⟩))

end Secondgen.Admission.OddURH.WX03.ExactCover
