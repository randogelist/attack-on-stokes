import TheEndOfRH.GL2LitSymClassical.main

set_option autoImplicit false
noncomputable section

namespace R07GL2.LitSym

open GrandRHGL12.Arithmetic R07GL2.GoodEuler GL2Mismatch Filter
open scoped NumberField Classical

universe u
variable {K : Type u} [Field K] [NumberField K]
variable {D : Parameters K}

def outputExps (D : Parameters K) (d : ℕ) (A : D.Isobaric d) (v : Place K) : Set ℝ :=
  D.exponents v d (D.component d A v)

def symExps (D : Parameters K) (π : CuspTwo K) (n : ℕ) (v : Place K) : Set ℝ :=
  D.exponents v (n+1) (D.symPower v n (D.source π v))

/-- The shift of each global constituent can be used at every place.
There is no predicate for unitary isobaric sums in this inequality. -/
def Spread (D : Parameters K) : Prop :=
  ∀ d (A : D.Isobaric d) (v w : Place K) x, x ∈ outputExps D d A v →
    ∃ y ∈ outputExps D d A w, x < y + 1/2

structure Centres (D : Parameters K) where
  shifts : ∀ d, D.Isobaric d → Set ℝ
  upper : ∀ d A v x, x ∈ outputExps D d A v →
    ∃ s ∈ shifts d A, x < s + 1/2
  realized : ∀ d A s, s ∈ shifts d A → ∀ w,
    ∃ y ∈ outputExps D d A w, s ≤ y

theorem Centres.spread (C : Centres D) : Spread D := by
  intro d A v w x hx
  obtain ⟨s, hs, hlt⟩ := C.upper d A v x hx
  obtain ⟨y, hy, hle⟩ := C.realized d A s hs w
  exact ⟨y, hy, by linarith only [hlt, hle]⟩

/-- A nonempty local list with its dimension-weighted mean equal to the
global shift suffices. Repeat an exponent according to its dimension. -/
theorem realized_of_mean {S : Set ℝ} {s : ℝ} {m : ℕ} (a : Fin (m+1) → ℝ)
    (ha : ∀ i, a i ∈ S) (hm : ∑ i, (a i - s) = 0) : ∃ y ∈ S, s ≤ y := by
  by_contra hn
  have hlt : ∀ i ∈ (Finset.univ : Finset (Fin (m+1))), a i - s < 0 := by
    intro i _
    exact sub_neg.mpr (lt_of_not_ge fun h => hn ⟨a i, ha i, h⟩)
  have hneg : ∑ i, (a i - s) < 0 := Finset.sum_neg hlt Finset.univ_nonempty
  exact hneg.ne hm

/-- Recover the short interface from the earlier block interface.
The field Blocks.unshifted is unused. -/
def Blocks.centres (B : Blocks D) : Centres D where
  shifts := B.shifts
  upper := by
    intro d A v x hx
    obtain ⟨s, hs, y, hy, he⟩ := (B.support d A v x).mp hx
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (B.bounded d A s hs v y hy)
    refine ⟨s, hs, ?_⟩
    rcases he with he | he <;> linarith only [he, hlo, hhi]
  realized := by
    intro d A s hs w
    obtain ⟨y, hy⟩ := B.present d A s hs w
    rcases le_total 0 y with h | h
    · exact ⟨s+y, (B.support d A w _).mpr ⟨s, hs, y, hy, Or.inl rfl⟩,
        le_add_of_nonneg_right h⟩
    · exact ⟨s-y, (B.support d A w _).mpr ⟨s, hs, y, hy, Or.inr rfl⟩,
        by linarith only [h]⟩

theorem Blocks.spread (B : Blocks D) : Spread D := B.centres.spread

end R07GL2.LitSym
end
