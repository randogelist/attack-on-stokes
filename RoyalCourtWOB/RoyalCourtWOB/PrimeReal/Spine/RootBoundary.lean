import RoyalCourtWOB.PrimeReal.Spine.Patterns
import RoyalCourtWOB.PrimeReal.Spine.LowerBound

/-! Compare the universal difference bound to a concrete prime support.
We also distinguish membership of a support from its scalar mass. -/
namespace RoyalCourtWOB.PrimeReal

open scoped Classical
noncomputable section
set_option autoImplicit false

theorem ReserveIndices.range_one {e : ℕ → ℕ} (h : ReserveIndices e)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ B ⊆ Set.range e, mass B = t := by
  obtain ⟨hw,hc⟩ := h.filling
  let c := fun n => (weight (e n) : ℝ)
  refine ⟨e '' fill c (fun _ => t), ?_, ?_⟩
  · rintro _ ⟨n,_,rfl⟩
    exact ⟨n,rfl⟩
  · rw [mass_image h.increasing.injective]
    exact BX33_range hw ht.1 (ht.2.trans hc)

namespace Layout

variable (p : Layout)

def reserved : Set ℕ := Set.range p.marker ∪ Set.range p.filler

theorem splits (A : Set ℕ) :
    mass (p.free '' A) +
      mass (p.marker '' A ∪ p.filler '' fill p.w (p.estimate A)) = 1/2 := by
  have hd : Disjoint (p.free '' A)
      (p.marker '' A ∪ p.filler '' fill p.w (p.estimate A)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n,_,rfl⟩ (⟨j,_,h⟩ | ⟨j,_,h⟩)
    · exact p.distinct n j h.symm
    · exact p.free_away n j h.symm
  rw [← mass_union hd, ← Set.union_assoc]
  exact p.half A

theorem lower (X : ℕ) (hX : 0 < X) :
    1 ≤ 2 * (tailCap X : ℝ) * 3^(reserveThrough p.reserved X).card := by
  apply BX34_mass (Set.range p.free) p.reserved (1/2) hX
  · intro A ha
    let B := p.free ⁻¹' A
    have e : p.free '' B = A := Set.image_preimage_eq_of_subset ha
    refine ⟨p.marker '' B ∪ p.filler '' fill p.w (p.estimate B), ?_, ?_⟩
    · rintro _ (⟨i,_,rfl⟩ | ⟨i,_,rfl⟩)
      · exact Or.inl ⟨i,rfl⟩
      · exact Or.inr ⟨i,rfl⟩
    · simpa only [e] using p.splits B
  · intro y hy
    obtain ⟨E,hE,hm⟩ := p.reserve.range_one hy
    refine ⟨∅,Set.empty_subset _,E,fun _ he => Or.inr (hE he),?_⟩
    have hzero : mass ∅ = 0 := by simp [mass,term]
    rw [hzero,zero_add,hm]

end Layout

def blockEnd (k : ℕ) : ℕ := 2^50 * 16^k

def blockBudget (G : Set ℕ) : Prop :=
  ∀ k, ((Finset.Ioc (blockEnd k) (blockEnd (k+1))).filter
    (fun r => r ∈ G)).card ≤ 2^17 + 1

/-- A linear cost in the base-sixteen block index. -/
theorem BX34_upper {G : Set ℕ} (h : blockBudget G) (k X : ℕ) (hx : X ≤ blockEnd k) :
    (reserveThrough G X).card ≤ (2^50+1) + k*(2^17+1) := by
  have bound (j : ℕ) :
      (reserveThrough G (blockEnd j)).card ≤ (2^50+1) + j*(2^17+1) := by
    induction j with
    | zero =>
      have hle := Finset.card_filter_le (Finset.range (blockEnd 0 + 1)) (fun r => r ∈ G)
      simpa only [reserveThrough,blockEnd,pow_zero,mul_one,Finset.card_range,
        zero_mul,add_zero] using hle
    | succ j ih =>
      let band := (Finset.Ioc (blockEnd j) (blockEnd (j+1))).filter (fun r => r ∈ G)
      have sub : reserveThrough G (blockEnd (j+1)) ⊆
          reserveThrough G (blockEnd j) ∪ band := by
        intro r hr
        obtain ⟨hr,hm⟩ := Finset.mem_filter.mp hr
        rw [Finset.mem_range] at hr
        by_cases hc : r ≤ blockEnd j
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hc),hm⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
            ⟨Finset.mem_Ioc.mpr ⟨lt_of_not_ge hc,Nat.le_of_lt_succ hr⟩,hm⟩))
      refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans ?_)
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact Nat.add_le_add ih (h j)
  refine le_trans (Finset.card_le_card ?_) (bound k)
  intro r hr
  obtain ⟨hr,hm⟩ := Finset.mem_filter.mp hr
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (lt_of_lt_of_le (Finset.mem_range.mp hr) (Nat.succ_le_succ hx)),hm⟩

private theorem split_one {U : Family} (hu : Ultra U) (hr : U {r | Root r})
    {e : ℕ → ℕ} (he : ReserveIndices e) (hbad : ¬ U (Set.range e))
    (hsmall : ∀ r, Root r → r ∉ Set.range e → 2^50 < r) :
    ∃ A B : Set ℕ, (∀ r ∈ A, Root r) ∧ (∀ r ∈ B, Root r) ∧
      mass A = 1/2 ∧ mass B = 1/2 ∧ U A ∧ ¬ U B := by
  let D := {r | Root r} ∩ (Set.range e)ᶜ
  have hd : U D := hu.both hr ((hu.dichotomy _).resolve_left hbad)
  obtain ⟨hl,hh⟩ := mass_small (E := D) (fun r h => hsmall r h.1 h.2)
  obtain ⟨E,heE,hE⟩ := he.range_one (t := 1/2-mass D) ⟨by linarith, by linarith⟩
  obtain ⟨B,hbB,hB⟩ := he.range_one (t := 1/2) ⟨by norm_num, by norm_num⟩
  have roots : ∀ r ∈ Set.range e, Root r := by
    rintro _ ⟨i,rfl⟩
    exact he.roots i
  have hdis : Disjoint D E := Set.disjoint_left.mpr fun _ h h' => h.2 (heE h')
  refine ⟨D ∪ E,B,?_,fun r h => roots r (hbB h),?_,hB,
    hu.up hd (fun _ hx => Or.inl hx),fun h => hbad (hu.up h hbB)⟩
  · rintro r (h | h)
    · exact h.1
    · exact roots r (heE h)
  · rw [mass_union hdis,hE]
    ring

/-- A free ultrafilter on the roots is represented by a free ultrafilter
on ℕ containing the set of roots. Two reserves need only meet finitely. -/
theorem BX35_collision {U : Family} (hu : Ultra U) (hf : Free U) (hr : U {r | Root r})
    {e g : ℕ → ℕ} (he : ReserveIndices e) (hg : ReserveIndices g)
    (hfinite : (Set.range e ∩ Set.range g).Finite)
    (he' : ∀ r, Root r → r ∉ Set.range e → 2^50 < r)
    (hg' : ∀ r, Root r → r ∉ Set.range g → 2^50 < r) :
    ∃ A B : Set ℕ, (∀ r ∈ A, Root r) ∧ (∀ r ∈ B, Root r) ∧
      mass A = 1/2 ∧ mass B = 1/2 ∧ U A ∧ ¬ U B := by
  by_cases h : U (Set.range e)
  · exact split_one hu hr hg (fun h' => hf _ (hu.both h h') hfinite) hg'
  · exact split_one hu hr he h he'

end
end RoyalCourtWOB.PrimeReal
