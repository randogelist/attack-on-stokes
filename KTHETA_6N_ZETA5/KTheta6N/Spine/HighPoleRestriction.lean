import KTheta6N.Spine.HighSingletonMinor

/-!
# Restricting a pole-choice fiber to its selected labels

The full selected-label fiber is unchanged when unused pole labels are
discarded.  This yields an exact singleton group identity for an arbitrary
ambient set and background.  No valuation estimate is asserted here.
-/

open Finset Polynomial
open scoped BigOperators

namespace KTheta.HighPoleRestriction
noncomputable section

theorem mem_selected_iff (m : ℕ) (S : Finset ℕ)
    (f : Fin m → Option ℕ) (a : ℕ) :
    a ∈ HighPoleGrouping.selected m S f ↔
      a ∈ S ∧ ∃ i, f i = some a := by
  classical
  simp only [HighPoleGrouping.selected, Finset.mem_filter]

theorem goodChoices_iff (m : ℕ) (S : Finset ℕ) (f : Fin m → Option ℕ) :
    f ∈ HighPoleGrouping.goodChoices m S ↔
      (∀ i a, f i = some a → a ∈ S) ∧
      (∀ i j a, f i = some a → f j = some a → i = j) := by
  classical
  simp only [HighPoleGrouping.goodChoices, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨hlabel, hunique⟩
    refine ⟨?_, hunique⟩
    intro i a hia
    have hl := hlabel i
    rw [hia] at hl
    simpa [DetRankExpansion.labels] using hl
  · rintro ⟨hbound, hunique⟩
    refine ⟨?_, hunique⟩
    intro i
    cases hfi : f i with
    | none => simp [DetRankExpansion.labels, hfi]
    | some a =>
      have ha : a ∈ S := hbound i a hfi
      simp [DetRankExpansion.labels, hfi, ha]

theorem goodChoices_mono (m : ℕ) (S T : Finset ℕ)
    (hTS : T ⊆ S) (f : Fin m → Option ℕ)
    (hf : f ∈ HighPoleGrouping.goodChoices m T) :
    f ∈ HighPoleGrouping.goodChoices m S := by
  obtain ⟨hb, hu⟩ := (goodChoices_iff m T f).mp hf
  exact (goodChoices_iff m S f).mpr ⟨fun i a h => hTS (hb i a h), hu⟩

theorem selected_restrict (m : ℕ) (S T : Finset ℕ)
    (f : Fin m → Option ℕ) (hsel : HighPoleGrouping.selected m S f = T) :
    HighPoleGrouping.selected m T f = T := by
  classical
  ext a
  constructor
  · intro ha
    exact ((mem_selected_iff m T f a).mp ha).1
  · intro ha
    have hasel : a ∈ HighPoleGrouping.selected m S f := by simpa only [hsel] using ha
    exact (mem_selected_iff m T f a).mpr ⟨ha, ((mem_selected_iff m S f a).mp hasel).2⟩

theorem selected_enlarge (m : ℕ) (S T : Finset ℕ) (hTS : T ⊆ S)
    (f : Fin m → Option ℕ) (hf : f ∈ HighPoleGrouping.goodChoices m T)
    (hsel : HighPoleGrouping.selected m T f = T) :
    HighPoleGrouping.selected m S f = T := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨_, i, hi⟩ := (mem_selected_iff m S f a).mp ha
    exact ((goodChoices_iff m T f).mp hf).1 i a hi
  · intro ha
    have hasel : a ∈ HighPoleGrouping.selected m T f := by simpa only [hsel] using ha
    exact (mem_selected_iff m S f a).mpr
      ⟨hTS ha, ((mem_selected_iff m T f a).mp hasel).2⟩

/-- All choices selecting exactly T are independent of unused labels. -/
theorem poleChoices_restrict (m : ℕ) (S T : Finset ℕ) (hTS : T ⊆ S) :
    HighPoleGrouping.poleChoices m S T = HighPoleGrouping.poleChoices m T T := by
  classical
  ext f
  constructor
  · intro hf
    have hf' : f ∈ HighPoleGrouping.goodChoices m S ∧
        HighPoleGrouping.selected m S f = T := by
      simpa only [HighPoleGrouping.poleChoices, Finset.mem_filter] using hf
    obtain ⟨hb, hu⟩ := (goodChoices_iff m S f).mp hf'.1
    have hbT : ∀ i a, f i = some a → a ∈ T := by
      intro i a hi
      have has : a ∈ HighPoleGrouping.selected m S f :=
        (mem_selected_iff m S f a).mpr ⟨hb i a hi, ⟨i, hi⟩⟩
      simpa only [hf'.2] using has
    have hfT := (goodChoices_iff m T f).mpr ⟨hbT, hu⟩
    have hsT := selected_restrict m S T f hf'.2
    simpa only [HighPoleGrouping.poleChoices, Finset.mem_filter] using
      (show f ∈ HighPoleGrouping.goodChoices m T ∧
        HighPoleGrouping.selected m T f = T from ⟨hfT, hsT⟩)
  · intro hf
    have hf' : f ∈ HighPoleGrouping.goodChoices m T ∧
        HighPoleGrouping.selected m T f = T := by
      simpa only [HighPoleGrouping.poleChoices, Finset.mem_filter] using hf
    have hfS := goodChoices_mono m S T hTS f hf'.1
    have hsS := selected_enlarge m S T hTS f hf'.1 hf'.2
    simpa only [HighPoleGrouping.poleChoices, Finset.mem_filter] using
      (show f ∈ HighPoleGrouping.goodChoices m S ∧
        HighPoleGrouping.selected m S f = T from ⟨hfS, hsS⟩)

/-- The singleton group in any ambient set is one rank-one update. -/
theorem arbitrary_singleton_group (m : ℕ)
    (B : Matrix (Fin m) (Fin m) ℚ[X]) (S : Finset ℕ) (a : ℕ) (ha : a ∈ S)
    (w : ℕ → ℚ[X]) (u v : ℕ → Fin m → ℚ[X]) :
    (∑ f ∈ HighPoleGrouping.poleChoices m S {a},
      (DetRankExpansion.chosenMatrix m B w u v f).det) =
      (DetRankExpansion.sumMatrix m B {a} w u v).det - B.det := by
  classical
  have hs : ({a} : Finset ℕ) ⊆ S := by
    intro x hx
    have hx' : x = a := Finset.mem_singleton.mp hx
    subst x
    exact ha
  rw [poleChoices_restrict m S {a} hs]
  exact HighSingletonMinor.singleton_group_eq_determinant_increment m B a w u v

/-- The concrete singleton group is the actual background determinant's
increment under the selected pole matrix. -/
theorem actual_singleton_group (n : ℕ) (S : Finset ℕ) (a : ℕ) (ha : a ∈ S) :
    (∑ f ∈ HighPoleGrouping.poleChoices (6*n) S {a},
      (DetRankExpansion.chosenMatrix (6*n) (DetRankExpansion.actualResidual n S)
        (HighRankOne.poleWeight n) (fun b i => HighRankOne.poleVector b i)
        (fun b i => HighRankOne.poleVector b i) f).det) =
      (DetRankExpansion.actualResidual n S + HighRankOne.poleMatrix n a).det -
        (DetRankExpansion.actualResidual n S).det := by
  have h := arbitrary_singleton_group (6*n) (DetRankExpansion.actualResidual n S)
    S a ha (HighRankOne.poleWeight n) (fun b i => HighRankOne.poleVector b i)
    (fun b i => HighRankOne.poleVector b i)
  have hm : DetRankExpansion.sumMatrix (6*n) (DetRankExpansion.actualResidual n S)
      {a} (HighRankOne.poleWeight n) (fun b i => HighRankOne.poleVector b i)
      (fun b i => HighRankOne.poleVector b i) =
      DetRankExpansion.actualResidual n S + HighRankOne.poleMatrix n a := by
    ext i j
    simp [DetRankExpansion.sumMatrix, HighRankOne.poleMatrix]
  rw [hm] at h
  exact h

end
end KTheta.HighPoleRestriction
