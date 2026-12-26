import LihWang.Spine.CollisionCost
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Basic

/-! Elimination of singleton fibers. The map p sends a position to its
representative in S. The singleton representatives are precisely T. -/

namespace LihWang

structure Pattern {ι : Type} (S T : Finset ι) (p : ι → ι) : Prop where
  sub : T ⊆ S
  maps : ∀ a, p a ∈ S
  fix : ∀ i ∈ S, p i = i
  single : ∀ i ∈ T, ∀ a, p a = i → a = i
  multi : ∀ i ∈ S, i ∉ T → ∃ a, a ≠ i ∧ p a = i

theorem Pattern.initial {ι : Type} [Fintype ι] :
    Pattern (Finset.univ : Finset ι) Finset.univ id := by
  refine ⟨fun _ h => h, fun _ => Finset.mem_univ _, fun _ _ => rfl,
    fun _ _ _ h => h, ?_⟩
  intro i hi h
  exact (h hi).elim

/-- Assign the singleton i to representative j. The new fiber over j
has at least the two members i and j, regardless of its previous size. -/
theorem Pattern.merge {ι : Type} [DecidableEq ι] {S T : Finset ι} {p : ι → ι}
    (h : Pattern S T p) {i j : ι} (hi : i ∈ T) (hj : j ∈ S.erase i) :
    Pattern (S.erase i) ((T.erase i).erase j) (Function.update p i j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨hli, hlT⟩ := Finset.mem_erase.mp (Finset.mem_erase.mp hl).2
    exact Finset.mem_erase.mpr ⟨hli, h.sub hlT⟩
  · intro a
    by_cases hai : a = i
    · subst a
      simpa only [Function.update_self] using hj
    · rw [Function.update_of_ne hai]
      exact Finset.mem_erase.mpr ⟨fun e => hai (h.single i hi a e), h.maps a⟩
  · intro l hl
    obtain ⟨hli, hlS⟩ := Finset.mem_erase.mp hl
    rw [Function.update_of_ne hli, h.fix l hlS]
  · intro l hl a ha
    obtain ⟨hlj, hl'⟩ := Finset.mem_erase.mp hl
    have hlT := (Finset.mem_erase.mp hl').2
    by_cases hai : a = i
    · subst a
      rw [Function.update_self] at ha
      exact (hlj ha.symm).elim
    · rw [Function.update_of_ne hai] at ha
      exact h.single l hlT a ha
  · intro l hl hnot
    obtain ⟨hli, hlS⟩ := Finset.mem_erase.mp hl
    by_cases hlj : l = j
    · subst l
      exact ⟨i, Ne.symm hli, Function.update_self _ _ _⟩
    · have hlT : l ∉ T := fun ht =>
        hnot (Finset.mem_erase.mpr ⟨hlj, Finset.mem_erase.mpr ⟨hli, ht⟩⟩)
      obtain ⟨a, hal, ha⟩ := h.multi l hlS hlT
      have hai : a ≠ i := by
        intro e
        subst a
        exact hli (ha.symm.trans (h.fix i (h.sub hi)))
      refine ⟨a, hal, ?_⟩
      rw [Function.update_of_ne hai, ha]

/-- The nonterminal bound tracks both singleton and repeated fibers. -/
theorem pattern_cost_bound {ι : Type} [DecidableEq ι]
    (G : Finset ι → (ι → ι) → ℝ) {z B : ℝ}
    (step : ∀ S T p, Pattern S T p → ∀ i ∈ T,
      G S p = -∑ j ∈ S.erase i, G (S.erase i) (Function.update p i j))
    (last : ∀ S p, Pattern S ∅ p → |G S p| ≤ z^S.card * B)
    {S T : Finset ι} {p : ι → ι} (h : Pattern S T p) :
    |G S p| ≤ cost z T.card (S.card - T.card) * B := by
  suffices aux : ∀ n : ℕ, ∀ S T p, Pattern S T p → S.card ≤ n →
      |G S p| ≤ cost z T.card (S.card - T.card) * B from
    aux S.card S T p h le_rfl
  intro n
  induction n with
  | zero =>
    intro S T p h hn
    have hcard := Finset.card_le_card h.sub
    have ht : T = ∅ := Finset.card_eq_zero.mp (by omega)
    subst T
    simpa [cost] using last S p h
  | succ n ih =>
    intro S T p h hn
    by_cases ht : T = ∅
    · subst T
      simpa [cost] using last S p h
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr ht
    have hST := Finset.card_le_card h.sub
    have htpos : 0 < T.card := Finset.card_pos.mpr ⟨i, hi⟩
    have hcT := Finset.card_erase_of_mem hi
    have hcS := Finset.card_erase_of_mem (h.sub hi)
    have hnew : (S.erase i).card ≤ n := by omega
    have hsplit : T.erase i ∪ (S \ T) = S.erase i := by
      apply Finset.ext
      intro j
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
      constructor
      · rintro (⟨hne, hj⟩ | ⟨hj, hnot⟩)
        · exact ⟨hne, h.sub hj⟩
        · exact ⟨fun e => hnot (e.symm ▸ hi), hj⟩
      · rintro ⟨hne, hj⟩
        by_cases hjT : j ∈ T
        · exact Or.inl ⟨hne, hjT⟩
        · exact Or.inr ⟨hj, hjT⟩
    have hdis : Disjoint (T.erase i) (S \ T) := by
      refine Finset.disjoint_left.mpr ?_
      intro j hj hj'
      exact (Finset.mem_sdiff.mp hj').2 (Finset.mem_erase.mp hj).2
    let F (j : ι) := |G (S.erase i) (Function.update p i j)|
    have hfirst (j : ι) (hj : j ∈ T.erase i) :
        F j ≤ cost z ((T.erase i).card - 1) (S.card - T.card + 1) * B := by
      obtain ⟨hji, hjT⟩ := Finset.mem_erase.mp hj
      have hjS : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hji, h.sub hjT⟩
      have hchild := ih _ _ _ (h.merge hi hjS) hnew
      have hpos : 0 < (T.erase i).card := Finset.card_pos.mpr ⟨j, hj⟩
      rw [Finset.card_erase_of_mem hj,
        show (S.erase i).card - ((T.erase i).card - 1) = S.card - T.card + 1 by omega] at hchild
      exact hchild
    have hsecond (j : ι) (hj : j ∈ S \ T) :
        F j ≤ cost z (T.erase i).card (S.card - T.card) * B := by
      obtain ⟨hjS, hjT⟩ := Finset.mem_sdiff.mp hj
      have hji : j ≠ i := fun e => hjT (e.symm ▸ hi)
      have hchild := ih _ _ _ (h.merge hi (Finset.mem_erase.mpr ⟨hji, hjS⟩)) hnew
      have hnot : j ∉ T.erase i := fun hj' => hjT (Finset.mem_erase.mp hj').2
      rw [Finset.erase_eq_of_notMem hnot,
        show (S.erase i).card - (T.erase i).card = S.card - T.card by omega] at hchild
      exact hchild
    have hfold : cost z T.card (S.card - T.card) =
        ((T.erase i).card : ℝ) * cost z ((T.erase i).card - 1) (S.card - T.card + 1) +
        ((S.card - T.card : ℕ) : ℝ) * cost z (T.erase i).card (S.card - T.card) := by
      have hh := cost_succ z (T.erase i).card (S.card - T.card)
      rw [show (T.erase i).card + 1 = T.card by omega] at hh
      exact hh
    calc
      |G S p| = |∑ j ∈ S.erase i, G (S.erase i) (Function.update p i j)| := by
        rw [step S T p h i hi, abs_neg]
      _ ≤ ∑ j ∈ S.erase i, F j := Finset.abs_sum_le_sum_abs _ _
      _ = (∑ j ∈ T.erase i, F j) + ∑ j ∈ S \ T, F j := by
        rw [← Finset.sum_union hdis, hsplit]
      _ ≤ (∑ _j ∈ T.erase i, cost z ((T.erase i).card - 1) (S.card - T.card + 1) * B) +
          ∑ _j ∈ S \ T, cost z (T.erase i).card (S.card - T.card) * B :=
        add_le_add (Finset.sum_le_sum hfirst) (Finset.sum_le_sum hsecond)
      _ = cost z T.card (S.card - T.card) * B := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
          Finset.card_sdiff_of_subset h.sub, hfold]
        ring

/-- Starting with the identity pattern costs at most the derangement weight. -/
theorem pattern_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : Finset ι → (ι → ι) → ℝ) {z B : ℝ} (hz : 1 ≤ z) (hB : 0 ≤ B)
    (step : ∀ S T p, Pattern S T p → ∀ i ∈ T,
      G S p = -∑ j ∈ S.erase i, G (S.erase i) (Function.update p i j))
    (last : ∀ S p, Pattern S ∅ p → |G S p| ≤ z^S.card * B) :
    |G Finset.univ id| ≤ derangementWeight z (Fintype.card ι) * B := by
  have h := pattern_cost_bound G step last (Pattern.initial (ι := ι))
  rw [Nat.sub_self, Finset.card_univ] at h
  exact h.trans (mul_le_mul_of_nonneg_right (cost_le_weight hz _) hB)

end LihWang
