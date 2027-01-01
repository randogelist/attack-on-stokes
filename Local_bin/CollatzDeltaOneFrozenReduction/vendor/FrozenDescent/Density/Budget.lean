/- Adapted from Level.Descent.Density.Budget by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Ranks
public import FrozenDescent.Density.Physical

/-! The complete source budget. The middle interval is charged separately
so that the estimate applies to labels of other forward-invariant sets. -/

@[expose] public section
namespace CollatzLocal.Descent

open Finset CollatzPosDens.Level.FixedTime CollatzLocal.Rival CollatzLocal.Slide

def BandCost (F : ℕ → Prop) (A : ℝ) : Prop := ∀ S : Finset ℕ,
  (∀ x ∈ S, Odd x ∧ 2 ^ 218000 ≤ x ∧ x < 2 ^ 238000 ∧ F x) → harm S ≤ A

def Stable (F : ℕ → Prop) := ∀ x : ℕ, 2 ^ 640 ≤ x → (F (tmap x) ↔ F x)

def LeftEvent (x : ℕ) : Prop := ∃ i, oddCount x i = 87000 ∧ scale ≤ advance x i

def RightEvent (x : ℕ) : Prop :=
  ∃ i < 2400000, oddCount x i ≤ 117000 ∧ advance x i < scale

def Source (F : ℕ → Prop) (x : ℕ) := Odd x ∧ F x ∧ LeftEvent x ∧ RightEvent x

variable {S : Finset ℕ} {F : ℕ → Prop} {A : ℝ}

theorem before (h : ∀ x ∈ S, Odd x ∧ x < 2 ^ 218000 ∧ LeftEvent x) :
    harm S ≤ 0.000001 := by
  have h1 : ∀ x ∈ S, Nat.log 2 x ∈ range 218000 := by
    intro x hx
    exact mem_range.mpr (Nat.log_lt_of_lt_pow (h x hx).1.pos.ne' (h x hx).2.1)
  have h2 (m : ℕ) (hm : m ∈ range 218000) :
      harm (S.filter fun x => Nat.log 2 x = m) ≤ 1 / 10 ^ 12 := by
    apply left_rank _ (mem_range.mp hm)
    · exact fun x hx => (h x (mem_filter.mp hx).1).2.2
    · intro x hx
      exact mem_Ico.mpr (rank_bounds (h x (mem_filter.mp hx).1).1.pos (mem_filter.mp hx).2)
  exact (harm_total _ h1 h2).trans (by rw [card_range]; norm_num)

theorem after (h : ∀ x ∈ S, 2 ^ 238000 ≤ x ∧ x < 2 ^ 2600000 ∧ RightEvent x) :
    harm S ≤ 0.0624 := by
  choose! t ht hj he using (show ∀ x ∈ S, ∃ i < 2400000,
    oddCount x i ≤ 117000 ∧ advance x i < scale from fun x hx => (h x hx).2.2)
  have h1 (x : ℕ) (hx : x ∈ S) : Nat.log 2 x ∈ range 2600000 := by
    have hp : x ≠ 0 := (lt_of_lt_of_le (by positivity) (h x hx).1).ne'
    exact mem_range.mpr (Nat.log_lt_of_lt_pow hp (h x hx).2.1)
  have h2 (m : ℕ) (_ : m ∈ range 2600000) :
      harm (S.filter fun x => Nat.log 2 x = m) ≤ 2400000 * (1 / 10 ^ 14) := by
    let V := S.filter fun x => Nat.log 2 x = m
    have hi (x : ℕ) (hx : x ∈ V) : t x ∈ range 2400000 :=
      mem_range.mpr (ht _ (mem_filter.mp hx).1)
    have one (i : ℕ) (_ : i ∈ range 2400000) :
        harm (V.filter fun x => t x = i) ≤ 1 / 10 ^ 14 := by
      by_cases hu : 238000 ≤ m
      · refine right_rank (t := i) ?_ hu ?_
        · intro x hx
          obtain ⟨hx',hv⟩ := mem_filter.mp (show x ∈ S.filter (fun x => Nat.log 2 x = m)
            from (mem_filter.mp hx).1)
          exact mem_Ico.mpr (rank_bounds (lt_of_lt_of_le (by positivity) (h x hx').1) hv)
        · intro x hx
          obtain ⟨hx',rfl⟩ := mem_filter.mp hx
          have hS := (mem_filter.mp hx').1
          exact ⟨hj x hS,he x hS⟩
      · have hem : V = ∅ := by
          refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
          obtain ⟨hx',rfl⟩ := mem_filter.mp hx
          exact hu (Nat.le_log_of_pow_le (by decide) (h x hx').1)
        rw [hem, filter_empty, harm, sum_empty]
        norm_num
    exact (harm_total _ hi one).trans_eq (by rw [card_range]; norm_num)
  exact (harm_total _ h1 h2).trans (by rw [card_range]; norm_num)

theorem source_cost (budget : BandCost F A)
    (h : ∀ x ∈ S, x < 2 ^ 2600000 ∧ Source F x) :
    harm S ≤ A + 0.063 := by
  classical
  let L := fun x : ℕ => x < 2 ^ 218000
  let U := fun x : ℕ => x < 2 ^ 238000
  let V := S.filter fun x => ¬L x
  have hs : harm S = harm (S.filter L) + harm V := harm_parts S L
  have h1 : harm (S.filter L) ≤ 0.000001 := by
    apply before
    intro x hx
    obtain ⟨hx',hl⟩ := mem_filter.mp hx
    exact ⟨(h x hx').2.1,hl,(h x hx').2.2.2.1⟩
  have h2 : harm (V.filter U) ≤ A := by
    apply budget
    intro x hx
    obtain ⟨hv,hu⟩ := mem_filter.mp hx
    obtain ⟨hx',hl⟩ := mem_filter.mp hv
    exact ⟨(h x hx').2.1,le_of_not_gt hl,hu,(h x hx').2.2.1⟩
  have h3 : harm (V.filter fun x => ¬U x) ≤ 0.0624 := by
    apply after
    intro x hx
    obtain ⟨hv,hu⟩ := mem_filter.mp hx
    have hh := h x (mem_filter.mp hv).1
    exact ⟨le_of_not_gt hu,hh.1,hh.2.2.2.2⟩
  rw [hs, harm_parts V U]
  linarith

end CollatzLocal.Descent
end
