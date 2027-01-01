/- Adapted from Level.Descent.Density.Harm by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Prices
public import FrozenDescent.Density.Shape

/-! The reciprocal weight of any finite collection of possible cuts. -/

@[expose] public section
namespace CollatzLocal.Descent

open Finset CollatzLocal.Rival CollatzLocal.Slide

noncomputable def harm (S : Finset ℕ) : ℝ := ∑ x ∈ S, 1 / (x : ℝ)

theorem harm_nonneg (S : Finset ℕ) : 0 ≤ harm S := sum_nonneg fun _ _ => by positivity

theorem harm_sub {S U : Finset ℕ} (h : S ⊆ U) : harm S ≤ harm U :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

theorem harm_parts (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    harm S = harm (S.filter P) + harm (S.filter (fun i => ¬P i)) :=
  (sum_filter_add_sum_filter_not S P (fun i => 1 / (i : ℝ))).symm

theorem harm_groups {S U : Finset ℕ} (f : ℕ → ℕ) (hf : ∀ x ∈ S, f x ∈ U) :
    harm S = ∑ i ∈ U, harm (S.filter fun x => f x = i) :=
  (sum_fiberwise_of_maps_to (g := f) hf (fun x => 1 / (x : ℝ))).symm

theorem harm_total {S U : Finset ℕ} (f : ℕ → ℕ) (hf : ∀ x ∈ S, f x ∈ U)
    {r : ℝ} (h : ∀ i ∈ U, harm (S.filter fun x => f x = i) ≤ r) :
    harm S ≤ U.card * r := by
  rw [harm_groups f hf]
  exact (sum_le_sum h).trans_eq (by simp)

theorem rank_bounds {x n : ℕ} (hp : 0 < x) (hx : Nat.log 2 x = n) :
    2 ^ n ≤ x ∧ x < 2 ^ (n + 1) := by
  rw [← hx]
  exact ⟨Nat.pow_log_le_self _ hp.ne', Nat.lt_pow_succ_log_self (by decide) x⟩

theorem one_rank {p q m : ℕ} {S : Finset ℕ}
    (h : ∀ x ∈ S, 0 < x ∧ Nat.log 2 x = m ∧ Above p q m x) :
    harm S ≤ (↑(ballot p q m).card : ℝ) / 2 ^ m := by
  have hc : S.card ≤ (ballot p q m).card := by
    refine card_le_card_of_injOn (fun x => x - 2 ^ m) ?_ ?_
    · intro x hx
      obtain ⟨hp,hl,ha⟩ := h x hx
      obtain ⟨hm,hu⟩ := rank_bounds hp hl
      rw [pow_succ] at hu
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),
        (above_period _ _).mp (by dsimp; rwa [Nat.sub_add_cancel hm])⟩
    · intro x hx y hy he
      have := (rank_bounds (h x hx).1 (h x hx).2.1).1
      have := (rank_bounds (h y hy).1 (h y hy).2.1).1
      dsimp at he
      omega
  calc
    harm S ≤ ∑ _x ∈ S, 1 / (2 : ℝ) ^ m := by
      refine sum_le_sum fun x hx => one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast (rank_bounds (h x hx).1 (h x hx).2.1).1
    _ = (S.card : ℝ) / 2 ^ m := by rw [sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)

theorem above_weight {p q k : ℕ} {S : Finset ℕ} {r : ℝ}
    (hp : ∀ u, ∑ m ∈ Ico k u, (↑(ballot p q m).card : ℝ) / 2 ^ m ≤ r)
    (h : ∀ x ∈ S, 2 ^ k ≤ x ∧ Steep p q x) :
    harm S ≤ r := by
  let u := S.sup (Nat.log 2) + 1
  have g (x : ℕ) (hx : x ∈ S) : Nat.log 2 x ∈ Ico k u :=
    mem_Ico.mpr ⟨Nat.le_log_of_pow_le (by decide) (h x hx).1, Nat.lt_succ_of_le (le_sup hx)⟩
  rw [harm_groups _ g]
  refine (sum_le_sum ?_).trans (hp u)
  intro m _
  refine one_rank ?_
  intro x hx
  have hm := h x (mem_filter.mp hx).1
  exact ⟨lt_of_lt_of_le (by positivity) hm.1, (mem_filter.mp hx).2, hm.2 m⟩

end CollatzLocal.Descent
end
