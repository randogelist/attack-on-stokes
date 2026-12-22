import URHConditional.Spine.S01.SignStarts.Spine.Core

/-!
Run starts keep their original indices. Zeros neither start runs nor
separate two nonzero entries with the same sign.
-/

set_option autoImplicit false

namespace URHConditional.S01Core.SignStarts

/-- A nonzero entry starts a run if its nearest nonzero predecessor, when
one exists, has the opposite sign. All quantifiers use finite types. -/
def starts {m : ℕ} (w : Fin m → ℤ) : Finset ℕ :=
  (Finset.univ.filter fun i : Fin m =>
    w i ≠ 0 ∧ ∀ j : Fin m, j < i → w j ≠ 0 →
      (∀ l : Fin m, j < l → l < i → w l = 0) → w j * w i < 0).image Fin.val

theorem mem_starts {m : ℕ} (w : Fin m → ℤ) (i : Fin m) :
    i.val ∈ starts w ↔
      w i ≠ 0 ∧ ∀ j : Fin m, j < i → w j ≠ 0 →
        (∀ l : Fin m, j < l → l < i → w l = 0) → w j * w i < 0 := by
  constructor
  · intro h
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
    have e : j = i := Fin.ext he
    subst j
    exact (Finset.mem_filter.mp hj).2
  · intro h
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

example : starts (![1, 0, 2, 0, -3] : Fin 5 → ℤ) = {0, 4} := by decide
example : starts (![0, 0, -1, 0] : Fin 4 → ℤ) = {2} := by decide
example : starts (fun _ : Fin 3 => (0 : ℤ)) = ∅ := by decide

noncomputable section

def factor (k a : ℕ) : ℝ :=
  (2 * (a : ℝ) + 11 + (k : ℝ)) / (2 * (a : ℝ) + 11 - (k : ℝ))

def cost (k : ℕ) (s : Finset ℕ) : ℝ :=
  ∏ a ∈ s, factor k a

private theorem denom_pos (k a : ℕ) (hk : k ≤ 10) :
    0 < 2 * (a : ℝ) + 11 - (k : ℝ) := by
  have h : (k : ℝ) ≤ 10 := by exact_mod_cast hk
  linarith only [h, show (0 : ℝ) ≤ a by positivity]

theorem one_le_factor (k a : ℕ) (hk : k ≤ 10) : 1 ≤ factor k a := by
  unfold factor
  rw [le_div_iff₀ (denom_pos k a hk), one_mul]
  linarith only [show (0 : ℝ) ≤ k by positivity]

theorem factor_antitone (k : ℕ) (hk : k ≤ 10) : Antitone (factor k) := by
  intro a b hab
  have h : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  unfold factor
  rw [div_le_div_iff₀ (denom_pos k b hk) (denom_pos k a hk)]
  nlinarith only [mul_nonneg (show (0 : ℝ) ≤ k by positivity) (sub_nonneg.mpr h)]

theorem cost_nonneg (k : ℕ) (s : Finset ℕ) (hk : k ≤ 10) :
    0 ≤ cost k s :=
  Finset.prod_nonneg fun a _ => le_trans zero_le_one (one_le_factor k a hk)

theorem cost_range_succ (k n : ℕ) :
    cost k (Finset.range (n+1)) = cost k (Finset.range n) * factor k n := by
  unfold cost
  rw [Finset.prod_range_succ]

theorem cost_range_mono (k : ℕ) (hk : k ≤ 10) :
    Monotone (fun n => cost k (Finset.range n)) := by
  apply monotone_nat_of_le_succ
  intro n
  change cost k (Finset.range n) ≤ cost k (Finset.range (n+1))
  rw [cost_range_succ]
  exact le_mul_of_one_le_right (cost_nonneg k _ hk) (one_le_factor k n hk)

/-- Among sets with at most h distinct indices, the initial segment has
the greatest product. Each deletion removes the largest remaining index. -/
theorem cost_le_initial (s : Finset ℕ) (k h : ℕ) (hk : k ≤ 10)
    (hs : s.card ≤ h) : cost k s ≤ cost k (Finset.range h) := by
  have bound : ∀ n : ℕ, ∀ t : Finset ℕ, t.card = n →
      cost k t ≤ cost k (Finset.range n) := by
    intro n
    induction n with
    | zero =>
        intro t ht
        rw [Finset.card_eq_zero.mp ht, Finset.range_zero]
    | succ n ih =>
        intro t ht
        have hne : t.Nonempty := Finset.card_pos.mp (by omega)
        let a := t.max' hne
        have ha : a ∈ t := t.max'_mem hne
        have hsub : t ⊆ Finset.range (a+1) := by
          intro b hb
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' t b hb))
        have hna : n ≤ a := by
          have hc := Finset.card_le_card hsub
          rw [Finset.card_range, ht] at hc
          omega
        have he : (t.erase a).card = n := by
          rw [Finset.card_erase_of_mem ha, ht] <;> omega
        have splitEq : cost k t = factor k a * cost k (t.erase a) := by
          unfold cost
          exact (Finset.mul_prod_erase t (factor k) ha).symm
        rw [splitEq, cost_range_succ, mul_comm (factor k a)]
        exact mul_le_mul (ih (t.erase a) he) (factor_antitone k hk hna)
          (le_trans zero_le_one (one_le_factor k a hk)) (cost_nonneg k _ hk)
  exact (bound s.card s rfl).trans (cost_range_mono k hk hs)

end

end URHConditional.S01Core.SignStarts
