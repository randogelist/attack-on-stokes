import URHConditional.Spine.S01.SignStarts.Spine.Runs

/-!
For a finite enumeration of run starts, a uniform cost estimate follows
from a rational telescoping inequality. The first run may start anywhere.
-/

set_option autoImplicit false
noncomputable section
namespace URHConditional.S01Core.SignStarts

/-- All starts after the first have the lower bounds 4, 8, 16, ... . -/
def Spaced (s : Finset ℕ) : Prop :=
  ∃ a : Fin s.card → ℕ, StrictMono a ∧ s = Finset.univ.image a ∧
    ∀ i : Fin s.card, 0 < i.val → 4 * 2^(i.val - 1) ≤ a i

theorem cost_zero (s : Finset ℕ) : cost 0 s = 1 := by
  unfold cost
  refine Finset.prod_eq_one fun a _ => ?_
  simp only [factor, Nat.cast_zero, add_zero, sub_zero]
  exact div_self (by positivity)

private def potential (x : ℝ) : ℝ := 1 + 10/x + 40/(3*x^2)

private theorem potential_ge_one (x : ℝ) (hx : 0 < x) : 1 ≤ potential x := by
  unfold potential
  calc
    (1 : ℝ) ≤ 1 + 10/x := le_add_of_nonneg_right (by positivity)
    _ ≤ _ := le_add_of_nonneg_right (by positivity)

private theorem potential_step (a : ℕ) (ha : 0 < a) :
    factor 5 a * potential (2 * (a : ℝ)) ≤ potential a := by
  have hx : (0 : ℝ) < a := by exact_mod_cast ha
  have he : potential a - factor 5 a * potential (2 * (a : ℝ)) =
      40 / (3 * (a : ℝ)^2 * ((a : ℝ)+3)) := by
    have hd : 2 * (a : ℝ) + 11 - ((5 : ℕ) : ℝ) = 2 * ((a : ℝ) + 3) := by
      norm_num <;> ring
    unfold factor potential
    rw [hd]
    field_simp <;> ring
  rw [← sub_nonneg, he]
  positivity

private theorem prefix_bound (a : ℕ → ℕ) (n : ℕ)
    (ha : ∀ j : ℕ, j < n → 4*2^j ≤ a (j+1)) :
    (∏ j ∈ Finset.range (n+1), factor 5 (a j)) *
      potential ((↑(4*2^n : ℕ)) : ℝ) ≤ 104/9 := by
  induction n with
  | zero =>
      have h := factor_antitone 5 (by decide) (Nat.zero_le (a 0))
      simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
      refine le_trans (mul_le_mul_of_nonneg_right h ?_) ?_
      · norm_num [potential]
      · norm_num [potential, factor]
  | succ n ih =>
      have hprev := ih (fun j hj => ha j (by omega))
      let b : ℕ := 4 * 2^n
      have hb : 0 < b := by unfold b; positivity
      have he : (↑(4*2^(n+1) : ℕ) : ℝ) = 2 * (b : ℝ) := by
        dsimp only [b]
        push_cast
        rw [pow_succ]
        ring
      have hf : factor 5 (a (n+1)) ≤ factor 5 b :=
        factor_antitone 5 (by decide) (ha n (by omega))
      have hu := mul_le_mul_of_nonneg_right hf
        (le_trans zero_le_one (potential_ge_one (2 * (b : ℝ)) (by positivity)))
      have hp : 0 ≤ ∏ j ∈ Finset.range (n+1), factor 5 (a j) :=
        Finset.prod_nonneg fun j _ =>
          le_trans zero_le_one (one_le_factor 5 (a j) (by decide))
      rw [Finset.prod_range_succ, he, mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left (hu.trans (potential_step b hb)) hp) hprev

theorem spaced_cost_strong {s : Finset ℕ} (h : Spaced s) : cost 5 s ≤ 104/9 := by
  obtain ⟨a, hmono, hs, hspace⟩ := h
  let b (i : ℕ) : ℕ := if hi : i < s.card then a ⟨i, hi⟩ else 0
  have hb (i : ℕ) (hi : i < s.card) : b i = a ⟨i, hi⟩ := by
    simp [b, hi]
  have him : s = (Finset.range s.card).image b := by
    refine hs.trans ?_
    ext x
    constructor
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr i.isLt, hb _ i.isLt⟩
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hi' := Finset.mem_range.mp hi
      exact Finset.mem_image.mpr ⟨⟨i, hi'⟩, Finset.mem_univ _, (hb _ hi').symm⟩
  have hinj : Set.InjOn b (Finset.range s.card : Set ℕ) := by
    intro i hi j hj hij
    rw [hb i (Finset.mem_range.mp hi), hb j (Finset.mem_range.mp hj)] at hij
    exact congrArg Fin.val (hmono.injective hij)
  have he : cost 5 s = ∏ j ∈ Finset.range s.card, factor 5 (b j) := by
    unfold cost
    conv_lhs => rw [him, Finset.prod_image hinj]
  have hs' (j : ℕ) (hj : j+1 < s.card) : 4*2^j ≤ b (j+1) := by
    rw [hb _ hj]
    simpa using hspace ⟨j+1, hj⟩ (Nat.succ_pos j)
  have hp := cost_nonneg 5 s (by decide)
  rw [he] at hp ⊢
  cases hc : s.card with
  | zero => norm_num
  | succ n =>
    have hpre := prefix_bound b n (fun j hj => hs' j (by omega))
    rw [hc] at hp
    exact le_trans (le_mul_of_one_le_right hp
      (potential_ge_one (↑(4*2^n : ℕ) : ℝ) (by positivity))) hpre

theorem spaced_cost {s : Finset ℕ} (h : Spaced s) : cost 5 s ≤ 33 :=
  (spaced_cost_strong h).trans (by norm_num)

end URHConditional.S01Core.SignStarts
end

#print axioms URHConditional.S01Core.SignStarts.spaced_cost
#print axioms URHConditional.S01Core.SignStarts.cost_zero
