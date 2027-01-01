-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Paths.Block

/-! A finite path with uniform control at every date down to the target. -/

@[expose] public section
namespace CollatzLocal.Power
open Finset CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide

variable {x y B k i t j : ℕ}

def Passage (B x : ℕ) (E : ℝ) : Prop :=
  ∃ t, advance x t < B ∧ ∀ i ≤ t, Accurate x i E

theorem Stays.join (h : Stays B t x) (g : Stays B i (advance x t)) : Stays B (t + i) x := by
  intro a ha
  by_cases l : a ≤ t
  · exact h a l
  have e := g (a - t) (by omega)
  rwa [← Slide.add, Nat.add_sub_of_le (by omega : t ≤ a)] at e

theorem Stays.later (h : Stays B t x) (hf : ¬ Flag B k x) : ¬ Flag B k (advance x t) := by
  rintro ⟨i, hi, he⟩
  exact hf ⟨t + i, h.join hi, by rwa [Slide.add]⟩

theorem Passage.link {A E R : ℝ} (h : Passage B (advance x t) R)
    (h1 : ∀ i ≤ t, Accurate x i E) (h2 : Accurate x t A) (he : A + R ≤ E) :
    Passage B x E := by
  obtain ⟨u, hu, hh⟩ := h
  refine ⟨t + u, by rwa [Slide.add], ?_⟩
  intro i hi
  by_cases l : i ≤ t
  · exact h1 _ l
  have v := h2.concat (hh (i - t) (by omega))
  rw [Nat.add_sub_of_le (by omega : t ≤ i)] at v
  exact v.loosen he

theorem Passage.early {E : ℝ} (h : ¬Stays B t x)
    (h1 : ∀ i ≤ t, Accurate x i E) : Passage B x E := by
  unfold Stays at h
  push Not at h
  obtain ⟨i, hi, he⟩ := h
  exact ⟨i, he, fun a ha => h1 a (ha.trans hi)⟩

noncomputable def cost (k x : ℕ) : ℝ :=
  32 * (Real.log x / Nat.sqrt k) + 2 ^ 20 * (k : ℝ) ^ 2

private theorem low_passage (hj : 1 ≤ j) (big : 2 ^ 40 ≤ k)
    (hx : 0 < x) (low : Nat.log 2 x < 2048 * k ^ 2) (hf : ¬Flag (2 ^ (312 * j)) k x) :
    Passage (2 ^ (312 * j)) x (cost k x) := by
  have hx' : x < 2 ^ (2048 * k ^ 2) := (Nat.lt_pow_succ_log_self (by decide) x).trans_le
    (Nat.pow_le_pow_right (by decide) low)
  have he : ¬ Stays (2 ^ (312 * j)) (256 * (2048 * k ^ 2)) x := by
    intro h
    have kp : 0 < k := by omega
    obtain ⟨t, ht, _, he, _⟩ := chosen_cut hx' (by positivity) h (Or.inl rfl) hj
    exact hf ⟨t, h.before ht, .inl he⟩
  refine Passage.early he (fun i hi => (short_accuracy hx i).loosen ?_)
  have h1 : (i : ℝ) ≤ 256 * (2048 * (k : ℝ) ^ 2) := by exact_mod_cast hi
  have hn : 0 ≤ Real.log x / (Nat.sqrt k : ℝ) :=
    div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  unfold cost
  linarith only [h1, hn]

theorem unflagged_path (hj : 1 ≤ j) (big : 2 ^ 40 ≤ k)
    (hx : 0 < x) (hf : ¬Flag (2 ^ (312 * j)) k x) :
    Passage (2 ^ (312 * j)) x (cost k x) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases high : 2048 * k ^ 2 ≤ Nat.log 2 x
    · let t := lengthAt k x
      by_cases hb : 2 ^ (312 * j) ≤ x
      case neg =>
        refine ⟨0, lt_of_not_ge hb, ?_⟩
        intro i hi
        rw [Nat.eq_zero_of_le_zero hi]
        refine (short_accuracy hx 0).loosen ?_
        unfold cost
        rw [Nat.cast_zero, mul_zero]
        have := Real.log_natCast_nonneg x
        positivity
      have hf' : ¬Fault k x :=
        fun h => hf ⟨0, (fun _ hi => by rw [Nat.eq_zero_of_le_zero hi]; exact hb), h⟩
      obtain ⟨ht, hu, he, hd⟩ := next_block hx big high hf'
      have head : ∀ i ≤ t, Accurate x i (cost k x) := by
        intro i hi
        have hi' : (i : ℝ) ≤ t := by exact_mod_cast hi
        refine (short_accuracy hx i).loosen ?_
        unfold cost
        rw [mul_div_assoc] at hu
        linarith only [hi', hu, Nat.cast_nonneg (α := ℝ) i, sq_nonneg (k : ℝ)]
      by_cases hab : Stays (2 ^ (312 * j)) t x
      · have hp : (0 : ℝ) < t := by exact_mod_cast ht
        have hl : advance x t < x := by
          have hn : Real.log (advance x t) < Real.log x := by linarith only [hd, hp]
          exact lt_of_not_ge (fun h => (not_le.mpr hn) (Real.log_le_log (by positivity)
            (Nat.cast_le.mpr h)))
        have hs := ih _ hl (positive hx t) (hab.later hf)
        refine hs.link head he ?_
        unfold cost
        have hd' := div_le_div_of_nonneg_right hd (Nat.cast_nonneg (Nat.sqrt k))
        have he' : (0 : ℝ) ≤ t / (Nat.sqrt k : ℝ) := by positivity
        simp only [div_eq_mul_inv] at hd' he' ⊢
        linarith only [hd', he']
      · exact Passage.early hab head
    · exact low_passage hj big hx (lt_of_not_ge high) hf

end CollatzLocal.Power
end
