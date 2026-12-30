import CollatzReciprocal20.Spine.Primitive
import CollatzReciprocal20.Spine.GoodSlice
import CollatzReciprocal20.Spine.BadSlice

/-! The two discarded cases are a high total count and a low suffix count.
Every other slice uses Parseval on the full prefix. -/

set_option maxHeartbeats 8000000
namespace CollatzRS20
open Finset

noncomputable def sliceError (m n h i : ℕ) : ℝ :=
  ∑ x : ZMod (3 * 3^h), ‖bxmResidual (q := 3^h)
    (bxmConvolution (wordLaw n (h-i) (3^i)) (wordLaw m i (2^n))) x‖

theorem variation_le_slices (m n : ℕ) :
    (offsetVariation (m+n) : ℝ) ≤
      ∑ h ∈ range (m+n+1), ∑ i ∈ range (h+1), sliceError m n h i := by
  rw [variation_real]
  refine sum_le_sum ?_
  intro h _
  unfold sliceError
  conv_rhs => rw [sum_comm]
  refine sum_le_sum ?_
  intro x _
  have he : bxmResidual (q := 3^h) (wordLaw (m+n) h 1) x =
      ∑ i ∈ range (h+1), bxmResidual (q := 3^h)
        (bxmConvolution (wordLaw n (h-i) (3^i)) (wordLaw m i (2^n))) x := by
    simp only [bxmResidual, wordLaw_split m n h, mul_sum, sum_add_distrib, sum_sub_distrib]
  rw [he]
  exact norm_sum_le _ _

private theorem scale_from_small {t r N : ℕ} (ht : t ≤ 100 * r)
    {X Y : ℝ} (hX : 0 ≤ X) (hx : (r : ℝ)^N * X ≤ Y) :
    (t : ℝ)^N * X ≤ (100 : ℝ)^N * Y := by
  have he : (t : ℝ) ≤ 100 * (r : ℝ) := by exact_mod_cast ht
  calc
    _ ≤ (100 * (r : ℝ))^N * X :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he N) hX
    _ ≤ _ := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left hx (by positivity)

private def LevelTail (N : ℕ) (B : ℝ) : Prop :=
  ∀ t h : ℕ, 51*t < 100*h ∨ 10*h < 3*t →
    (t : ℝ)^N * (prefixLevel t h).card ≤ B * 2^t

private theorem loss_level {m n h i N : ℕ} (hi : i ≤ h)
    (hn : m+n ≤ 10*n) {B : ℝ} (hB : 0 ≤ B) (hbin : LevelTail N B)
    (hbad : 51*(m+n) < 100*h ∨ 100*(h-i) < 3*(m+n)) :
    ((m+n : ℕ) : ℝ)^N * sliceError m n h i ≤
      (4 * 100^N * B) * 2^(m+n) := by
  have hmass : ((m+n : ℕ) : ℝ)^N *
      (((prefixLevel m i).card : ℝ) * (prefixLevel n (h-i)).card) ≤
        (100 : ℝ)^N * B * 2^(m+n) := by
    rcases hbad with hu | hl
    · have hp : ((prefixLevel m i).card : ℝ) * (prefixLevel n (h-i)).card ≤
          (prefixLevel (m+n) h).card := by exact_mod_cast prefixLevel_product_le m n h i hi
      calc
        _ ≤ ((m+n : ℕ) : ℝ)^N * (prefixLevel (m+n) h).card :=
          mul_le_mul_of_nonneg_left hp (by positivity)
        _ ≤ B * 2^(m+n) := hbin _ _ (Or.inl hu)
        _ ≤ _ := by
          rw [mul_assoc]
          exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    · have hs := scale_from_small (t := m+n) (r := n) (by omega)
        (X := ((prefixLevel n (h-i)).card : ℝ)) (by positivity) (hbin n (h-i) (Or.inr (by omega)))
      have hp : ((prefixLevel m i).card : ℝ) ≤ 2^m := by
        have hc : (prefixLevel m i).card ≤ 2^m := by
          rw [← prefixCard m, ← card_univ]
          exact card_le_card (subset_univ _)
        exact_mod_cast hc
      calc
        _ = ((prefixLevel m i).card : ℝ) *
            (((m+n : ℕ) : ℝ)^N * (prefixLevel n (h-i)).card) := by ring
        _ ≤ 2^m * ((100 : ℝ)^N * (B * 2^n)) := mul_le_mul hp hs (by positivity) (by positivity)
        _ = _ := by rw [pow_add]; ring
  calc
    _ ≤ ((m+n : ℕ) : ℝ)^N * (4 * ((prefixLevel m i).card : ℝ) *
        (prefixLevel n (h-i)).card) :=
      mul_le_mul_of_nonneg_left (bad_slice_four m n h i) (by positivity)
    _ = 4 * (((m+n : ℕ) : ℝ)^N *
        (((prefixLevel m i).card : ℝ) * (prefixLevel n (h-i)).card)) := by ring
    _ ≤ 4 * ((100 : ℝ)^N * B * 2^(m+n)) := mul_le_mul_of_nonneg_left hmass (by norm_num)
    _ = _ := by ring

private theorem retained_level {m n h i N : ℕ} {C : ℝ}
    (ht : 54 ≤ m+n) (hm : m = 9*(m+n)/10)
    (hu : 100*h ≤ 51*(m+n)) (hl : 3*(m+n) ≤ 100*(h-i))
    (hC : 0 ≤ C)
    (hprim : ∀ k : ZMod (3 * 3^h), ¬3 ∣ k.val →
      ((h-i : ℕ) : ℝ)^N * ‖ZMod.dft (wordLaw n (h-i) (3^i)) k‖ ≤ C * 2^n) :
    ((m+n : ℕ) : ℝ)^N * sliceError m n h i ≤
      (3 * 100^N * C) * ((m : ℝ)+2) * 2^(m+n) := by
  have hle : 3 * 3^h ≤ 2^m := by
    have hh := prefix_modulus_le ht hu
    rw [← hm, pow_succ' 3 h] at hh
    exact hh
  have hpos : 0 < ((m+n : ℕ) : ℝ)^N := by
    have : 0 < m+n := by omega
    positivity
  let ε := (100 : ℝ)^N * (C * 2^n) / ((m+n : ℕ) : ℝ)^N
  have hs : ∀ k : ZMod (3 * 3^h), ¬3 ∣ k.val →
      ‖ZMod.dft (wordLaw n (h-i) (3^i)) k‖ ≤ ε := by
    intro k hk
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    exact scale_from_small (by omega) (norm_nonneg _) (hprim k hk)
  calc
    _ ≤ ((m+n : ℕ) : ℝ)^N * (3 * ε * ((m : ℝ)+2) * 2^m) :=
      mul_le_mul_of_nonneg_left (good_slice m n h i hle ε (by dsimp [ε]; positivity) hs) hpos.le
    _ = _ := by
      have he : ((m+n : ℕ) : ℝ)^N * ε = (100 : ℝ)^N * (C * 2^n) := by
        dsimp only [ε]
        rw [mul_comm, div_mul_cancel₀ _ hpos.ne']
      rw [pow_add (2 : ℝ)]
      linear_combination 3 * ((m : ℝ)+2) * 2^m * he

theorem slices_of_primitive {N : ℕ} (hyp : PrimitiveBound N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m n : ℕ, 54 ≤ m+n → m = 9*(m+n)/10 →
      ∀ h i : ℕ, i ≤ h → ((m+n : ℕ) : ℝ)^N * sliceError m n h i ≤
        K * (((m+n : ℕ) : ℝ)+2) * 2^(m+n) := by
  obtain ⟨C,hC,hprim⟩ := hyp
  obtain ⟨B,hB,hbin⟩ := bxm_binomial N
  let U := 4 * (100 : ℝ)^N * B
  let V := 3 * (100 : ℝ)^N * C
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  refine ⟨U+V, add_nonneg hU hV, ?_⟩
  intro m n ht hm h i hi
  by_cases hb : 51*(m+n) < 100*h ∨ 100*(h-i) < 3*(m+n)
  · refine (loss_level (N := N) (m := m) (n := n) hi (by omega) hB hbin hb).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (le_add_of_nonneg_right hV : U ≤ U+V).trans
      (le_mul_of_one_le_right (add_nonneg hU hV) (by linarith [Nat.cast_nonneg (α := ℝ) (m+n)]))
  · have hu : 100*h ≤ 51*(m+n) := by omega
    have hl : 3*(m+n) ≤ 100*(h-i) := by omega
    refine (retained_level ht hm hu hl hC (hprim n i h hi)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hle : (m : ℝ) + 2 ≤ ((m+n : ℕ) : ℝ) + 2 := by
      rw [Nat.cast_add]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact mul_le_mul (le_add_of_nonneg_left hU : V ≤ U+V)
      hle (by positivity) (add_nonneg hU hV)

end CollatzRS20
