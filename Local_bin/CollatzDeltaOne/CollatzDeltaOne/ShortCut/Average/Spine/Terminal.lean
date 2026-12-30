import CollatzDeltaOne.ShortCut.Average.Spine.Checkpoints
import CollatzUniformPrefixBound.Spine.Block
import CollatzUniformPrefixBound.Spine.Parity

/-! A deterministic terminal estimate from the r7 word moment. The
supremum is over full, untested finite sums, allowing the cut node
to vary. It dominates the stopped average used in the paper. -/
namespace CollatzDeltaOne.ShortCut.Average
open Finset CollatzAP CollatzUniformPrefixBound
open ConditionalClosure.Reciprocal20
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem eq_record (t n : ℕ) : Inverse.odds t n = recordOdds t n := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    rw [Inverse.odds_cut t 1, recordOdds]
    change Inverse.odds t (H n) + (0 + n%2) =
      recordOdds t (H n) + (if n%2 = 0 then 0 else 1)
    rw [ih]
    split <;> omega

def starts (s t k y : ℕ) : Finset ℕ :=
  (Inverse.layer (s+t)).filter fun n => orbit t n = y ∧ Inverse.odds t n = k

theorem mem_starts {s t k y n : ℕ} (hn : n ∈ starts s t k y) :
    orbit t n = y ∧ Inverse.odds t n = k := by
  unfold starts at hn
  exact (mem_filter.mp hn).2

def nodePart (s t k y : ℕ) : ℝ :=
  ∑ n ∈ starts s t k y, Inverse.factor t n

theorem node_nonneg (s t k y : ℕ) : 0 ≤ nodePart s t k y := by
  unfold nodePart
  exact Finset.sum_nonneg fun n _ => Inverse.factor_nonneg t n

theorem node_le_part (s t k y : ℕ) : nodePart s t k y ≤ part s t k := by
  unfold nodePart starts part
  rw [sum_filter]
  refine sum_le_sum fun n _ => ?_
  have h := Inverse.factor_nonneg t n
  by_cases he : orbit t n = y <;> by_cases ho : Inverse.odds t n = k <;>
    simp [he, ho, h]

private theorem inj_word (s t k y : ℕ) :
    Set.InjOn (parityWord t) ↑(starts s t k y) := by
  intro a ha b hb he
  change a ∈ starts s t k y at ha
  change b ∈ starts s t k y at hb
  have ha' := (mem_starts ha).1
  have hb' := (mem_starts hb).1
  have h := parityWord_affine t a
  rw [ha', he] at h
  have h' := parityWord_affine t b
  rw [hb'] at h'
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ wt (parityWord t b))
    (Nat.add_right_cancel (h.symm.trans h'))

/-- Each length is bounded by the unrestricted exponential moment of
all binary words. The weights on the left are those of actual starts. -/
theorem node_decay (s t k y : ℕ) :
    nodePart s t k y ≤ 9^k * (2/3:ℝ)^t := by
  let f : Word t → ℝ := fun w => ((1:ℝ)/3)^wt w
  have hsum : (∑ n ∈ starts s t k y, f (parityWord t n)) ≤ (1+(1:ℝ)/3)^t := by
    calc
      _ = ∑ w ∈ (starts s t k y).image (parityWord t), f w := by
        rw [sum_image (inj_word s t k y)]
      _ ≤ ∑ w : Word t, f w :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun w _ _ => by dsimp only [f]; positivity)
      _ = _ := weight_moment t ((1:ℝ)/3)
  have he : (9:ℝ)^k * (1/3:ℝ)^k = 3^k := by
    rw [← mul_pow, show (9:ℝ)*(1/3) = 3 by norm_num]
  calc
    _ = ((9:ℝ)^k / 2^t) * ∑ n ∈ starts s t k y, f (parityWord t n) := by
      unfold nodePart
      rw [mul_sum]
      refine sum_congr rfl fun n hn => ?_
      have ho := (mem_starts hn).2
      dsimp only [f, Inverse.factor]
      rw [parityWord_wt, ← eq_record, ho, div_mul_eq_mul_div, he]
    _ ≤ ((9:ℝ)^k / 2^t) * (1+(1:ℝ)/3)^t :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by
      rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow,
        show (1+(1:ℝ)/3)/2 = (2:ℝ)/3 by norm_num]

private theorem prefix_estimate (s k y m : ℕ) :
    (∑ t ∈ Ico k (8*k+m), nodePart s t k y) +
      3 * (9:ℝ)^k * (2/3:ℝ)^(8*k+m) ≤
    strip s k + 3 * (9:ℝ)^k * (2/3:ℝ)^(8*k) := by
  induction m with
  | zero =>
    simp only [Nat.add_zero]
    unfold strip
    exact add_le_add (sum_le_sum fun t _ => node_le_part s t k y) le_rfl
  | succ m ih =>
    have hu : Ico k (8*k+(m+1)) = insert (8*k+m) (Ico k (8*k+m)) := by
      ext t
      simp only [mem_insert, mem_Ico]
      omega
    have hn : 8*k+m ∉ Ico k (8*k+m) := by simp
    rw [hu, sum_insert hn, ← Nat.add_assoc, pow_succ]
    linarith only [ih, node_decay s (8*k+m) k y]

private theorem tail_small (k : ℕ) (hk : 6 ≤ k) :
    3 * (9:ℝ)^k * (2/3:ℝ)^(8*k) ≤ (1:ℝ)/100 := by
  rw [pow_mul, mul_assoc, ← mul_pow]
  have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 9 * (2/3:ℝ)^8)
    (by norm_num) hk
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3)).trans (by norm_num)

theorem finite_terminal (s k y m : ℕ) (hk : 6 ≤ k) :
    ∑ t ∈ Ico k m, nodePart s t k y ≤ strip s k + (1:ℝ)/100 := by
  have hs : Ico k m ⊆ Ico k (8*k+m) := by
    intro t ht
    rw [mem_Ico] at ht ⊢
    omega
  have hu : (∑ t ∈ Ico k m, nodePart s t k y) ≤
      ∑ t ∈ Ico k (8*k+m), nodePart s t k y :=
    sum_le_sum_of_subset_of_nonneg hs (fun t _ _ => node_nonneg _ _ _ _)
  have hn : (0:ℝ) ≤ 3 * (9:ℝ)^k * (2/3:ℝ)^(8*k+m) := by positivity
  linarith only [hu, hn, prefix_estimate s k y m, tail_small k hk]

def totals (s k : ℕ) : Set ℝ :=
  {z | ∃ y m : ℕ, z = ∑ t ∈ Ico k m, nodePart s t k y}

theorem totals_nonempty (s k : ℕ) : (totals s k).Nonempty :=
  ⟨(∑ t ∈ Ico k 0, nodePart s t k 0),0,0,rfl⟩

theorem totals_upper (s k : ℕ) (hk : 6 ≤ k) :
    sSup (totals s k) ≤ strip s k + (1:ℝ)/100 := by
  apply csSup_le (totals_nonempty s k)
  rintro z ⟨y,m,rfl⟩
  exact finite_terminal s k y m hk

/-- Domination by the unrestricted node sums suffices. No assumed
numerical estimate on the terminal tail or injection is needed. -/
theorem strips_of_domination {r h : ℕ → ℕ} {P M : ℕ → ℝ}
    {G : ℕ → ℕ → ℝ} {b c : ℕ → ℝ} {s k₀ : ℕ}
    (H : CheckpointBounds r h P M G b c) (hstart : r 0 ≤ k₀) (h₆ : 6 ≤ k₀)
    (dom : ∀ j k, k₀ ≤ k → r j ≤ k → k < r (j+1) →
      G j k ≤ sSup (totals s k)) : StripBound s k₀ := by
  intro k hk
  obtain ⟨j,hl,hu⟩ := H.covers k (hstart.trans hk)
  have h1 := H.intermediate hl hu.le
  have h2 := dom j k hk hl hu
  have h3 := totals_upper s k (h₆.trans hk)
  linarith only [h1,h2,h3]

end
end CollatzDeltaOne.ShortCut.Average
