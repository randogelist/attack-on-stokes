import PNorm.SCBAnalysis.Spine.Density

/-!
The zero branch of (1). Each incorrect code may have its own finite
initial segment of passing stages. There is no uniform cutoff in w.
-/
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology
namespace PNorm.SCBAnalysis

def StageSound (Correct Pass : ℕ → Prop) : Prop :=
  ∀ w, ¬ Correct w → ∃ N : ℕ, ∀ k : ℕ, N ≤ 2 ^ w * (2 * k + 1) →
    ¬ Pass (2 ^ w * (2 * k + 1))

def stages (Pass : ℕ → Prop) (Y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (Y + 1)).filter (fun n => 0 < n ∧ Pass n)

def stageRatio (Pass : ℕ → Prop) (Y : ℕ) : ℝ :=
  ((stages Pass Y).card : ℝ) / (Y : ℝ)

/-- Excluding the first W progressions leaves only multiples of 2^W
after a finite initial segment, whose size is allowed to depend on W. -/
theorem stage_multiples {Correct Pass : ℕ → Prop} (h : StageSound Correct Pass)
    (hz : alpha Correct = 0) (W : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, Pass n → 2 ^ W ∣ n := by
  induction W with
  | zero => exact ⟨0, fun n _ _ => by simp⟩
  | succ W ih =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨B, hB⟩ := h W (fun hw => (alpha_eq_zero_iff Correct).mp hz ⟨W, hw⟩)
    refine ⟨max A B, ?_⟩
    intro n hn hp
    have hBn := (le_max_right A B).trans hn
    obtain ⟨k, hk⟩ := hA n ((le_max_left A B).trans hn) hp
    by_cases he : k = 2 * (k / 2)
    · refine ⟨k / 2, ?_⟩
      calc
        n = 2 ^ W * k := hk
        _ = 2 ^ W * (2 * (k / 2)) := congrArg (fun x : ℕ => 2 ^ W * x) he
        _ = 2 ^ (W + 1) * (k / 2) := by rw [pow_succ, mul_assoc]
    · have ho : k = 2 * (k / 2) + 1 := by omega
      have hh := hk.trans (congrArg (fun x : ℕ => 2 ^ W * x) ho)
      rw [hh] at hBn hp
      exact (hB (k / 2) hBn hp).elim

theorem stages_card_le {Pass : ℕ → Prop} {N m : ℕ} (hm : 0 < m)
    (h : ∀ n ≥ N, Pass n → m ∣ n) (Y : ℕ) :
    (stages Pass Y).card ≤ N + (Y / m + 1) := by
  classical
  let s := (Finset.range (Y / m + 1)).image (fun j => m * j)
  have hsub : stages Pass Y ⊆ Finset.range N ∪ s := by
    intro n hn
    obtain ⟨hn', _, hp⟩ := Finset.mem_filter.mp (show n ∈
      (Finset.range (Y + 1)).filter (fun j => 0 < j ∧ Pass j) from hn)
    apply Finset.mem_union.mpr
    by_cases he : n < N
    · exact Or.inl (Finset.mem_range.mpr he)
    obtain ⟨j, hj⟩ := h n (le_of_not_gt he) hp
    have hle : n ≤ Y := Nat.le_of_lt_succ (Finset.mem_range.mp hn')
    have hj' : j ≤ Y / m := (Nat.le_div_iff_mul_le hm).mpr
      ((Nat.mul_comm j m).le.trans (hj.ge.trans hle))
    exact Or.inr (Finset.mem_image.mpr
      ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj'), hj.symm⟩)
  calc
    _ ≤ (Finset.range N ∪ s).card := Finset.card_le_card hsub
    _ ≤ (Finset.range N).card + s.card := Finset.card_union_le _ _
    _ ≤ (Finset.range N).card + (Finset.range (Y / m + 1)).card :=
      add_le_add le_rfl Finset.card_image_le
    _ = _ := by rw [Finset.card_range, Finset.card_range]

theorem stageRatio_bound {Pass : ℕ → Prop} {N m : ℕ} (hm : 0 < m)
    (h : ∀ n ≥ N, Pass n → m ∣ n) {Y : ℕ} (hY : 0 < Y) :
    stageRatio Pass Y ≤ ((N : ℝ) + 1) / Y + 1 / (m : ℝ) := by
  have hp : (0 : ℝ) < Y := by exact_mod_cast hY
  have hq : (0 : ℝ) < m := by exact_mod_cast hm
  have hcount : ((stages Pass Y).card : ℝ) ≤
      (N : ℝ) + ((↑(Y / m) : ℝ) + 1) := by exact_mod_cast stages_card_le hm h Y
  have hdiv : (↑(Y / m) : ℝ) ≤ (Y : ℝ) / m := by
    apply (le_div_iff₀ hq).mpr
    exact_mod_cast Nat.div_mul_le_self Y m
  unfold stageRatio
  apply (div_le_iff₀ hp).mpr
  rw [add_mul, div_mul_cancel₀ _ hp.ne', div_mul_eq_mul_div, one_mul]
  linarith only [hcount, hdiv]

/-- Passing-stage density tends to the same zero as the series.
This implication does not assume the existence of the stage limit. -/
theorem stages_zero {Correct Pass : ℕ → Prop} (h : StageSound Correct Pass)
    (hz : alpha Correct = 0) : Tendsto (stageRatio Pass) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun Y => ha.trans_le (show 0 ≤ stageRatio Pass Y by
      unfold stageRatio
      positivity)
  · intro ε hε
    have hh := half_pos hε
    have hg : Tendsto (fun w : ℕ => (1 / 2 : ℝ) ^ w) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hsmall : ∀ᶠ w : ℕ in atTop, (1 / 2 : ℝ) ^ w < ε / 2 :=
      hg.eventually (gt_mem_nhds hh)
    obtain ⟨W, hw⟩ := hsmall.exists
    have hw' : 1 / (↑(2 ^ W : ℕ) : ℝ) < ε / 2 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow] using hw
    obtain ⟨N, hN⟩ := stage_multiples h hz W
    have ht := tendsto_const_div_atTop_nhds_zero_nat ((N : ℝ) + 1)
    have htail : ∀ᶠ Y : ℕ in atTop, ((N : ℝ) + 1) / Y < ε / 2 :=
      ht.eventually (gt_mem_nhds hh)
    refine ((eventually_ge_atTop (1 : ℕ)).and htail).mono ?_
    intro Y hy
    have hb := stageRatio_bound (pow_pos (by decide : 0 < (2 : ℕ)) W) hN
      (show 0 < Y from hy.1)
    exact hb.trans_lt ((add_lt_add hy.2 hw').trans_eq (add_halves ε))

end PNorm.SCBAnalysis
end
