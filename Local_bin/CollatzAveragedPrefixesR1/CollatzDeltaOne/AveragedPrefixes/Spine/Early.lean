import CollatzDeltaOne.AveragedPrefixes.Spine.Definitions

/-!
Earlier ordinary hitting times by a fixed dilation. The hypothesis on
oldOdd is an input about the selected odd starts of HarvestTransfer §8.
The public, rounded 10.42818 coefficient alone does not supply it.
-/
namespace CollatzDeltaOne.AveragedPrefixes
noncomputable section
open Finset Filter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

/-- The conservative numerical margins behind HarvestTransfer §8. -/
theorem harvest_slack {γ u v t : ℝ}
    (hg : 0 < γ) (hu : γ ≤ 0.4150375)
    (h₁ : γ * v ≤ u - 64153 + 1958 + γ * 142458 + 0.0015)
    (h₂ : t ≤ u + (3 - γ) * v + 3.0015) :
    t + 19111 ≤ 3 * u / γ := by
  have hh : γ * v ≤ u - 3069 := by linarith
  have ha := mul_le_mul_of_nonneg_left hh (show 0 ≤ 3 - γ by linarith)
  have hb := mul_le_mul_of_nonneg_left h₂ hg.le
  apply (le_div_iff₀ hg).mpr
  linarith only [ha, hb, hu]

private theorem delay (x t : ℕ) (h : step^[t] x = 1) (k : ℕ) :
    step^[t+k] (2^k*x) = 1 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    change step^[t+k+1] (2^(k+1)*x) = 1
    rw [Function.iterate_succ_apply, pow_succ',
      Nat.mul_assoc, show step (2*(2^k*x)) = 2^k*x by
        generalize 2^k*x = y
        unfold step
        split <;> omega]
    exact ih

private theorem next_hit (x t : ℕ) (ho : Odd x) (h : step^[t] x = 1) :
    step^[t+1] ((3*x+1)/2) = 1 := by
  have h₃ : step^[3] 1 = 1 := by decide
  have h' : step^[3+t] x = 1 := by rw [Function.iterate_add_apply, h, h₃]
  have h₂ : step^[2] x = (3*x+1)/2 := by
    obtain ⟨j, hj⟩ := ho
    change step (step x) = _
    have hx : step x = 3*x+1 := by unfold step; split <;> omega
    rw [hx]
    unfold step
    split <;> omega
  rw [show 3+t = t+1+2 by omega, Function.iterate_add_apply, h₂] at h'
  exact h'

private def dil : ℕ := 2^9340

private theorem dil_pos : 0 < dil := by unfold dil; positivity

private theorem clock_gain {x : ℕ} {c : ℝ} (hx : 1 ≤ x)
    (h2 : 7.22 < c * Real.log 2) :
    c * Real.log (x : ℝ) + 67341 ≤ c * Real.log ((dil*x : ℕ) : ℝ) := by
  have hx' : (0 : ℝ) < x := Nat.cast_pos.mpr hx
  have hD : (0 : ℝ) < dil := by exact_mod_cast dil_pos
  rw [Nat.cast_mul, Real.log_mul hD.ne' hx'.ne']
  have hlog : Real.log (dil : ℝ) = (9340 : ℝ) * Real.log 2 := by
    unfold dil
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_ofNat]
  rw [hlog]
  linarith only [h2]

private def progIdx (x : ℕ) : ℕ := (dil * ((3*x+1)/2)) / 3

private theorem prog_eq {x : ℕ} (h : Odd x) :
    3 * progIdx x + 2 = dil * ((3*x+1)/2) := by
  have hm : dil % 3 = 1 := by unfold dil; decide +kernel
  have hz : (3*x+1)/2 % 3 = 2 := by obtain ⟨j,hj⟩ := h; omega
  have hr : dil * ((3*x+1)/2) % 3 = 2 := by rw [Nat.mul_mod, hm, hz]
  unfold progIdx
  have hdiv := Nat.mod_add_div (dil * ((3*x+1)/2)) 3
  rw [hr, Nat.add_comm] at hdiv
  exact hdiv

private theorem prog_inj {x y : ℕ} (hx : Odd x) (hy : Odd y)
    (e : progIdx x = progIdx y) : x = y := by
  have he : dil * ((3*x+1)/2) = dil * ((3*y+1)/2) := by
    rw [← prog_eq hx, ← prog_eq hy, e]
  have eq := Nat.eq_of_mul_eq_mul_left dil_pos he
  omega

theorem early_cards {c : ℝ} (hc : 0 < c) (h2 : 7.22 < c * Real.log 2)
    (m n : ℕ) (hm : 2^9340*m ≤ n) :
    (oldOdd c m).card ≤ (earlySet c n).card ∧
    (oldOdd c m).card ≤ (earlyAP c n).card := by
  change dil*m ≤ n at hm
  constructor
  · apply Finset.card_le_card_of_injOn (fun x => dil*x)
    · intro x hx
      obtain ⟨hi, _, t, ht, hclock⟩ := mem_filter.mp hx
      obtain ⟨hx1, hxm⟩ := mem_Icc.mp hi
      have lo : 0 < dil*x := Nat.mul_pos dil_pos hx1
      have up := (Nat.mul_le_mul_left dil hxm).trans hm
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,up⟩, t+9340, delay x t ht 9340, ?_⟩
      have hgain := clock_gain hx1 h2
      push_cast at hclock hgain ⊢
      linarith only [hclock, hgain]
    · intro x _ y _ he
      exact Nat.eq_of_mul_eq_mul_left dil_pos he
  · apply Finset.card_le_card_of_injOn progIdx
    · intro x hx
      obtain ⟨hi, ho, t, ht, hclock⟩ := mem_filter.mp hx
      obtain ⟨hx1, hxm⟩ := mem_Icc.mp hi
      have up := (Nat.mul_le_mul_left dil hxm).trans hm
      have hi' : progIdx x < n := by
        have hle : (3*x+1)/2 ≤ x+x := by omega
        have h := Nat.mul_le_mul_left dil hle
        rw [Nat.mul_add, ← prog_eq ho] at h
        omega
      refine mem_filter.mpr ⟨mem_range.mpr hi', t+1+9340, ?_, ?_⟩
      · rw [prog_eq ho]
        exact delay _ _ (next_hit x t ho ht) 9340
      · have lo : 0 < dil*x := Nat.mul_pos dil_pos hx1
        have hlog := Real.log_le_log (show (0 : ℝ) < ((dil*x : ℕ) : ℝ) by exact_mod_cast lo)
          (show ((dil*x : ℕ) : ℝ) ≤ (n : ℝ) by exact_mod_cast up)
        have hgain := (clock_gain hx1 h2).trans (mul_le_mul_of_nonneg_left hlog hc.le)
        push_cast at hclock ⊢
        linarith only [hclock,hgain]
    · intro x hx y hy he
      exact prog_inj (mem_filter.mp hx).2.1 (mem_filter.mp hy).2.1 he

private theorem dilation_bound {m n o p : ℕ} (hm : m = n/dil) (hp : 1 ≤ m)
    (ho : m ≤ 2^37796 * o) (hop : o ≤ p) : n ≤ 2^47137 * p := by
  have hn : n < (m+1)*dil := by
    apply (Nat.div_lt_iff_lt_mul dil_pos).mp
    rw [← hm]
    omega
  have h : m+1 ≤ 2 * (2^37796 * p) := by
    have hu := ho.trans (Nat.mul_le_mul_left _ hop)
    omega
  refine hn.le.trans ((Nat.mul_le_mul_right dil h).trans_eq ?_)
  rw [show (47137 : ℕ) = 1+37796+9340 by decide, pow_add, pow_add, pow_one]
  unfold dil
  ac_rfl

theorem early_eventually {c : ℝ} (hc : 0 < c) (h2 : 7.22 < c * Real.log 2)
    (h : ∀ᶠ n : ℕ in atTop, n ≤ 2^37796 * (oldOdd c n).card) :
    ∀ᶠ n : ℕ in atTop, n ≤ 2^47137 * (earlySet c n).card ∧
        n ≤ 2^47137 * (earlyAP c n).card := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop ((n₀+1)*dil)] with n hn
  have hl := (Nat.le_div_iff_mul_le dil_pos).2 hn
  have hm : dil*(n/dil) ≤ n := Nat.mul_div_le n dil
  have ho := hn₀ (n/dil) ((Nat.le_succ n₀).trans hl)
  obtain ⟨ha,hb⟩ := early_cards hc h2 (n/dil) n hm
  have hp : 1 ≤ n/dil := (show 1 ≤ n₀+1 by omega).trans hl
  exact ⟨dilation_bound rfl hp ho ha, dilation_bound rfl hp ho hb⟩

private theorem early_liminf_ge (f : ℕ → ℕ) (hu : ∀ n, f n ≤ n)
    (he : ∀ᶠ n : ℕ in atTop, n ≤ 2^47137 * f n) :
    (1 : ℝ) / 2^47137 ≤ liminf (fun n : ℕ => (f n : ℝ) / n) atTop := by
  have hb : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·)
      (fun n : ℕ => (f n : ℝ) / n) := by
    refine ⟨1, ?_⟩
    change ∀ᶠ n : ℕ in atTop, (f n : ℝ) / (n : ℝ) ≤ 1
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    apply (div_le_iff₀ hn').mpr
    rw [one_mul]
    exact_mod_cast hu n
  apply le_liminf_of_le hb.isCoboundedUnder_ge
  filter_upwards [he, eventually_ge_atTop (1 : ℕ)] with n h hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  apply (div_le_div_iff₀ (by positivity) hn').mpr
  rw [one_mul, mul_comm (f n : ℝ)]
  exact_mod_cast h

theorem early_liminf {c : ℝ} (hc : 0 < c) (h2 : 7.22 < c * Real.log 2)
    (h : ∀ᶠ n : ℕ in atTop, n ≤ 2^37796 * (oldOdd c n).card) :
    (1 : ℝ) / 2^47137 ≤ liminf (fun n : ℕ => ((earlySet c n).card : ℝ) / n) atTop ∧
    (1 : ℝ) / 2^47137 ≤ liminf (fun n : ℕ => ((earlyAP c n).card : ℝ) / n) atTop := by
  have he := early_eventually hc h2 h
  constructor
  · apply early_liminf_ge (fun n => (earlySet c n).card) _ (he.mono fun _ hx => hx.1)
    intro n
    unfold earlySet
    exact (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc] <;> omega)
  · apply early_liminf_ge (fun n => (earlyAP c n).card) _ (he.mono fun _ hx => hx.2)
    intro n
    unfold earlyAP
    exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])

end
end CollatzDeltaOne.AveragedPrefixes
