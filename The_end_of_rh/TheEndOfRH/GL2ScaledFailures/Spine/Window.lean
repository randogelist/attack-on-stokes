import TheEndOfRH.GL2ScaledFailures.Spine.Count

set_option autoImplicit false
noncomputable section
namespace R07GL2.Scaled

open Filter GrandRHGL12.Arithmetic R07GL2.GoodGrid R07GL2.GoodEuler R07GL2.LitSym
open scoped NumberField ENNReal Topology Classical

universe u
variable {K : Type u} [Field K] [NumberField K]

private theorem onGrid_of_mesh {n k : ℕ} (hn : 0 < n)
    (lo : 1 / (n : ℝ) ≤ mesh n k) (hi : mesh n k ≤ 1 / 4) :
    OnGrid n k := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < (2 : ℝ)^n := by positivity
  unfold mesh at lo hi
  rw [div_le_div_iff₀ hn' hp, one_mul, mul_comm (k : ℝ)] at lo
  rw [div_le_div_iff₀ hp (by norm_num : (0 : ℝ) < 4), one_mul,
    mul_comm (k : ℝ)] at hi
  exact ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩

/-- Count a closed interval of grid points, allowing one point for rounding. -/
private theorem count_window (A : ℕ → ℝ → ℝ) {a b : ℝ} {n : ℕ}
    (hn : 0 < n) (ha : 1 / (n : ℝ) ≤ a) (hb : b ≤ 1 / 4)
    (hab : a ≤ b)
    (hfail : ∀ k : ℕ, OnGrid n k → a ≤ mesh n k → mesh n k ≤ b →
      |A n (mesh n k)| ≤ gate n) :
    (b-a) * (2 : ℝ)^n ≤ ((failures A n).card : ℝ) + 1 := by
  have hp : 0 < (2 : ℝ)^n := by positivity
  have ha0 : 0 ≤ a := le_trans (by positivity : 0 ≤ 1 / (n : ℝ)) ha
  have hb0 := ha0.trans hab
  let i := ⌈a * (2 : ℝ)^n⌉₊
  let j := ⌊b * (2 : ℝ)^n⌋₊
  have hs : Finset.Icc i j ⊆ failures A n := by
    intro k hk
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hk
    have hik : (i : ℝ) ≤ k := by exact_mod_cast h₁
    have hkj : (k : ℝ) ≤ j := by exact_mod_cast h₂
    have hl : a ≤ mesh n k := (le_div_iff₀ hp).mpr ((Nat.le_ceil (a * (2 : ℝ)^n)).trans hik)
    have hu : mesh n k ≤ b := (div_le_iff₀ hp).mpr
      (hkj.trans (Nat.floor_le (mul_nonneg hb0 hp.le)))
    have hg := onGrid_of_mesh hn (ha.trans hl) (hu.trans hb)
    have h4 : 4*k ≤ 2^n := hg.2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hg, hfail k hg hl hu⟩
  have hcard := Finset.card_le_card hs
  rw [Nat.card_Icc] at hcard
  have hnat : j + 1 ≤ (failures A n).card + i := by omega
  have hreal : (j : ℝ) + 1 ≤ ((failures A n).card : ℝ) + (i : ℝ) := by
    exact_mod_cast hnat
  have hi : (i : ℝ) < a * (2 : ℝ)^n + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg ha0 hp.le)
  have hj : b * (2 : ℝ)^n < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [sub_mul]
  linarith only [hi,hj,hreal]

/-- At a positive zero, one left-sided interval suffices even at t = 1/4. -/
theorem many_of_root {F : CuspEigen K} {V : ℝ → ℝ} {t L : ℝ}
    (hexp : Expansions F V) (ht : 0 < t) (hu : t ≤ 1/4) (hL : 0 < L)
    (bound : ∀ z ∈ Set.Icc (0 : ℝ) (1/4), |leading V z| ≤ L * |z-t|) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c * scale n ≤ ((failures (stage F) n).card : ℝ) := by
  let r : ℝ := 1 / (2 * L)
  have hr : 0 < r := by unfold r; positivity
  have hLr : L * r = 1/2 := by unfold r; field_simp <;> ring
  have hgate : Tendsto (fun n : ℕ => r * gate n) atTop (𝓝 0) := by
    simpa only [gate, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num)).const_mul r
  have hsmall : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlarge : Tendsto scale atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3/2)
  have ht2 : 0 < t / 2 := by positivity
  have ev₁ : ∀ᶠ n in atTop, r * gate n < t/2 := hgate.eventually (gt_mem_nhds ht2)
  have ev₂ : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) < t/2 := hsmall.eventually (gt_mem_nhds ht2)
  have ev₃ : ∀ᶠ n in atTop, 2/r ≤ scale n := hlarge.eventually (eventually_ge_atTop (2/r))
  refine ⟨r / 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, ev₁, ev₂, ev₃,
    approximation hexp] with n hn h₁ h₂ h₃ happrox
  have lo : 1 / (n : ℝ) ≤ t - r * gate n := by linarith only [h₁,h₂]
  have hpos := gate_pos n
  have hi : t - r * gate n ≤ t := sub_le_self _ (mul_nonneg hr.le hpos.le)
  have hc : (t - (t - r * gate n)) * (2 : ℝ)^n ≤
      ((failures (stage F) n).card : ℝ) + 1 := by
    refine count_window (stage F) (show 0 < n from hn) lo hu hi ?_
    intro k hk hlow hhigh
    have hm : mesh n k ∈ Set.Icc (0 : ℝ) (1/4) :=
      ⟨(by positivity : 0 ≤ 1 / (n : ℝ)).trans (lo.trans hlow), hhigh.trans hu⟩
    have dist : |mesh n k - t| ≤ r * gate n := by
      rw [abs_of_nonpos (sub_nonpos.mpr hhigh)]
      linarith only [hlow]
    have hb := (bound _ hm).trans (mul_le_mul_of_nonneg_left dist hL.le)
    rw [← mul_assoc, hLr] at hb
    obtain ⟨h₄,h₅⟩ := abs_le.mp (happrox k hk)
    obtain ⟨h₆,h₇⟩ := abs_le.mp hb
    exact abs_le.mpr ⟨by linarith only [h₄,h₆,hpos], by linarith only [h₅,h₇,hpos]⟩
  rw [sub_sub_cancel, mul_assoc, ← scale_eq] at hc
  have hg : 2 ≤ scale n * r := (div_le_iff₀ hr).mp h₃
  linarith only [hg,hc]

end R07GL2.Scaled
end
