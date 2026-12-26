import HLChan.Composite194.Spine.Lift

/-!
For the initial order the full-width estimate is equivalent to one wide
dyadic box at each sufficiently large square. The chosen box may vary.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.Composite194

/-- The original pair moment at full width, with B=x. -/
def WidePairs : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
    chanMoment 2 x x ≤ C * (x : ℝ) ^ (1 + ε) * (x : ℝ) ^ 2

theorem widePairs_of_chan (h : ChanAt 2) : WidePairs := by
  intro ε he
  obtain ⟨C, hC, hu⟩ := h ε he
  refine ⟨C, hC, ?_⟩
  filter_upwards [hu, eventually_ge_atTop (1 : ℕ)] with x hx hx'
  exact hx x hx' le_rfl

/-- A single wide dyadic width at each square, selected after t. -/
def PairSeed : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ n : ℕ, ∀ t : ℕ, n ≤ t → 2 ≤ t →
    ∃ B : ℕ, 1 ≤ B ∧ B ≤ t ^ 2 ∧ IsDyadic B ∧ t ^ 2 ≤ 4 * B ∧
      chanMoment 2 (t ^ 2) B ≤ C * ((t : ℝ) ^ 2) ^ (1 + ε) * (B : ℝ) ^ 2

theorem seed_of_wide (h : WidePairs) : PairSeed := by
  intro ε he
  obtain ⟨C, hC, hu⟩ := h ε he
  obtain ⟨n, hn⟩ := eventually_atTop.1 hu
  refine ⟨16 * C, by positivity, n, ?_⟩
  intro t ht ht'
  have ht2 : t ≤ t ^ 2 := by nlinarith
  have ht4 : 4 ≤ t ^ 2 := by nlinarith
  let a := (t ^ 2 + 3) / 4
  have ha : 1 ≤ a := by unfold a; omega
  obtain ⟨hw, hw', hd⟩ := width_spec a ha
  have ha' : t ^ 2 ≤ 4 * a := by unfold a; omega
  have hh : 2 * a ≤ t ^ 2 := by unfold a; omega
  have hl := hw'.trans hh
  have hr : t ^ 2 ≤ 4 * upperWidth a := by omega
  refine ⟨upperWidth a, ha.trans hw, hl, hd, hr, ?_⟩
  have hub := (moment_mono 2 (t ^ 2) hl).trans (hn (t ^ 2) (ht.trans ht2))
  rw [Nat.cast_pow] at hub
  have hr' : (t : ℝ) ^ 2 ≤ 4 * (upperWidth a : ℝ) := by exact_mod_cast hr
  exact hub.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sq_nonneg _) hr' 2) (by positivity :
      0 ≤ C * ((t : ℝ) ^ 2) ^ (1 + ε))).trans_eq (by ring))

private theorem resize_pair {ε C : ℝ} (he : 0 < ε) (hC : 0 < C)
    {u v x : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : u ≤ 36 * x) (hv' : v ≤ 36 * x)
    (hx : 0 ≤ x) :
    C * u ^ (1 + ε) * v ^ 2 ≤
      C * (36 : ℝ) ^ (1 + ε) * 36 ^ 2 * x ^ (1 + ε) * x ^ 2 := by
  calc
    _ ≤ C * (36 * x) ^ (1 + ε) * (36 * x) ^ 2 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hu hu' (by positivity)) hC.le)
        (pow_le_pow_left₀ hv hv' 2) (by positivity) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 36) hx]
      ring

/-- Two long correlations, each restricted to the same width 2x, suffice. -/
theorem wide_of_seed (h : PairSeed) : WidePairs := by
  intro ε he
  obtain ⟨C, hC, n, hseed⟩ := h ε he
  obtain ⟨D, hD, hl⟩ := length_control 2 le_rfl ε he
  obtain ⟨m, hm⟩ := eventually_atTop.1 hl
  let F := (2 * C + D) * (36 : ℝ) ^ (1 + ε) * 36 ^ 2
  have hF : 0 < F := by unfold F; positivity
  refine ⟨4 * F, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop ((n + 2) ^ 2), eventually_ge_atTop m,
    eventually_ge_atTop (1 : ℕ)] with x hx hx' hx1
  have aux (y : ℕ) (hlo : 8 * x ≤ y) (hhi : y ≤ 9 * x) :
      chanMoment 2 y (2 * x) ≤ F * (x : ℝ) ^ (1 + ε) * (x : ℝ) ^ 2 := by
    obtain ⟨hy, hy'⟩ := root_spec y (by omega)
    have ht : n + 2 ≤ upperRoot y := by
      by_contra! hlt
      have hh : (n + 2) ^ 2 ≤ upperRoot y ^ 2 := by omega
      exact (not_lt_of_ge hh)
        (pow_lt_pow_left₀ hlt (Nat.zero_le _) (by decide : (2 : ℕ) ≠ 0))
    obtain ⟨B, _, hB, _, hbig, hval⟩ := hseed (upperRoot y) (by omega) (by omega)
    have hmono := moment_mono 2 (upperRoot y ^ 2) (show 2 * x ≤ B by omega)
    have ha := hm y (by omega) (2 * x) (by omega) (by omega)
    have ht' : (upperRoot y : ℝ) ^ 2 ≤ 36 * (x : ℝ) := by
      exact_mod_cast (show upperRoot y ^ 2 ≤ 36 * x by omega)
    have hb' : (B : ℝ) ≤ 36 * (x : ℝ) := by exact_mod_cast (show B ≤ 36 * x by omega)
    have hy₀ : (y : ℝ) ≤ 36 * (x : ℝ) := by exact_mod_cast (show y ≤ 36 * x by omega)
    have hx₂ : ((2 * x : ℕ) : ℝ) ≤ 36 * (x : ℝ) := by
      exact_mod_cast (show 2 * x ≤ 36 * x by omega)
    have h₁ := hval.trans (resize_pair he hC (by positivity) (by positivity)
      ht' hb' (Nat.cast_nonneg x))
    have h₂ := resize_pair he hD (by positivity) (by positivity) hy₀ hx₂ (Nat.cast_nonneg x)
    unfold F
    linarith only [ha, hmono, h₁, h₂]
  have hc := moment_cut 2 (8 * x) (show x + x ≤ 2 * x by omega)
  linarith only [hc, aux (x + 8 * x) (by omega) (by omega), aux (8 * x) le_rfl (by omega)]

theorem pairSeed_iff_wide : PairSeed ↔ WidePairs := ⟨wide_of_seed, seed_of_wide⟩

end MasterPackage.HardyLittlewood.Composite194
