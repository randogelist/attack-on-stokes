import HLChan.Spine.ChanEuler
import HLChan.Spine.ChanRough
import HLChan.Spine.ChanSmall
import HLChan.Spine.ChanOverlap

/-!
Pointwise estimates before summation over the shift box. All thresholds
depend only on k and the power saving allowance, even for an obstructed set.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped Classical

namespace MasterPackage.HardyLittlewood.ChanEndpoints

private theorem tuple_bounds {s : Finset ℕ} {n x k : ℕ} (hk : 2 ≤ k)
    (hs : s ⊆ Finset.range x) (hc : s.card = k) (hn : n ∈ Finset.Icc 1 x) :
    1 < tupleProduct s n ∧ tupleProduct s n ≤ (2 * x) ^ k := by
  obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hn
  constructor
  · have hpos : 0 < tupleProduct s n := by
      unfold tupleProduct
      exact Finset.prod_pos fun _ _ => by omega
    obtain ⟨h, hh⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    have hd : n + 1 + h ∣ tupleProduct s n :=
      Finset.dvd_prod_of_mem (fun a => n + 1 + a) hh
    exact lt_of_lt_of_le (by omega) (Nat.le_of_dvd hpos hd)
  · calc
      _ ≤ ∏ _h ∈ s, 2 * x := by
        unfold tupleProduct
        refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) ?_
        intro h hh
        have := Finset.mem_range.mp (hs hh)
        omega
      _ = _ := by rw [Finset.prod_const, hc]

private theorem uniform_weight {s : Finset ℕ} {x k : ℕ} {U : ℝ} (hx : 2 ≤ x)
    (hs : s ⊆ Finset.range x) (hc : s.card = k) (hu : 0 ≤ U)
    (hl : (2 : ℝ) ^ k * Real.log (x : ℝ) ^ k ≤ U) :
    ∀ n ∈ Finset.Icc 1 x, |weight s x n| ≤ U := by
  intro n hn
  have hn' := (Finset.mem_Icc.mp hn).2
  have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : 0 < (x : ℝ) := by linarith
  have hp (h : ℕ) : 0 ≤ Real.log ((n + 1 + h : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + 1 + h by omega))
  unfold weight
  split
  · have hnon : 0 ≤ ∏ h ∈ s, Real.log ((n + 1 + h : ℕ) : ℝ) :=
      Finset.prod_nonneg (fun h _ => hp h)
    rw [abs_of_nonneg hnon]
    calc
      _ ≤ ∏ _h ∈ s, 2 * Real.log (x : ℝ) := by
        refine Finset.prod_le_prod (fun h _ => hp h) ?_
        intro h hh
        have := Finset.mem_range.mp (hs hh)
        have hle : ((n + 1 + h : ℕ) : ℝ) ≤ 2 * (x : ℝ) := by
          exact_mod_cast (show n + 1 + h ≤ 2 * x by omega)
        refine (Real.log_le_log (by positivity) hle).trans ?_
        rw [Real.log_mul (by norm_num) hx0.ne']
        linarith only [Real.log_le_log (by norm_num) hx2]
      _ ≤ U := by rw [Finset.prod_const, hc, mul_pow]; exact hl
  · rw [abs_zero]; exact hu

private theorem cut_le_two_sqrt (x : ℕ) : (cut x : ℝ) ≤ 2 * Real.sqrt x := by
  have hz : (cut x : ℝ) ≤ Real.sqrt ((2 * x : ℕ) : ℝ) := Real.nat_sqrt_le_real_sqrt
  refine hz.trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  have he : (2 * Real.sqrt x) ^ 2 = 4 * (x : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg x)]
    ring
  rw [he, Nat.cast_mul, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg x)

private theorem defect_le {s : Finset ℕ} {x : ℕ} (hx : 0 < x)
    (ht : ∀ n ∈ Finset.Icc 1 x, 1 < tupleProduct s n)
    {U : ℝ} (hu : 1 ≤ U)
    (hr : |(∑ n ∈ Finset.Icc 1 x, (ShiftPattern.mk s).toAffineSystem.mangoldtProduct (n + 1)) -
      (∑ n ∈ Finset.Icc 1 x, roughWeight s x n)| ≤ Real.sqrt x * U)
    (hl : |(x : ℝ) * ((ShiftPattern.mk s).singularSeries - localMain s x)| ≤ Real.sqrt x * U)
    (he : |smallError s x| ≤ 2 * U * U * (cut x : ℝ)) :
    squareDefect s x ≤ 36 * (x : ℝ) * U ^ 4 := by
  have hz : 1 ≤ cut x := by
    unfold cut
    exact Nat.sqrt_pos.mpr (by omega)
  have hrough : |roughError s x| ≤ 2 * Real.sqrt x * U := by
    have hid : roughError s x =
        ((∑ n ∈ Finset.Icc 1 x, (ShiftPattern.mk s).toAffineSystem.mangoldtProduct (n + 1)) -
          (∑ n ∈ Finset.Icc 1 x, roughWeight s x n)) -
          (x : ℝ) * ((ShiftPattern.mk s).singularSeries - localMain s x) := by
      unfold roughError chanError
      ring
    rw [hid]
    exact ((abs_sub _ _).trans (add_le_add hr hl)).trans_eq (by ring)
  have hU : 0 ≤ U := zero_le_one.trans hu
  have hs : |smallError s x| ≤ 4 * Real.sqrt x * U ^ 2 := by
    exact (he.trans (mul_le_mul_of_nonneg_left (cut_le_two_sqrt x) (by positivity))).trans_eq
      (by ring)
  have hd : |defect s x| ≤ 6 * Real.sqrt x * U ^ 2 := by
    rw [defect_eq s hx hz ht]
    have hrough' : |roughError s x| ≤ 2 * Real.sqrt x * U ^ 2 := by
      rw [sq]
      exact hrough.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hU hu)
        (by positivity))
    exact ((abs_add_le _ _).trans (add_le_add hrough' hs)).trans_eq (by ring)
  unfold squareDefect
  calc
    _ = |defect s x| ^ 2 := (sq_abs _).symm
    _ ≤ (6 * Real.sqrt x * U ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd _
    _ = _ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg x)]
      ring

/-- Both estimates hold with a common threshold before counting the tuples. -/
theorem uniform_bounds (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ s : Finset ℕ, s ⊆ Finset.range x → s.card = k →
      squareDefect s x ≤ 36 * (x : ℝ) ^ (1 + ε) ∧
      absOverlap s x ≤ (49 * (k : ℝ) ^ 2) * (x : ℝ) ^ (1 + ε) := by
  let δ := ε / 4
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_ge_atTop (2 : ℕ), omega_subpower k 1 δ hd,
      omega_subpower 2 k δ hd, absorb_log_power k ((2 : ℝ) ^ k) hd,
      rough_uniform k hk δ hd, euler_uniform k hk δ hd]
    with x hx hq hN hlog hrough heuler
  intro s hs hc
  have hx0 : 0 < x := by omega
  have hx' : 0 < (x : ℝ) := by positivity
  let U := (x : ℝ) ^ δ
  have hu : 1 ≤ U := Real.one_le_rpow
    (by exact_mod_cast (show 1 ≤ x by omega)) hd.le
  have hU : 0 ≤ U := zero_le_one.trans hu
  have hw := uniform_weight hx hs hc hU hlog
  have hr : ∀ q ∈ Finset.Icc 1 (cut x), Squarefree q → (rootCount s q : ℝ) ≤ U := by
    intro q hmem hsq
    have hle : q ≤ (2 * x) ^ 1 := by
      rw [pow_one]
      exact (Finset.mem_Icc.mp hmem).2.trans (Nat.sqrt_le_self _)
    have hroot := root_count_le s hsq
    rw [hc] at hroot
    have hrq : (rootCount s q : ℝ) ≤ (k : ℝ) ^ q.primeFactors.card := by exact_mod_cast hroot
    exact hrq.trans (hq q hsq.ne_zero hle)
  have he' := small_error_le x s U U hU hU hw hr
  have ht (n : ℕ) (hn : n ∈ Finset.Icc 1 x) := tuple_bounds hk hs hc hn
  have hdiv : ∀ n ∈ Finset.Icc 1 x,
      |truncated (cut x) (tupleProduct s n)| ≤ U ∧
      |crossing (cut x) (tupleProduct s n)| ≤ U := by
    intro n hn
    obtain ⟨hl, hle⟩ := ht n hn
    have hne : tupleProduct s n ≠ 0 := by omega
    have hb : (2 : ℝ) ^ (tupleProduct s n).primeFactors.card ≤ U := by
      simpa only [Nat.cast_ofNat] using hN _ hne hle
    obtain ⟨ha, hb'⟩ := divisor_sums_le (cut x) _ hne
    exact ⟨ha.trans hb, hb'.trans hb⟩
  have hp : (x : ℝ) ^ ((1 / 2 : ℝ) + δ) = Real.sqrt x * U := by
    rw [Real.rpow_add hx', Real.sqrt_eq_rpow]
  have hscale : (x : ℝ) ^ (1 + ε) = (x : ℝ) * U ^ 4 := by
    unfold U
    rw [Real.rpow_add hx', Real.rpow_one, ← Real.rpow_mul_natCast hx'.le]
    rw [show δ * ((4 : ℕ) : ℝ) = ε by unfold δ; push_cast; ring]
  obtain ⟨hmain, htail⟩ := heuler s hs hc
  have htuple := hrough s hs hc
  rw [hp] at htuple htail
  constructor
  · have hb := defect_le (s := s) hx0 (fun n hn => (ht n hn).1) hu htuple htail he'
    exact hb.trans_eq (by rw [hscale]; ring)
  · have hrow := row_uniform_le hx0 hu hw hdiv hmain he'
    unfold absOverlap
    refine (overlap_le (M := 7 * U ^ 2) (by positivity) hrow).trans_eq ?_
    rw [hc, hscale]
    ring

end MasterPackage.HardyLittlewood.ChanEndpoints
