import HLChan.Composite194.Spine.Norm
import HLChan.Composite194.Spine.Translation

/-! Translating a pattern changes only the two end intervals of its raw sum. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.Composite194

private def endSum (s : Finset ℕ) (i : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 i, (ShiftPattern.mk s).toAffineSystem.mangoldtProduct (n + 1)

private theorem variation_eq (x i : ℕ) (s : Finset ℕ) :
    chanError ⟨shift i s⟩ x - chanError ⟨s⟩ x =
      endSum (shift x s) i - endSum s i := by
  have hi := chan_translate i x s
  rw [Nat.add_comm i x] at hi
  calc
    _ = chanError ⟨shift x s⟩ i - chanError ⟨s⟩ i := by
      linarith only [hi, chan_translate x i s]
    _ = _ := by
      unfold chanError endSum
      rw [singularSeries_shift]
      ring

private theorem endSum_bounds {x i k : ℕ} {s : Finset ℕ}
    (hx : 3 ≤ x) (hi : i ≤ x) (hs : s ⊆ Finset.range (x + x)) (hc : s.card = k) :
    0 ≤ endSum s i ∧ endSum s i ≤ (i : ℝ) * (2 * Real.log (x : ℝ)) ^ k := by
  have hx3 : (3 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : 0 < (x : ℝ) := by linarith
  have hlog : Real.log (3 * (x : ℝ)) ≤ 2 * Real.log (x : ℝ) := by
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hx0.ne']
    linarith only [Real.log_le_log (by norm_num) hx3]
  unfold endSum
  constructor
  · apply Finset.sum_nonneg
    intro n _
    rw [mangoldt_forms]
    exact Finset.prod_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  · calc
      _ ≤ ∑ _n ∈ Finset.Icc 1 i, (2 * Real.log (x : ℝ)) ^ k := by
        apply Finset.sum_le_sum
        intro n hn
        have hn' := (Finset.mem_Icc.mp hn).2
        rw [mangoldt_forms]
        calc
          _ ≤ ∏ _h ∈ s, (2 * Real.log (x : ℝ)) := by
            apply Finset.prod_le_prod (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
            intro h hh
            have hh' := Finset.mem_range.mp (hs hh)
            have hle : n + 1 + h ≤ 3 * x := by omega
            have hle' : ((n + 1 + h : ℕ) : ℝ) ≤ 3 * (x : ℝ) := by exact_mod_cast hle
            exact (ArithmeticFunction.vonMangoldt_le_log (n := n + 1 + h)).trans
              ((Real.log_le_log (by positivity) hle').trans hlog)
          _ = _ := by rw [Finset.prod_const, hc]
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, show (Finset.Icc 1 i).card = i by
          simp [Nat.card_Icc]]

private theorem variation_bound {x i k : ℕ} {s : Finset ℕ}
    (hx : 3 ≤ x) (hi : i ≤ x) (hs : s ⊆ Finset.range x) (hc : s.card = k) :
    (chanError ⟨shift i s⟩ x - chanError ⟨s⟩ x) ^ 2 ≤
      (i : ℝ) ^ 2 * ((2 * Real.log (x : ℝ)) ^ k) ^ 2 := by
  have hsub : s ⊆ Finset.range (x + x) := hs.trans (Finset.range_mono (by omega))
  obtain ⟨ha, ha'⟩ := endSum_bounds hx hi (shift_subset_range x hs) ((shift_card x s).trans hc)
  obtain ⟨hb, hb'⟩ := endSum_bounds hx hi hsub hc
  rw [variation_eq, ← mul_pow]
  let M := (i : ℝ) * (2 * Real.log (x : ℝ)) ^ k
  have hp : 0 ≤ M + (endSum (shift x s) i - endSum s i) := by
    unfold M
    linarith only [ha, hb']
  have hn : 0 ≤ M - (endSum (shift x s) i - endSum s i) := by
    unfold M
    linarith only [ha', hb]
  unfold M at hp hn
  nlinarith only [mul_nonneg hp hn]

/-- Every translate in a cell of size t has the same uniform variation bound.
The starting pattern alone needs to lie in the square box. -/
theorem variation_uniform (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ s ∈ box k (t ^ 2), ∀ i : ℕ, i ≤ t →
      (chanError ⟨shift i s⟩ (t ^ 2) - chanError ⟨s⟩ (t ^ 2)) ^ 2 ≤
        ((t : ℝ) ^ 2) ^ (1 + ε) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (ChanEndpoints.absorb_log_power (2 * k) ((2 : ℝ) ^ (2 * k)) he)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (k + 1)] with t ht hkt
  intro s hs i hi
  unfold box at hs
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
  have ht3 : 3 ≤ t := by omega
  have hts : t ≤ t ^ 2 := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (show 1 ≤ t by omega) (by decide : (1 : ℕ) ≤ 2)
  have ht0 : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hi' : (i : ℝ) ≤ t := by exact_mod_cast hi
  have hpow : ((2 * Real.log ((t ^ 2 : ℕ) : ℝ)) ^ k) ^ 2 ≤ ((t : ℝ) ^ 2) ^ ε := by
    rw [← pow_mul, Nat.mul_comm k 2, mul_pow]
    exact (hN (t ^ 2) (ht.trans hts)).trans_eq (by rw [Nat.cast_pow])
  calc
    _ ≤ (i : ℝ) ^ 2 * ((2 * Real.log ((t ^ 2 : ℕ) : ℝ)) ^ k) ^ 2 :=
      variation_bound (ht3.trans hts) (hi.trans hts) hsub hcard
    _ ≤ (t : ℝ) ^ 2 * ((t : ℝ) ^ 2) ^ ε :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg i) hi' 2) hpow (sq_nonneg _) (sq_nonneg _)
    _ = _ := by rw [Real.rpow_add (pow_pos ht0 2), Real.rpow_one]

end MasterPackage.HardyLittlewood.Composite194
