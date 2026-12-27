import HLChan.Composite194.main

/-!
Deleting a marked set of entries from the rough sum. A start is removed
only once even if two different entries are marked. The exceptional set
may vary with the square length and with the pattern.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.HardyLittlewood.Composite194
open MasterPackage.HardyLittlewood.ChanEndpoints
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.PrimeRoot

def touched (S s : Finset ℕ) (n : ℕ) : Prop :=
  ∃ i ∈ s, n + 1 + i ∈ S

def dropped (S s : Finset ℕ) (x : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 x, if touched S s n then ChanEndpoints.roughWeight s x n else 0

/-- Every touched start is recovered from one shift and one marked entry. -/
theorem touched_card (S s : Finset ℕ) (x : ℕ) :
    ((Finset.Icc 1 x).filter (touched S s)).card ≤ s.card * S.card := by
  let recover (w : ℕ × ℕ) := w.2 - (1 + w.1)
  have hsub : (Finset.Icc 1 x).filter (touched S s) ⊆ (s ×ˢ S).image recover := by
    intro n hn
    obtain ⟨i, hi, hq⟩ := (Finset.mem_filter.mp hn).2
    refine Finset.mem_image.mpr ⟨(i, n + 1 + i), Finset.mem_product.mpr ⟨hi, hq⟩, ?_⟩
    change n + 1 + i - (1 + i) = n
    omega
  exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_eq
    (by rw [Finset.card_product])

private theorem rough_abs {s : Finset ℕ} {x n : ℕ} (hx : 2 ≤ x)
    (hs : s ⊆ Finset.range x) (hn : n ∈ Finset.Icc 1 x) :
    |roughWeight s x n| ≤ (2 * Real.log (x : ℝ)) ^ s.card := by
  have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : 0 < (x : ℝ) := by linarith
  have hL : 0 ≤ 2 * Real.log (x : ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hp (i : ℕ) : 0 ≤ Real.log ((n + 1 + i : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + 1 + i by omega))
  by_cases hr : cut x < (tupleProduct s n).minFac
  · rw [roughWeight, if_pos hr, mul_one, weight]
    by_cases hz : cut x < n
    · have hprod : 0 ≤ ∏ i ∈ s, Real.log ((n + 1 + i : ℕ) : ℝ) :=
        Finset.prod_nonneg (fun i _ => hp i)
      rw [if_pos hz, abs_of_nonneg hprod]
      calc
        _ ≤ ∏ _i ∈ s, 2 * Real.log (x : ℝ) := by
          refine Finset.prod_le_prod (fun i _ => hp i) ?_
          intro i hi
          have hnx := (Finset.mem_Icc.mp hn).2
          have hix := Finset.mem_range.mp (hs hi)
          have hle : ((n + 1 + i : ℕ) : ℝ) ≤ 2 * (x : ℝ) := by
            exact_mod_cast (show n + 1 + i ≤ 2 * x by omega)
          refine (Real.log_le_log (by positivity) hle).trans ?_
          rw [Real.log_mul (by norm_num) hx0.ne']
          linarith only [Real.log_le_log (by norm_num) hx2]
        _ = _ := by rw [Finset.prod_const]
    · rw [if_neg hz, abs_zero]
      exact pow_nonneg hL _
  · rw [roughWeight, if_neg hr, mul_zero, abs_zero]
    exact pow_nonneg hL _

theorem dropped_le (S : Finset ℕ) {s : Finset ℕ} {x : ℕ}
    (hx : 2 ≤ x) (hs : s ⊆ Finset.range x) :
    |dropped S s x| ≤ (s.card : ℝ) * (S.card : ℝ) * (2 * Real.log (x : ℝ)) ^ s.card := by
  let A := (Finset.Icc 1 x).filter (touched S s)
  have hc : (A.card : ℝ) ≤ (s.card : ℝ) * (S.card : ℝ) := by
    exact_mod_cast touched_card S s x
  have hl : 0 ≤ Real.log (x : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
  rw [dropped, ← Finset.sum_filter (touched S s) (roughWeight s x)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ A, (2 * Real.log (x : ℝ)) ^ s.card :=
      Finset.sum_le_sum fun _ hn => rough_abs hx hs (Finset.mem_filter.mp hn).1
    _ = (A.card : ℝ) * (2 * Real.log (x : ℝ)) ^ s.card := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

/-- The threshold is independent of the marked set and of the shifts. -/
theorem dropped_uniform (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ S : Finset ℕ, S.card ≤ 2 * t → ∀ s ∈ box k (t ^ 2),
      (dropped S s (t ^ 2)) ^ 2 ≤ ((t : ℝ) ^ 2) ^ (1 + ε) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (absorb_log_power (2 * k) ((2 * (k : ℝ)) ^ 2 * (2 : ℝ) ^ (2 * k)) he)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop k] with t ht hkt
  intro S hS s hs
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
  have hts : t ≤ t ^ 2 := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (show 1 ≤ t by omega) (by decide : (1 : ℕ) ≤ 2)
  have ht0 : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hS' : (S.card : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hS
  have hl : 0 ≤ Real.log ((t ^ 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ t ^ 2 by omega))
  have hb := dropped_le S (hk.trans (hkt.trans hts)) hsub
  rw [hcard] at hb
  let L := 2 * Real.log ((t ^ 2 : ℕ) : ℝ)
  have hbound : |dropped S s (t ^ 2)| ≤ (t : ℝ) * (2 * (k : ℝ) * L ^ k) := by
    calc
      _ ≤ (k : ℝ) * (S.card : ℝ) * L ^ k := hb
      _ ≤ (k : ℝ) * (2 * (t : ℝ)) * L ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS' (Nat.cast_nonneg k))
          (pow_nonneg (mul_nonneg (by norm_num) hl) _)
      _ = _ := by ring
  have hpow : (2 * (k : ℝ) * L ^ k) ^ 2 ≤ ((t : ℝ) ^ 2) ^ ε := by
    unfold L
    rw [mul_pow, ← pow_mul, Nat.mul_comm k 2,
      mul_pow (2 : ℝ) (Real.log ((t ^ 2 : ℕ) : ℝ)), ← mul_assoc]
    exact (hN (t ^ 2) (ht.trans hts)).trans_eq (by rw [Nat.cast_pow])
  calc
    _ = |dropped S s (t ^ 2)| ^ 2 := (sq_abs _).symm
    _ ≤ ((t : ℝ) * (2 * (k : ℝ) * L ^ k)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hbound _
    _ = (t : ℝ) ^ 2 * (2 * (k : ℝ) * L ^ k) ^ 2 := by rw [mul_pow]
    _ ≤ (t : ℝ) ^ 2 * ((t : ℝ) ^ 2) ^ ε :=
      mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
    _ = _ := by rw [Real.rpow_add (pow_pos ht0 2), Real.rpow_one]

end MasterPackage.HardyLittlewood.PrimeRoot
