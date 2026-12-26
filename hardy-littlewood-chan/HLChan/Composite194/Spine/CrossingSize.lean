import HLChan.Composite194.Spine.RationalRow

/-!
A uniform subpower bound for the uncentered rational crossing contribution.
The two factors each use half of the prescribed exponent.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter
open MasterPackage.HardyLittlewood.ChanEndpoints
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.Composite194

private theorem crossing_ratLog_bound {R m x : ℕ} (hR : 0 < R) (hm : 0 < m)
    (hmax : m ≤ 2 * x) (hx : 2 ≤ x) (hl : 1 ≤ Real.log (x : ℝ)) :
    0 ≤ (ratLog R m : ℝ) ∧ (ratLog R m : ℝ) ≤ 3 * Real.log (x : ℝ) := by
  obtain ⟨hlow, hhigh⟩ := ratLog_bounds hR hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R from hR)
  have hinv : (1 : ℝ) / R ≤ 1 :=
    (div_le_iff₀ (by positivity : 0 < (R : ℝ))).mpr (by simpa only [one_mul] using hR1)
  have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : 0 < (x : ℝ) := by linarith
  have hmx : (m : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast hmax
  have hlog := Real.log_le_log (by positivity) hmx
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx0.ne'] at hlog
  refine ⟨(Real.log_nonneg hm1).trans hlow, ?_⟩
  linarith only [hhigh, hlog, hinv, hl, Real.log_le_log (by norm_num) hx2]

private theorem crossing_ratWeight_bound {R k x n : ℕ} {s : Finset ℕ}
    (hR : 0 < R) (hx : 2 ≤ x) (hl : 1 ≤ Real.log (x : ℝ))
    (hs : s ⊆ Finset.range x) (hc : s.card = k) (hn : n ≤ x) :
    |(ratWeight R s x n : ℝ)| ≤ (3 : ℝ) ^ k * Real.log (x : ℝ) ^ k := by
  by_cases hcut : cut x < n
  · rw [ratWeight, if_pos hcut]
    have hcast : ((∏ h ∈ s, ratLog R (n + 1 + h) : ℚ) : ℝ) =
        ∏ h ∈ s, (ratLog R (n + 1 + h) : ℝ) :=
      map_prod (Rat.castHom ℝ) (fun h => ratLog R (n + 1 + h)) s
    have hb (h : ℕ) (hh : h ∈ s) :
        0 ≤ (ratLog R (n + 1 + h) : ℝ) ∧
          (ratLog R (n + 1 + h) : ℝ) ≤ 3 * Real.log (x : ℝ) := by
      have hhx := Finset.mem_range.mp (hs hh)
      exact crossing_ratLog_bound hR (by omega) (by omega) hx hl
    have hp : 0 ≤ ∏ h ∈ s, (ratLog R (n + 1 + h) : ℝ) :=
      Finset.prod_nonneg (fun h hh => (hb h hh).1)
    rw [hcast, abs_of_nonneg hp]
    calc
      _ ≤ ∏ _h ∈ s, 3 * Real.log (x : ℝ) :=
        Finset.prod_le_prod (fun h hh => (hb h hh).1) (fun h hh => (hb h hh).2)
      _ = _ := by rw [Finset.prod_const, hc, mul_pow]
  · have hlog0 : 0 ≤ Real.log (x : ℝ) := zero_le_one.trans hl
    rw [ratWeight, if_neg hcut, Rat.cast_zero, abs_zero]
    exact mul_nonneg (by positivity) (pow_nonneg hlog0 k)

/-- The threshold is independent of the pattern and the starting point. -/
theorem crossing_size_uniform (k : ℕ) (hk : 2 ≤ k) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ x : ℕ in atTop, ∀ s ∈ box k x, ∀ n ∈ Finset.Icc 1 x,
      |((ratWeight (rowPrecision k x) s x n *
        ratCrossing (ChanEndpoints.cut x) (ChanEndpoints.tupleProduct s n) : ℚ) : ℝ)| ≤
        (x : ℝ) ^ δ := by
  have htend : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ), htend.eventually_ge_atTop 1,
      ChanEndpoints.omega_subpower 2 k (δ / 2) (half_pos hd),
      ChanEndpoints.absorb_log_power k ((3 : ℝ) ^ k) (half_pos hd)]
    with x hx hl hN hlog
  intro s hs n hn
  unfold box at hs
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
  have hn' := (Finset.mem_Icc.mp hn).2
  have hx0 : 0 < x := by omega
  have hx' : 0 < (x : ℝ) := by positivity
  have hR : 0 < rowPrecision k x := by
    have hk0 : 0 < k := by omega
    unfold rowPrecision
    positivity
  have hw := (crossing_ratWeight_bound hR hx hl hsub hcard hn').trans hlog
  have hpos : 0 < tupleProduct s n := by
    unfold tupleProduct
    exact Finset.prod_pos fun _ _ => by omega
  have hle : tupleProduct s n ≤ (2 * x) ^ k := by
    unfold tupleProduct
    calc
      _ ≤ ∏ _h ∈ s, 2 * x := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro h hh
        have hhx := Finset.mem_range.mp (hsub hh)
        omega
      _ = _ := by rw [Finset.prod_const, hcard]
  have hpow : (2 : ℝ) ^ (tupleProduct s n).primeFactors.card ≤ (x : ℝ) ^ (δ / 2) := by
    simpa only [Nat.cast_ofNat] using hN _ hpos.ne' hle
  have hcross := (ChanEndpoints.divisor_sums_le (cut x) _ hpos.ne').2.trans hpow
  rw [Rat.cast_mul, cast_ratCrossing, abs_mul]
  calc
    _ ≤ (x : ℝ) ^ (δ / 2) * (x : ℝ) ^ (δ / 2) :=
      mul_le_mul hw hcross (abs_nonneg _) (Real.rpow_nonneg hx'.le _)
    _ = _ := by rw [← Real.rpow_add hx', add_halves]

end MasterPackage.HardyLittlewood.Composite194
