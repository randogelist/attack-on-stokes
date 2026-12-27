import HLChan.PrimeRoot.Spine.Deletion

/-!
The rough row with a finite set of forbidden entries. The deletion
acts only on starts. The full finite Euler product remains the center.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open MasterPackage.HardyLittlewood.Composite194
open MasterPackage.HardyLittlewood.ChanEndpoints
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.PrimeRoot

def roughQ (k x : ℕ) (s : Finset ℕ) (n : ℕ) : ℚ :=
  ratWeight (rowPrecision k x) s x n *
    (if cut x < (tupleProduct s n).minFac then (1 : ℚ) else 0)

def cleanQ (k x : ℕ) (S s : Finset ℕ) : ℚ :=
  (∑ n ∈ Finset.Icc 1 x, if touched S s n then (0 : ℚ) else roughQ k x s n) -
    (x : ℚ) * ratLocalMain s x

/-- Removing the same starts on both sides leaves only the weight errors. -/
theorem clean_difference (k x : ℕ) (S s : Finset ℕ) :
    (cleanQ k x S s : ℝ) -
      (((∑ n ∈ Finset.Icc 1 x, roughWeight s x n) - (x : ℝ) * localMain s x) -
        dropped S s x) =
      ∑ n ∈ Finset.Icc 1 x,
        if touched S s n then (0 : ℝ) else (roughQ k x s n : ℝ) - roughWeight s x n := by
  let f (n : ℕ) : ℚ := if touched S s n then 0 else roughQ k x s n
  have hc : ((∑ n ∈ Finset.Icc 1 x, f n : ℚ) : ℝ) =
      ∑ n ∈ Finset.Icc 1 x, (f n : ℝ) :=
    map_sum (Rat.castHom ℝ) f _
  calc
    _ = ∑ n ∈ Finset.Icc 1 x, ((f n : ℝ) - roughWeight s x n +
          (if touched S s n then roughWeight s x n else 0)) := by
      change (((∑ n ∈ Finset.Icc 1 x, f n) - (x : ℚ) * ratLocalMain s x : ℚ) : ℝ) -
        _ = _
      rw [Rat.cast_sub, hc, Rat.cast_mul, Rat.cast_natCast, cast_ratLocalMain,
        dropped, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro n _
      by_cases h : touched S s n <;> simp [f, h]

/-- Harmonic rounding costs at most one, uniformly in the deletion set. -/
theorem clean_rounding {k x : ℕ} (hk : 2 ≤ k) (hx : 1 ≤ x)
    (S : Finset ℕ) {s : Finset ℕ} (hs : s ∈ box k x) :
    |(cleanQ k x S s : ℝ) -
      (((∑ n ∈ Finset.Icc 1 x, roughWeight s x n) - (x : ℝ) * localMain s x) -
        dropped S s x)| ≤ 1 := by
  let R := rowPrecision k x
  let E := (k : ℝ) * (2 * (x : ℝ)) ^ k
  let D := 2 * (cut x : ℝ) + 1
  have hR : 0 < R := by
    have hk0 : 0 < k := by omega
    have hx0 : 0 < x := hx
    unfold R rowPrecision
    positivity
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hscale : (R : ℝ) = (x : ℝ) * E * D := by
    unfold R rowPrecision E D
    push_cast <;> ring
  have hE : 0 ≤ E / (R : ℝ) := by unfold E; positivity
  have hD : 1 ≤ D := le_add_of_nonneg_left (by positivity)
  rw [clean_difference]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ Finset.Icc 1 x, E / (R : ℝ) * D := by
      refine Finset.sum_le_sum ?_
      intro n hn
      refine le_trans ?_ (le_mul_of_one_le_right hE hD)
      by_cases h : touched S s n
      · rw [if_pos h, abs_zero]
        exact hE
      rw [if_neg h, roughQ, roughWeight]
      by_cases hp : cut x < (tupleProduct s n).minFac
      · simp only [if_pos hp, mul_one]
        exact ratWeight_error hR hx hn hs
      · simpa only [if_neg hp, mul_zero, Rat.cast_zero, sub_zero, abs_zero] using hE
    _ = (x : ℝ) * (E / (R : ℝ) * D) := by
      rw [Finset.sum_const, nsmul_eq_mul, show (Finset.Icc 1 x).card = x by
        simp [Nat.card_Icc]]
    _ = (x : ℝ) * E * D / (R : ℝ) := by ring
    _ = 1 := by rw [← hscale, div_self hR'.ne']

/-- The two analytic errors are the prime powers and the Euler-product tail. -/
theorem rough_center_uniform (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ s ∈ box k x,
      roughError s x ^ 2 ≤ 4 * (x : ℝ) ^ (1 + ε) := by
  let δ := ε / 2
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [rough_uniform k hk δ hd, euler_uniform k hk δ hd] with x hr hl
  intro s hs
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
  let U := (x : ℝ) ^ ((1 / 2 : ℝ) + δ)
  have hu : U ^ 2 = (x : ℝ) ^ (1 + ε) := by
    unfold U
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg x : (0 : ℝ) ≤ x),
      show ((1 / 2 : ℝ) + δ) * ((2 : ℕ) : ℝ) = 1 + ε by
        unfold δ; push_cast; ring]
  have hid : roughError s x =
      ((∑ n ∈ Finset.Icc 1 x, (ShiftPattern.mk s).toAffineSystem.mangoldtProduct (n + 1)) -
        (∑ n ∈ Finset.Icc 1 x, roughWeight s x n)) -
        (x : ℝ) * ((ShiftPattern.mk s).singularSeries - localMain s x) := by
    unfold roughError chanError
    ring
  have hb : |roughError s x| ≤ 2 * U := by
    rw [hid, two_mul]
    exact (abs_sub _ _).trans (add_le_add (hr s hsub hcard) (hl s hsub hcard).2)
  calc
    _ = |roughError s x| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * U) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb _
    _ = _ := by rw [mul_pow, hu] <;> ring

private theorem combine_clean {a b c L : ℝ} (ha : a ^ 2 ≤ 4 * L)
    (hb : b ^ 2 ≤ L) (hc : |c| ≤ 1) (hl : 1 ≤ L) :
    (a + (b - c)) ^ 2 ≤ 16 * L := by
  have hc' : c ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hc 2
  have hbc : (b - c) ^ 2 ≤ 4 * L := by
    nlinarith only [hb, hc', hl, sq_nonneg (b + c)]
  nlinarith only [ha, hbc, sq_nonneg (a - (b - c))]

/-- The exceptional entries may be chosen separately at each length and row. -/
theorem clean_uniform (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ S : Finset ℕ, S.card ≤ 2 * t → ∀ s ∈ box k (t ^ 2),
      (chanError ⟨s⟩ (t ^ 2) - (cleanQ k (t ^ 2) S s : ℝ)) ^ 2 ≤
        16 * ((t : ℝ) ^ 2) ^ (1 + ε) := by
  filter_upwards [eventual_squares (rough_center_uniform k hk ε he),
    dropped_uniform k hk ε he, eventually_ge_atTop (2 : ℕ)] with t hr hd ht
  intro S hS s hs
  have ha := hr s hs
  rw [Nat.cast_pow] at ha
  have hc := clean_rounding hk (show 1 ≤ t ^ 2 by nlinarith) S hs
  refine le_trans (le_of_eq ?_) (combine_clean ha (hd S hS s hs) hc (one_le_length ht he))
  unfold roughError
  ring

end MasterPackage.HardyLittlewood.PrimeRoot
