import LihWang.WX02.Spine.Support
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
§42. Upper tails for four, five and six active rows.
Use the exact degree-wise cycle estimate before any geometric majorization.
Each scalar comparison below clears the denominator and displays a
polynomial with nonnegative coefficients in x minus the indicated cutoff.
-/

noncomputable section
namespace LihWang.WX02

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

def FiniteTail (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (47 ≤ n ∧ RowSupport A 4) ∨ (95 ≤ n ∧ RowSupport A 5) ∨
    (180 ≤ n ∧ RowSupport A 6)

private def tailNumerator (r k : ℕ) (x : ℝ) : ℝ :=
  ((r : ℝ) - 1) ^ (k - 2) *
    (derangementWeight (r : ℝ) k * derangementWeight (2*x/(r : ℝ)) k)

private def tailDenominator (r k : ℕ) (x : ℝ) : ℝ :=
  (k.factorial : ℝ) * x * (x - (r : ℝ) + 1) ^ (k - 2)

private theorem tail_coefficient {r k : ℕ} {μ : ℝ} (hA : DS A)
    (hs : RowSupport A r) (hrn : r ≤ n) (hk : 3 ≤ k) (hkr : k ≤ r)
    (hμ : tailNumerator r k n ≤ μ * tailDenominator r k n) :
    -(μ * coeff A 2) ≤ coeff A k := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have hbase : 0 < (n : ℝ) - r + 1 := by linarith only [hr]
  have hfac : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hd : 0 < tailDenominator r k n :=
    mul_pos (mul_pos hfac hn) (pow_pos hbase _)
  have h2 := (quadratic_of_two (by omega) hA).1
  have hb : |coeff A k| ≤ μ * coeff A 2 := by
    refine le_of_mul_le_mul_right ?_ hd
    calc
      _ ≤ coeff A 2 * tailNumerator r k n := by
        simpa only [tailNumerator, tailDenominator, mul_assoc] using
          cycle_weighted hA hs hrn k hk hkr
      _ ≤ coeff A 2 * (μ * tailDenominator r k n) :=
        mul_le_mul_of_nonneg_left hμ h2
      _ = _ := by ring
  exact (abs_le.mp hb).1

set_option maxHeartbeats 800000 in
private theorem tail_44 {x : ℝ} (hx : 47 ≤ x) :
    tailNumerator 4 4 x ≤ 5335 / 10000 * tailDenominator 4 4 x := by
  obtain ⟨u, hu, he⟩ : ∃ u : ℝ, 0 ≤ u ∧ x = u + 47 :=
    ⟨x - 47, sub_nonneg.mpr hx, (sub_add_cancel x 47).symm⟩
  rw [he, ← sub_nonneg]
  calc
    (0 : ℝ) ≤ (u + 47) *
        (636 + 160188 * u + 3201 * u^2) / 250 := by positivity
    _ = _ := by
      norm_num [tailNumerator, tailDenominator, derangementWeight, Nat.factorial] <;> ring

set_option maxHeartbeats 800000 in
private theorem tail_signs_4 (hA : DS A) (hn : 47 ≤ n) (hs : RowSupport A 4) :
    SixSigns A := by
  have hn' : (47 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 := (quadratic_of_two (by omega) hA).1
  have h3 := cubic_at_cutoff hA (by omega) (by norm_num : (2 : ℝ) < 47) hn'
  have h4 := tail_coefficient hA hs (by omega) (by decide : 3 ≤ 4) (by decide)
    (tail_44 hn')
  have h5 := coeff_vanish hs (by decide : 4 < 5)
  have h6 := coeff_vanish hs (by decide : 4 < 6)
  unfold SixSigns sixBernstein scaledQuartic
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith only [h2, h3, h4, h5, h6]

set_option maxHeartbeats 800000 in
private theorem tail_54 {x : ℝ} (hx : 95 ≤ x) :
    tailNumerator 5 4 x ≤ 4058 / 10000 * tailDenominator 5 4 x := by
  obtain ⟨u, hu, he⟩ : ∃ u : ℝ, 0 ≤ u ∧ x = u + 95 :=
    ⟨x - 95, sub_nonneg.mpr hx, (sub_add_cancel x 95).symm⟩
  rw [he, ← sub_nonneg]
  calc
    (0 : ℝ) ≤ (u + 95) *
        (6447 + 603834 * u + 6087 * u^2) / 625 := by positivity
    _ = _ := by
      norm_num [tailNumerator, tailDenominator, derangementWeight, Nat.factorial] <;> ring

set_option maxHeartbeats 800000 in
private theorem tail_55 {x : ℝ} (hx : 95 ≤ x) :
    tailNumerator 5 5 x ≤ 1377 / 10000 * tailDenominator 5 5 x := by
  obtain ⟨u, hu, he⟩ : ∃ u : ℝ, 0 ≤ u ∧ x = u + 95 :=
    ⟨x - 95, sub_nonneg.mpr hx, (sub_add_cancel x 95).symm⟩
  rw [he, ← sub_nonneg]
  calc
    (0 : ℝ) ≤ (u + 95) *
        (2089801 + 70882433 * u + 1127763 * u^2 + 4131 * u^3) / 250 := by positivity
    _ = _ := by
      norm_num [tailNumerator, tailDenominator, derangementWeight, Nat.factorial] <;> ring

set_option maxHeartbeats 800000 in
private theorem tail_signs_5 (hA : DS A) (hn : 95 ≤ n) (hs : RowSupport A 5) :
    SixSigns A := by
  have hn' : (95 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 := (quadratic_of_two (by omega) hA).1
  have h3 := cubic_at_cutoff hA (by omega) (by norm_num : (2 : ℝ) < 95) hn'
  have h4 := tail_coefficient hA hs (by omega) (by decide : 3 ≤ 4) (by decide)
    (tail_54 hn')
  have h5 := tail_coefficient hA hs (by omega) (by decide : 3 ≤ 5) (by decide)
    (tail_55 hn')
  have h6 := coeff_vanish hs (by decide : 5 < 6)
  unfold SixSigns sixBernstein scaledQuartic
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith only [h2, h3, h4, h5, h6]

set_option maxHeartbeats 800000 in
private theorem tail_64 {x : ℝ} (hx : 180 ≤ x) :
    tailNumerator 6 4 x ≤ 3037 / 10000 * tailDenominator 6 4 x := by
  obtain ⟨u, hu, he⟩ : ∃ u : ℝ, 0 ≤ u ∧ x = u + 180 :=
    ⟨x - 180, sub_nonneg.mpr hx, (sub_add_cancel x 180).symm⟩
  rw [he, ← sub_nonneg]
  calc
    (0 : ℝ) ≤ (u + 180) *
        (24375 + 1688850 * u + 9111 * u^2) / 1250 := by positivity
    _ = _ := by
      norm_num [tailNumerator, tailDenominator, derangementWeight, Nat.factorial] <;> ring

set_option maxHeartbeats 800000 in
private theorem tail_65 {x : ℝ} (hx : 180 ≤ x) :
    tailNumerator 6 5 x ≤ 686 / 10000 * tailDenominator 6 5 x := by
  obtain ⟨u, hu, he⟩ : ∃ u : ℝ, 0 ≤ u ∧ x = u + 180 :=
    ⟨x - 180, sub_nonneg.mpr hx, (sub_add_cancel x 180).symm⟩
  rw [he, ← sub_nonneg]
  calc
    (0 : ℝ) ≤ (u + 180) *
        (6796875 + 64539375 * u + 540225 * u^2 + 1029 * u^3) / 125 := by positivity
    _ = _ := by
      norm_num [tailNumerator, tailDenominator, derangementWeight, Nat.factorial] <;> ring

set_option maxHeartbeats 800000 in
private theorem tail_66 {x : ℝ} (hx : 180 ≤ x) :
    tailNumerator 6 6 x ≤ 1651 / 10000 * tailDenominator 6 6 x := by
  obtain ⟨u, hu, he⟩ : ∃ u : ℝ, 0 ≤ u ∧ x = u + 180 :=
    ⟨x - 180, sub_nonneg.mpr hx, (sub_add_cancel x 180).symm⟩
  rw [he, ← sub_nonneg]
  calc
    (0 : ℝ) ≤ (u + 180) *
        (4116796875 + 173789812500 * u + 2355341250 * u^2 + 10401300 * u^3 + 14859 * u^4) / 125 := by positivity
    _ = _ := by
      norm_num [tailNumerator, tailDenominator, derangementWeight, Nat.factorial] <;> ring

set_option maxHeartbeats 800000 in
private theorem tail_signs_6 (hA : DS A) (hn : 180 ≤ n) (hs : RowSupport A 6) :
    SixSigns A := by
  have hn' : (180 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 := (quadratic_of_two (by omega) hA).1
  have h3 := cubic_at_cutoff hA (by omega) (by norm_num : (2 : ℝ) < 180) hn'
  have h4 := tail_coefficient hA hs (by omega) (by decide : 3 ≤ 4) (by decide)
    (tail_64 hn')
  have h5 := tail_coefficient hA hs (by omega) (by decide : 3 ≤ 5) (by decide)
    (tail_65 hn')
  have h6 := tail_coefficient hA hs (by omega) (by decide : 3 ≤ 6) (by decide)
    (tail_66 hn')
  unfold SixSigns sixBernstein scaledQuartic
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith only [h2, h3, h4, h5, h6]

private theorem support_six {r : ℕ} (h : RowSupport A r) (hr : r ≤ 6) :
    RowSupport A 6 := by
  obtain ⟨I, hcard, hz⟩ := h
  exact ⟨I, hcard.trans hr, hz⟩

theorem finiteTail_signs (hA : DS A) (hf : FiniteTail A) :
    7 ≤ n ∧ RowSupport A 6 ∧ SixSigns A := by
  rcases hf with ⟨hn, hs⟩ | ⟨hn, hs⟩ | ⟨hn, hs⟩
  · exact ⟨by omega, support_six hs (by decide), tail_signs_4 hA hn hs⟩
  · exact ⟨by omega, support_six hs (by decide), tail_signs_5 hA hn hs⟩
  · exact ⟨by omega, hs, tail_signs_6 hA hn hs⟩

end LihWang.WX02
end
