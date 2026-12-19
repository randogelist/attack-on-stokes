import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Field cost for a window with one value per shift

Section 3 has n = L in this case. The cost of the full field description
dominates the logarithmic determinant estimate for a single coordinate.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.NumericalDensity

/-- The cost of the given description, with H denoting the coefficient
mass bound and L the number of labels in the window. -/
def paperCost (N L u e D : ℕ) (H : ℝ) : ℝ :=
  (D : ℝ) * ((Nat.choose (u + e * L) u : ℝ) / (Nat.choose (u + L) u : ℝ)) *
    (1 + (Real.log (3 * (Nat.choose (L + L) L : ℝ)) +
      (L : ℝ) * Real.log (D * H)) / Real.sqrt N)

private theorem det_base_log_pos {D : ℕ} {H : ℝ} (hD : 1 ≤ D) (hH : 1 ≤ H) :
    0 < Real.log ((D : ℝ) * (2 * H)) := by
  have h : 1 < 2 * H := by linarith only [hH]
  exact Real.log_pos (h.trans_le (le_mul_of_one_le_left
    (zero_le_one.trans h.le) (Nat.one_le_cast.mpr hD)))

theorem log_det_le_cost {N L u e D : ℕ} {H : ℝ} (hN : 0 < N) (hL : 1 ≤ L)
    (he : 1 ≤ e) (hD : 1 ≤ D) (hH : 1 ≤ H) :
    Real.log (((D : ℝ) * (2 * H)) ^ D) ≤ paperCost N L u e D H * (1 + Real.sqrt N) := by
  let R := (Nat.choose (u + e * L) u : ℝ) / (Nat.choose (u + L) u : ℝ)
  let B := Real.log (3 * (Nat.choose (L + L) L : ℝ)) + (L : ℝ) * Real.log (D * H)
  let S := Real.sqrt N
  have hS : 0 < S := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hR : 1 ≤ R := by
    have hden : 0 < (Nat.choose (u + L) u : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right u L))
    have hmul : L ≤ e * L := le_mul_of_one_le_left (Nat.zero_le L) he
    exact (one_le_div₀ hden).mpr
      (Nat.cast_le.mpr (Nat.choose_le_choose u (Nat.add_le_add_left hmul u)))
  have hDH : 1 ≤ (D : ℝ) * H :=
    hH.trans (le_mul_of_one_le_left (zero_le_one.trans hH) (Nat.one_le_cast.mpr hD))
  have hlog : Real.log ((D : ℝ) * (2 * H)) ≤ B := by
    have hbin : (1 : ℝ) ≤ (Nat.choose (L + L) L : ℝ) :=
      Nat.one_le_cast.mpr (Nat.choose_pos (Nat.le_add_right L L))
    have htwo : 2 ≤ 3 * (Nat.choose (L + L) L : ℝ) := by linarith only [hbin]
    rw [mul_left_comm (D : ℝ) 2 H, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
      (zero_lt_one.trans_le hDH).ne']
    exact add_le_add (Real.log_le_log (by norm_num : (0 : ℝ) < 2) htwo)
      (le_mul_of_one_le_left (Real.log_nonneg hDH) (Nat.one_le_cast.mpr hL))
  have hdiv : 0 ≤ B / S :=
    div_nonneg ((det_base_log_pos hD hH).le.trans hlog) hS.le
  have hD0 : 0 ≤ (D : ℝ) := Nat.cast_nonneg _
  have hDR : 0 ≤ (D : ℝ) * R := mul_nonneg hD0 (zero_le_one.trans hR)
  rw [Real.log_pow]
  calc
    _ ≤ (D : ℝ) * B := mul_le_mul_of_nonneg_left hlog hD0
    _ = (D : ℝ) * (B / S) * S := by rw [mul_assoc, div_mul_cancel₀ _ hS.ne']
    _ ≤ (D : ℝ) * R * (1 + B / S) * (1 + S) :=
      mul_le_mul (mul_le_mul (le_mul_of_one_le_right hD0 hR)
        (le_add_of_nonneg_left zero_le_one) hdiv hDR)
        (le_add_of_nonneg_left zero_le_one) hS.le
        (mul_nonneg hDR (add_nonneg zero_le_one hdiv))
    _ = _ := rfl

theorem paperCost_pos {N L u e D : ℕ} {H : ℝ} (hN : 0 < N) (hL : 1 ≤ L)
    (he : 1 ≤ e) (hD : 1 ≤ D) (hH : 1 ≤ H) : 0 < paperCost N L u e D H := by
  have h := log_det_le_cost (u := u) hN hL he hD hH
  rw [Real.log_pow] at h
  have hd : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have hprod : 0 < paperCost N L u e D H * (1 + Real.sqrt N) :=
    (mul_pos hd (det_base_log_pos hD hH)).trans_le h
  exact pos_of_mul_pos_left hprod (add_nonneg zero_le_one (Real.sqrt_nonneg N))

end Secondgen.Admission.OZDIAsym.NumericalDensity

end
