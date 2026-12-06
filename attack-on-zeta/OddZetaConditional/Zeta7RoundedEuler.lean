import OddZetaConditional.Zeta7DiagonalEquivalence

/-!
# Rounded Euler endpoints after a failed diagonal check

The rounded integer is computed from the exact lower endpoint. If the
diagonal interval fails its cell check, this integer approximates the
factorial-scaled zeta value within the factorial-locking threshold.

PREPARED_SOURCE: this new module has not been natively elaborated.
It does not assert cofinal success or a nonzero carry defect.
-/

set_option autoImplicit false

namespace AttackOnZeta.Zeta7RoundedEuler

open Zeta7EulerCertificate Zeta7EulerEnclosure Zeta7DiagonalEquivalence

/-- Round the exact lower Euler endpoint after multiplication by k!.
All operations in this definition are computable integer arithmetic. -/
def roundedEuler (k : ℕ) : ℤ :=
  (2 * (k.factorial : ℤ) * eulerNum (k * k) + (eulerDen (k * k) : ℤ)) /
    (2 * (eulerDen (k * k) : ℤ))

private theorem cast_ediv_bounds (n d : ℤ) (hd : 0 < d) :
    ((n / d : ℤ) : ℝ) ≤ (n : ℝ) / (d : ℝ) ∧
    (n : ℝ) / (d : ℝ) < ((n / d : ℤ) : ℝ) + 1 := by
  have hsplit := Int.ediv_mul_add_emod n d
  have hrem0 := Int.emod_nonneg n hd.ne'
  have hrem1 := Int.emod_lt_of_pos n hd
  have hlow : n / d * d ≤ n := by
    nlinarith only [hsplit, hrem0]
  have hupp : n < (n / d + 1) * d := by
    nlinarith only [hsplit, hrem1]
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  constructor
  · apply (le_div_iff₀ hdR).2
    exact_mod_cast hlow
  · apply (div_lt_iff₀ hdR).2
    exact_mod_cast hupp

/-- A failed cell has its nearby integer on the side selected by
rounding the lower endpoint. The strict width bound rules out ambiguity. -/
private theorem rounded_error_of_failed_cell
    (l u y epsilon width margin : ℝ) (b r : ℤ)
    (hbl : (b : ℝ) ≤ l) (hlb : l < (b : ℝ) + 1)
    (hrl : (r : ℝ) ≤ l + 1 / 2)
    (hlr : l + 1 / 2 < (r : ℝ) + 1)
    (hly : l ≤ y) (hyu : y ≤ u) (hwidth : u - l = width)
    (hepsilon : 0 < epsilon) (hgap : width + epsilon < margin)
    (hmargin : margin ≤ 1 / 2)
    (hfail : ¬ ((b : ℝ) + epsilon ≤ l ∧ u ≤ (b : ℝ) + 1 - epsilon)) :
    |y - (r : ℝ)| < margin := by
  have hwidth0 : 0 ≤ width := by linarith
  have hepsilonHalf : epsilon < 1 / 2 := by linarith
  have hmargin0 : 0 < margin := by linarith
  by_cases hlow : (b : ℝ) + epsilon ≤ l
  · have hupp : (b : ℝ) + 1 - epsilon < u := by
      by_contra hn
      exact hfail ⟨hlow, le_of_not_gt hn⟩
    have hlLarge : (b : ℝ) + 1 / 2 < l := by linarith
    have hrLo : (b : ℝ) < (r : ℝ) := by linarith
    have hrHi : (r : ℝ) < (b : ℝ) + 2 := by linarith
    have hrLoI : b < r := by exact_mod_cast hrLo
    have hrHiI : r < b + 2 := by exact_mod_cast hrHi
    have hr : r = b + 1 := by omega
    rw [hr]
    simp only [Int.cast_add, Int.cast_one]
    apply abs_lt.mpr
    constructor <;> linarith
  · have hlSmall : l < (b : ℝ) + epsilon := lt_of_not_ge hlow
    have hrLo : (b : ℝ) < (r : ℝ) + 1 := by linarith
    have hrHi : (r : ℝ) < (b : ℝ) + 1 := by linarith
    have hrLoI : b < r + 1 := by exact_mod_cast hrLo
    have hrHiI : r < b + 1 := by exact_mod_cast hrHi
    have hr : r = b := by omega
    rw [hr]
    apply abs_lt.mpr
    constructor <;> linarith

/-- A failed exact diagonal check supplies the specific rounded integer
needed by the factorial recurrence. This is a finite implication only. -/
theorem roundedEuler_error_lt_of_check_false (k : ℕ) (hk : 2 ≤ k)
    (hfail : eulerCheck k (k * k) = false) :
    |(k.factorial : ℝ) * oddZeta 3 - (roundedEuler k : ℝ)| <
      1 / ((k : ℝ) + 2) := by
  let J : ℕ := k * k
  let D : ℝ := eulerDen J
  let B : ℝ := eulerScale k
  let F : ℝ := k.factorial
  let A : ℝ := eulerNum J
  let W : ℝ := eulerWidth J
  let b : ℤ := eulerCell k J
  let r : ℤ := roundedEuler k
  have hD : 0 < D := by
    dsimp [D]
    exact_mod_cast eulerDen_pos J
  have hB : 0 < B := by
    dsimp [B]
    exact_mod_cast eulerScale_pos k
  have hF : 0 < F := by
    dsimp [F]
    exact_mod_cast Nat.factorial_pos k
  have hDI : 0 < (eulerDen J : ℤ) := by
    exact_mod_cast eulerDen_pos J
  have hbInt := cast_ediv_bounds
    ((k.factorial : ℤ) * eulerNum J) (eulerDen J : ℤ) hDI
  have hb : (b : ℝ) ≤ F * A / D ∧ F * A / D < (b : ℝ) + 1 := by
    simpa only [b, F, A, D, eulerCell, Int.cast_mul, Int.cast_natCast] using hbInt
  have hrInt := cast_ediv_bounds
    (2 * (k.factorial : ℤ) * eulerNum J + (eulerDen J : ℤ))
    (2 * (eulerDen J : ℤ)) (by positivity)
  have hr : (r : ℝ) ≤ (2 * F * A + D) / (2 * D) ∧
      (2 * F * A + D) / (2 * D) < (r : ℝ) + 1 := by
    simpa only [r, roundedEuler, J, F, A, D, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, Int.cast_ofNat] using hrInt
  have hround : (2 * F * A + D) / (2 * D) = F * A / D + 1 / 2 := by
    field_simp [hD.ne'] <;> ring
  rw [hround] at hr
  have hxL := (ZETA7_EULER_ENCLOSURE J).1
  have hxU := (ZETA7_EULER_ENCLOSURE J).2
  change A / D ≤ oddZeta 3 at hxL
  change oddZeta 3 ≤ (A + W) / D at hxU
  have hly := mul_le_mul_of_nonneg_left hxL hF.le
  have hyu := mul_le_mul_of_nonneg_left hxU hF.le
  rw [← mul_div_assoc] at hly hyu
  have hgap : F * W / D + 1 / B < 1 / ((k : ℝ) + 2) := by
    dsimp [F, W, D]
    rw [mul_div_assoc, eulerWidth_readout]
    simpa only [J, B, eulerScale, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc]
      using diagonal_width_add_margin k hk
  have hmargin : 1 / ((k : ℝ) + 2) ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 2)).2
    nlinarith [show 0 ≤ (k : ℝ) from Nat.cast_nonneg k]
  have hcellFail : ¬ ((b : ℝ) + 1 / B ≤ F * A / D ∧
      F * (A + W) / D ≤ (b : ℝ) + 1 - 1 / B) := by
    intro hcell
    have hlow : ((b : ℝ) * B + 1) / B ≤ F * A / D := by
      calc
        _ = (b : ℝ) + 1 / B := by field_simp [hB.ne'] <;> ring
        _ ≤ _ := hcell.1
    have hupp : F * (A + W) / D ≤ (((b : ℝ) + 1) * B - 1) / B := by
      calc
        _ ≤ (b : ℝ) + 1 - 1 / B := hcell.2
        _ = _ := by field_simp [hB.ne'] <;> ring
    have hlowCross := (div_le_div_iff₀ hB hD).mp hlow
    have huppCross := (div_le_div_iff₀ hD hB).mp hupp
    have hL : (b : ℝ) * D * B + D ≤ F * A * B := by
      nlinarith only [hlowCross]
    have hU : F * (A + W) * B + D ≤ ((b : ℝ) + 1) * D * B := by
      nlinarith only [huppCross]
    have hcheck : eulerCheck k J = true := by
      change eulerCellCheck k J b = true
      apply (eulerCellCheck_iff k J b).2
      constructor
      · dsimp [b, D, B, F, A] at hL
        exact_mod_cast hL
      · dsimp [b, D, B, F, A, W] at hU
        exact_mod_cast hU
    have hf : eulerCheck k J = false := hfail
    rw [hf] at hcheck
    cases hcheck
  exact rounded_error_of_failed_cell
    (F * A / D) (F * (A + W) / D) (F * oddZeta 3)
    (1 / B) (F * W / D) (1 / ((k : ℝ) + 2)) b r
    hb.1 hb.2 hr.1 hr.2 hly hyu (by ring) (one_div_pos.mpr hB)
    hgap hmargin hcellFail

end AttackOnZeta.Zeta7RoundedEuler
