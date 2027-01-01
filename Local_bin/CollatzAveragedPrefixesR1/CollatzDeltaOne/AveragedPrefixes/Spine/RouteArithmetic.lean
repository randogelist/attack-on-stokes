import Mathlib

/-! Exact scalar in (62) before printing the decimal value of S. -/
namespace CollatzDeltaOne.AveragedPrefixes.Route
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

def scale : ℕ := 10^30
def prices : ℕ :=
    5681228827259315 *
    5681373418341301 *
    5681518013103227 *
    5209092197010021 *
    5210060668504021
def C : ℕ :=
    424042656774 *
    395407722891 *
    343008254704 *
    325430858683 *
    356187166892
def V : ℕ :=
    34452295557 *
    58900905229 *
    90651990772 *
    135214522107 *
    209219475168
def kappa : ℕ :=
    999948588798996962016257947220 *
    999783796375261953469431148031 *
    999750768146929222203317576693 *
    999333946778242373855770765058 *
    999069929674284499421492362346
def losses : ℕ :=
    5143940282111122179128872571998 *
    4788089849296230249427428341957 *
    4788211709392632300890928002548 *
    4555320541439427796833326300499 *
    4434941336753481406207650642577

/-- Case 54 uses j = 4. The exponent is 6611 - 4 - 7.
The label count and the numerator of the eight-choice weight appear once. -/
def score : ℕ := (scale - 484479747257528925113600531492)^33 * 13 * 255 * 2^6600
def num : ℕ := 3^531 * prices * score * C^33 * 342000000 * kappa^33 * scale^5
def den : ℕ := 2^55028 * 10^75 * V^33 * 1124847074838 * scale^198 * losses

def ratio (a b : ℕ) : ℝ := (a : ℝ) / b
def terminalFloor : ℝ := ratio (2^120 * num) den
def perTerminal : ℝ := ratio 313883324928997051946 (3 * 2^65 * 10^24)
def logQuarter : ℝ := ratio 693147180559945309417234 (4 * 10^24)
def printed : ℝ := ratio 5684690861546113563420720 (10^14243)

theorem printed_eq : printed = (5684690861546113563420720 : ℝ) / 10^14243 := by
  simp only [printed, ratio, Nat.cast_ofNat, Nat.cast_pow]

theorem quarter_pos : 0 < logQuarter := by
  unfold logQuarter ratio
  exact div_pos (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide +kernel))

theorem per_nonneg : 0 ≤ perTerminal := by
  unfold perTerminal ratio
  positivity

private theorem product_lt {a b c d e f g h : ℕ}
    (hb : 0 < b) (hd : 0 < d) (hf : 0 < f) (hh : 0 < h)
    (q : (a*c)*(f*h) < (e*g)*(b*d)) :
    ratio a b * ratio c d < ratio e f * ratio g h := by
  unfold ratio
  rw [div_mul_div_comm, div_mul_div_comm]
  apply (div_lt_div_iff₀
    (mul_pos (Nat.cast_pos.mpr hb : (0 : ℝ) < b) (Nat.cast_pos.mpr hd))
    (mul_pos (Nat.cast_pos.mpr hf : (0 : ℝ) < f) (Nat.cast_pos.mpr hh))).mpr
  exact_mod_cast q

/-- This comparison needs the unrounded terminal mass. -/
theorem r5_payment : printed * logQuarter < perTerminal * terminalFloor := by
  unfold printed logQuarter perTerminal terminalFloor
  exact product_lt (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end
end CollatzDeltaOne.AveragedPrefixes.Route
