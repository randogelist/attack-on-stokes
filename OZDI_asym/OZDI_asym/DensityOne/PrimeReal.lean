import OZDI_asym.DensityOne.JetForm
import OZDI_asym.DensityOne.PrimeControl
import OZDI_asym.DensityOne.QuantScale
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.FieldSimp

/-!
# From real exponential sums to complex prime control

At a positive integer the derivative order contributes the sign (-1)^m.
Absorb this sign into each coefficient before applying the real bound
separately to the real and imaginary parts of the observed sum.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

private theorem jet_scalar_eq (j : Index) (x : ℝ) (hx : 0 < x) :
    1 / x ^ 3 * ((-Real.log x) ^ j.2 / x ^ (2 * j.1)) =
      (-1 : ℝ) ^ j.2 * atom j (Real.log x) := by
  have hr : rate j.1 = ((2 * j.1 + 3 : ℕ) : ℝ) := by simp [rate]
  have hneg : -Real.log x = (-1 : ℝ) * Real.log x := (neg_one_mul _).symm
  rw [atom, hr, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hx, pow_add, hneg, mul_pow]
  field_simp [hx.ne'] <;> ring

theorem jetAF_atom (j : Index) {n : ℕ} (hn : 0 < n) :
    jetAF j n = (((-1 : ℝ) ^ j.2 * atom j (Real.log n) : ℝ) : ℂ) := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n =>
    change jetAF j (n + 1) = _
    rw [jetAF_succ, Nat.cast_succ]
    exact congrArg Complex.ofReal (jet_scalar_eq j ((n : ℝ) + 1) (by positivity))

theorem jetForm_re (t : ℕ) (a : Index → ℂ) (p : Nat.Primes) :
    jetForm (grid t) (fun j => (a j).re * (-1 : ℝ) ^ j.2) (Real.log p.val) =
      (∑ j ∈ grid t, a j * jetAF j p.val).re := by
  rw [jetForm, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [jetAF_atom j p.property.pos, Complex.re_mul_ofReal, mul_assoc]

theorem jetForm_im (t : ℕ) (a : Index → ℂ) (p : Nat.Primes) :
    jetForm (grid t) (fun j => (a j).im * (-1 : ℝ) ^ j.2) (Real.log p.val) =
      (∑ j ∈ grid t, a j * jetAF j p.val).im := by
  rw [jetForm, Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [jetAF_atom j p.property.pos, Complex.im_mul_ofReal, mul_assoc]

private theorem primeLoss_double {s : ℕ} (hs : 8 ≤ s) :
    2 * Real.exp ((s : ℝ) ^ 5 / 2) ≤ primeLoss s := by
  have h8 : (8 : ℝ) ≤ s := by exact_mod_cast hs
  have h1 : (1 : ℝ) ≤ s := by linarith only [h8]
  have h5 : (s : ℝ) ≤ (s : ℝ) ^ 5 := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 (by decide : (1 : ℕ) ≤ 5)
  have h2 : 2 ≤ Real.exp ((s : ℝ) ^ 5 / 2) := by
    linarith only [h8, h5, Real.add_one_le_exp ((s : ℝ) ^ 5 / 2)]
  calc
    _ ≤ Real.exp ((s : ℝ) ^ 5 / 2) * Real.exp ((s : ℝ) ^ 5 / 2) :=
      mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, add_halves, primeLoss]

theorem prime_control_of_real {s t : ℕ}
    (h : ∀ a : Index → ℝ, ∀ E : ℝ, 0 ≤ E →
      (∀ p : Nat.Primes, p.val ≤ (t + 2) ^ 6 →
        |jetForm (grid t) a (Real.log p.val)| ≤ E) →
      ∀ j ∈ grid t, |a j| ≤ E * Real.exp ((s : ℝ) ^ 5 / 2))
    (hs : 8 ≤ s) : PrimeControl t ((t + 2) ^ 6) (primeLoss s) := by
  intro a E hE he j hj
  have hre : |(a j).re * (-1 : ℝ) ^ j.2| ≤ E * Real.exp ((s : ℝ) ^ 5 / 2) := by
    refine h (fun k => (a k).re * (-1 : ℝ) ^ k.2) E hE ?_ j hj
    intro p hp
    rw [jetForm_re]
    exact (Complex.abs_re_le_norm _).trans (he p hp)
  have him : |(a j).im * (-1 : ℝ) ^ j.2| ≤ E * Real.exp ((s : ℝ) ^ 5 / 2) := by
    refine h (fun k => (a k).im * (-1 : ℝ) ^ k.2) E hE ?_ j hj
    intro p hp
    rw [jetForm_im]
    exact (Complex.abs_im_le_norm _).trans (he p hp)
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one] at hre him
  calc
    ‖a j‖ ≤ |(a j).re| + |(a j).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ E * Real.exp ((s : ℝ) ^ 5 / 2) + E * Real.exp ((s : ℝ) ^ 5 / 2) :=
      add_le_add hre him
    _ = E * (2 * Real.exp ((s : ℝ) ^ 5 / 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (primeLoss_double hs) hE

end Secondgen.Admission.OZDIAsym.DensityOne

end
