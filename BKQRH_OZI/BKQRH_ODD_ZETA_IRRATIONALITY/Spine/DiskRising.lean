import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskEulerMaclaurin

/-!
# Derivatives of the rising factorial at a disk center

The new factor a + r + z is affine. Only orders zero and one of this
factor contribute to the Leibniz sum. The entries are raw derivatives,
so differentiating the affine factor contributes a multiplier n.
-/

noncomputable section
namespace BKQ

def emRiseD (a : ℂ) (r n : ℕ) : ℂ :=
  match r with
  | 0 => if n = 0 then 1 else 0
  | r + 1 => (a + (r : ℂ)) * emRiseD a r n + (n : ℂ) * emRiseD a r (n - 1)

private theorem affine_mul_deriv (c : ℂ) (n : ℕ) {f : ℂ → ℂ}
    (hf : ContDiffAt ℂ n f 0) :
    iteratedDeriv n (fun z : ℂ => (c + z) * f z) 0 =
      c * iteratedDeriv n f 0 + (n : ℂ) * iteratedDeriv (n - 1) f 0 := by
  cases n with
  | zero => simp
  | succ n =>
    have hc : ContDiffAt ℂ (n + 1 : ℕ) (fun z : ℂ => c + z) 0 := by fun_prop
    have h0 : iteratedDeriv 0 (fun z : ℂ => c + z) 0 = c := by simp
    have h1 : iteratedDeriv 1 (fun z : ℂ => c + z) 0 = 1 := by
      rw [iteratedDeriv_const_add (f := fun z : ℂ => z) (by decide : 0 < (1 : ℕ)) c,
        iteratedDeriv_fun_id_zero, if_pos (rfl : (1 : ℕ) = 1)]
    have htail (i : ℕ) : iteratedDeriv (i + 1 + 1) (fun z : ℂ => c + z) 0 = 0 := by
      rw [iteratedDeriv_const_add (f := fun z : ℂ => z) (Nat.succ_pos (i + 1)) c,
        iteratedDeriv_fun_id_zero, if_neg (show i + 1 + 1 ≠ 1 by omega)]
    rw [iteratedDeriv_fun_mul (n := n + 1) hc hf, Finset.sum_range_succ',
      Finset.sum_range_succ']
    simp only [zero_add, htail, h0, h1, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.cast_one, one_mul, mul_one, mul_zero, zero_mul, Finset.sum_const_zero, Nat.sub_zero]
    exact add_comm _ _

theorem emRiseD_eq (a : ℂ) (r n : ℕ) :
    iteratedDeriv n (fun z : ℂ => emRising (a + z) r) 0 = emRiseD a r n := by
  induction r generalizing n with
  | zero =>
    simp only [emRiseD, emRising, Finset.range_zero, Finset.prod_empty, iteratedDeriv_const]
  | succ r ih =>
    have hfun : (fun z : ℂ => emRising (a + z) (r + 1)) =
        (fun z : ℂ => (a + (r : ℂ) + z) * emRising (a + z) r) := by
      funext z
      unfold emRising
      rw [Finset.prod_range_succ]
      ring
    have hf : ContDiffAt ℂ n (fun z : ℂ => emRising (a + z) r) 0 := by
      unfold emRising
      fun_prop
    rw [emRiseD, hfun, affine_mul_deriv (a + (r : ℂ)) n hf, ih n, ih (n - 1)]

theorem emCorrection_deriv (a : ℂ) (j n : ℕ) :
    iteratedDeriv n (fun z => emCorrection (a + z) j) 0 =
      (emEven j : ℂ) * emRiseD a (2 * j - 1) n /
        (((2 * j).factorial : ℂ) * 16 ^ (2 * j - 1)) := by
  unfold emCorrection
  rw [iteratedDeriv_div_const, iteratedDeriv_const_mul_field, emRiseD_eq]

end BKQ
end
