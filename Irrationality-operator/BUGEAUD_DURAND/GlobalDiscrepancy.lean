import BUGEAUD_DURAND.ZeroModeBound

/-! The exact remote dyadic shells automatically separate the modular
windows after five levels. The normalized complex trace then splits
the actual hit count into a controlled positive zero mode and its
signed nonzero remainder. -/
namespace BugeaudDurand.GlobalDiscrepancy

open scoped BigOperators
open OMA.S_bugeaud_durand_cantor_irrationality_exponents
open BugeaudDurand.Prefix BugeaudDurand.Cover BugeaudDurand.UpperShell
open BugeaudDurand.PrefixTrace BugeaudDurand.ComplexCharacter BugeaudDurand.ZeroModeBound
open BugeaudDurand.UpperCost BugeaudDurand.IntrinsicMeasure

noncomputable section

theorem BD_shell_large_five (j : ℕ) (hj : 5 ≤ j) :
    24 < shellQ j := by
  unfold shellQ
  have he : 2^5 ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by norm_num) hj
  norm_num at he
  omega

/-- Sufficient actual shell separation at all t>=2 and j>=5. -/
theorem BD_shell_fine_scale (t : ℝ) (ht : 2 ≤ t) (j : ℕ) (hj : 5 ≤ j) :
    2*2*(2*shellQ j) < 3^shellDepth t j := by
  let Q : ℝ := (shellQ j:ℝ)
  let m := shellDepth t j
  have hQ : 24 < Q := by dsimp [Q]; exact_mod_cast BD_shell_large_five j hj
  have hQp : 0 < Q := by linarith
  have hm : 0 < (3:ℝ)^m := by positivity
  have hrad := (BD_shell_radius t (by linarith) j).2
  rw [← BD_shellQ_power t j] at hrad
  have hpow : Q^(-t) ≤ Q^(-2:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have he : ((3:ℝ)^m)⁻¹ ≤ 3*(Q^2)⁻¹ := by
    calc
      _ = cylinderRadius m := rfl
      _ ≤ 3*Q^(-t) := hrad
      _ ≤ 3*Q^(-2:ℝ) := mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ = _ := by rw [Real.rpow_neg hQp.le,Real.rpow_two]
  have he' : 1/(3:ℝ)^m ≤ 3/Q^2 := by simpa [div_eq_mul_inv] using he
  have hb := (div_le_div_iff₀ hm (by positivity : 0 < Q^2)).mp he'
  have hg := mul_lt_mul_of_pos_right hQ hQp
  have hs : (8:ℝ)*Q < (3:ℝ)^m := by nlinarith only [hb,hg]
  have hsN : 8*shellQ j < 3^shellDepth t j := by
    dsimp [Q,m] at hs
    exact_mod_cast hs
  omega

theorem BD_shellZero_real_part (Q c : ℕ) :
    (shellZero ℂ Q c).re = shellZero ℝ Q c := by
  have he : shellZero ℂ Q c = (shellZero ℝ Q c:ℂ) := by
    unfold shellZero
    push_cast <;> rfl
  rw [he,Complex.ofReal_re]

def globalZeroMode (t : ℝ) (j : ℕ) : ℝ :=
  (2:ℝ)^shellDepth t j * cylinderRadius (shellDepth t j) *
    shellZero ℝ (shellQ j) 2

def globalRemainder (t : ℝ) (j : ℕ) : ℝ :=
  cylinderRadius (shellDepth t j) *
    (∑ a : Word (shellDepth t j),
      shellRemainder (complexRootCharacter (3^shellDepth t j) (by positivity))
        (shellQ j) 2 a).re

/-- Native finite identity with no root parameter and no unproved
analytic or arithmetic assumption beyond actual t>=2 and j>=5. -/
theorem BD_global_count_decomposition (t : ℝ) (ht : 2 ≤ t) (j : ℕ) (hj : 5 ≤ j) :
    (totalHits t j:ℝ) = globalZeroMode t j + globalRemainder t j := by
  have hQ : 1 < shellQ j := by have h := BD_shell_large_five j hj; omega
  have he := congrArg Complex.re
    (BD_totalHits_trace_split t j (complexRootCharacter _ (by positivity))
      hQ (BD_shell_fine_scale t ht j hj))
  have he' : ((3^shellDepth t j:ℕ):ℝ)*(totalHits t j:ℝ) =
      ((2^shellDepth t j:ℕ):ℝ)*shellZero ℝ (shellQ j) 2 +
        (∑ a : Word (shellDepth t j),
          shellRemainder (complexRootCharacter (3^shellDepth t j) (by positivity))
            (shellQ j) 2 a).re := by
    have hpow : Complex.ofReal ((3:ℝ)^shellDepth t j) = (3:ℂ)^shellDepth t j := by
      rw [Complex.ofReal_pow] <;> norm_num
    have hre : ((3:ℂ)^shellDepth t j).re = (3:ℝ)^shellDepth t j :=
      (congrArg Complex.re hpow).symm.trans (Complex.ofReal_re _)
    have hpow2 : Complex.ofReal ((2:ℝ)^shellDepth t j) = (2:ℂ)^shellDepth t j := by
      rw [Complex.ofReal_pow] <;> norm_num
    have hre2 : ((2:ℂ)^shellDepth t j).re = (2:ℝ)^shellDepth t j :=
      (congrArg Complex.re hpow2).symm.trans (Complex.ofReal_re _)
    have him2 : ((2:ℂ)^shellDepth t j).im = 0 :=
      (congrArg Complex.im hpow2).symm.trans (Complex.ofReal_im _)
    simpa [Complex.mul_re,BD_shellZero_real_part,hre,hre2,him2] using he
  have hM : ((3^shellDepth t j:ℕ):ℝ) ≠ 0 := by positivity
  have hn : (totalHits t j:ℝ) =
      (((2^shellDepth t j:ℕ):ℝ)*shellZero ℝ (shellQ j) 2 +
        (∑ a : Word (shellDepth t j),
          shellRemainder (complexRootCharacter (3^shellDepth t j) (by positivity))
            (shellQ j) 2 a).re) / ((3^shellDepth t j:ℕ):ℝ) :=
    (eq_div_iff hM).mpr (by rw [mul_comm (totalHits t j:ℝ)]; exact he')
  unfold globalZeroMode globalRemainder cylinderRadius
  push_cast at hn
  rw [hn,add_div]
  ring

#print axioms BD_shell_fine_scale
#print axioms BD_shellZero_real_part
#print axioms BD_global_count_decomposition

end
end BugeaudDurand.GlobalDiscrepancy
