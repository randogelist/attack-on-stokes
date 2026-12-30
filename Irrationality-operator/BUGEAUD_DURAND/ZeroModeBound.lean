import BUGEAUD_DURAND.PrefixTrace
import BUGEAUD_DURAND.UpperCostPrelean

/-! Quantitative estimate of the explicit zero Fourier mode.
This part uses only the elementary totient upper bound and the
native floor/scale identities; it leaves the oscillatory remainder open. -/
namespace BugeaudDurand.ZeroModeBound

open scoped BigOperators
open BugeaudDurand.PrefixTrace BugeaudDurand.UpperShell BugeaudDurand.UpperCost
open BugeaudDurand.Cover

open OMA.S_bugeaud_durand_cantor_irrationality_exponents
open BugeaudDurand.IntrinsicMeasure BugeaudDurand.Boundary

noncomputable section

theorem BD_shellZero_real_le (Q c : ℕ) :
    shellZero ℝ Q c ≤ 4*(c:ℝ)*(Q:ℝ)^2 := by
  classical
  have hc : ((Finset.Ico Q (2*Q)).card:ℝ) = (Q:ℝ) := by
    have hcN : (Finset.Ico Q (2*Q)).card = Q := by rw [Nat.card_Ico]; omega
    exact_mod_cast hcN
  have hφ : (∑ q ∈ Finset.Ico Q (2*Q), (q.totient:ℝ)) ≤
      (2:ℝ)*(Q:ℝ)^2 := by
    calc
      _ ≤ ∑ q ∈ Finset.Ico Q (2*Q), (2:ℝ)*(Q:ℝ) := by
        apply Finset.sum_le_sum
        intro q hq
        have h : q.totient ≤ 2*Q :=
          (Nat.totient_le q).trans (Finset.mem_Ico.mp hq).2.le
        exact_mod_cast h
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,hc]; ring
  unfold shellZero
  calc
    _ ≤ (2:ℝ)*c*((2:ℝ)*(Q:ℝ)^2) :=
      mul_le_mul_of_nonneg_left hφ (by positivity)
    _ = _ := by ring

/-- The zero-mode mass of the full ternary alphabet is exactly
the radius power of codimension one minus delta. -/
theorem BD_alphabet_radius_power (m : ℕ) :
    (2:ℝ)^m*cylinderRadius m = (cylinderRadius m)^(1-δ) := by
  have htwo : (2:ℝ)^m = (3:ℝ)^(δ*(m:ℝ)) := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
      Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3)]
    congr 1
    rw [← BD_delta_log]
    ring
  have hrad : cylinderRadius m = (3:ℝ)^(-(m:ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ)≤3),Real.rpow_natCast,cylinderRadius]
  rw [htwo,hrad,← Real.rpow_add (by norm_num : (0:ℝ)<3),
    ← Real.rpow_mul (by norm_num : (0:ℝ)≤3)]
  congr 1
  ring

/-- The floor-calibrated zero mode obeys the external contribution's
sharp exponent without any arithmetic distribution estimate. -/
theorem BD_global_zero_mode_bound (t : ℝ) (ht : 0 < t) (j c : ℕ) :
    (2:ℝ)^shellDepth t j * cylinderRadius (shellDepth t j) *
        shellZero ℝ (shellQ j) c ≤
      4*(c:ℝ)*(3:ℝ)^(1-δ)*
        ((shellQ j:ℕ):ℝ)^(2-(1-δ)*t) := by
  let Q : ℝ := (shellQ j:ℝ)
  let m := shellDepth t j
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast BD_shellQ_pos j
  have hδ : 0 ≤ 1-δ := by linarith [BD_delta_pos_lt_one.2]
  have hrad := (BD_shell_radius t ht j).2
  rw [← BD_shellQ_power t j] at hrad
  have hrpow : cylinderRadius m ^ (1-δ) ≤ (3*Q^(-t))^(1-δ) :=
    Real.rpow_le_rpow (BD_cylinderRadius_pos m).le hrad hδ
  rw [BD_alphabet_radius_power]
  change (cylinderRadius m)^(1-δ) * shellZero ℝ (shellQ j) c ≤ _
  calc
    _ ≤ (cylinderRadius m)^(1-δ)*(4*(c:ℝ)*Q^2) :=
      mul_le_mul_of_nonneg_left (BD_shellZero_real_le _ _) (Real.rpow_nonneg (BD_cylinderRadius_pos m).le _)
    _ ≤ (3*Q^(-t))^(1-δ)*(4*(c:ℝ)*Q^2) :=
      mul_le_mul_of_nonneg_right hrpow (by positivity)
    _ = _ := by
      change (3*Q^(-t))^(1-δ)*(4*(c:ℝ)*Q^2) =
        4*(c:ℝ)*(3:ℝ)^(1-δ)*Q^(2-(1-δ)*t)
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤3) (Real.rpow_nonneg hQ.le _),
        ← Real.rpow_mul hQ.le]
      have he : Q^((-t)*(1-δ))*Q^2 = Q^(2-(1-δ)*t) := by
        rw [← Real.rpow_two Q,← Real.rpow_add hQ]
        congr 1
        ring
      rw [← he]
      ring

#print axioms BD_shellZero_real_le
#print axioms BD_alphabet_radius_power
#print axioms BD_global_zero_mode_bound

end
end BugeaudDurand.ZeroModeBound
