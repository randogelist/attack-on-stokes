import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.Sparse
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The use of (115) at a finite height
The analytic lower bound is an explicit premise. Its application needs
no extremal zero or asymptotic estimate on a sequence of zeros. -/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

open OverflowResidueRH

def WindowLower : Prop :=
  ∀ s : ℂ, 1/2 < s.re → entireRiemannXi s = 0 →
    ∀ k : ℕ, 2 ≤ k →
      (2*s.re - 1) * ((k : ℝ)^3)^(2*s.re - 1) ≤
        ‖s * (s + 1)‖^2 * (5 * (energy k : ℝ) + 5/8)

def LowZeros (m j : ℕ) : Prop :=
  ∀ s : ℂ, 1/2 < s.re → entireRiemannXi s = 0 → |s.im| ≤ (2 : ℝ)^m →
    2*s.re - 1 ≤ 1 / (j : ℝ)

private theorem norm_factor_le {s : ℂ} {H : ℝ} (hs : 1/2 < s.re)
    (hu : s.re ≤ 1) (hi : |s.im| ≤ H) :
    ‖s * (s + 1)‖^2 ≤ (1 + H^2) * (4 + H^2) := by
  have hb : s.im^2 ≤ H^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg s.im) hi 2
  have h1 : ‖s‖^2 ≤ 1 + H^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith only [hs, hu, hb]
  have h2 : ‖s + 1‖^2 ≤ 4 + H^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, add_zero]
    nlinarith only [hs, hu, hb]
  rw [norm_mul, mul_pow]
  exact mul_le_mul h1 h2 (sq_nonneg _) (by positivity)

private theorem gap_le {N d A : ℝ} {j : ℕ} (hN : 1 ≤ N) (hj : 1 ≤ j)
    (hl : d * N^d ≤ A) (ht : ((j : ℝ) * A)^j ≤ N) :
    d ≤ 1 / (j : ℝ) := by
  have hj' : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hN' := zero_lt_one.trans_le hN
  by_contra! h
  have he : 1 < (j : ℝ) * d := by
    rw [div_lt_iff₀ hj', mul_comm] at h
    exact h
  have hp := Real.rpow_pos_of_pos hN' d
  have hlt : N^d < (j : ℝ) * A := by
    calc
      _ = 1 * N^d := (one_mul _).symm
      _ < ((j : ℝ) * d) * N^d := mul_lt_mul_of_pos_right he hp
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl hj'.le
  have hu : N ≤ (N^d)^j := by
    rw [← Real.rpow_mul_natCast hN'.le, mul_comm d]
    exact (Real.rpow_one N).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hN he.le)
  exact (not_lt_of_ge (ht.trans hu)) (pow_lt_pow_left₀ hlt hp.le (by omega))

theorem lowZeros_of_test (hl : WindowLower) {m j k : ℕ}
    (hj : 1 ≤ j) (hk : 2 ≤ k) (ht : HeightTest m j k) : LowZeros m j := by
  intro s hs hz hi
  have hu : s.re ≤ 1 := le_of_not_gt fun h => xi_euler_nonzero h hz
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have he : (0 : ℝ) ≤ energy k := by exact_mod_cast energy_nonneg k
  have ht' : ((j : ℝ) * (1 + ((2 : ℝ)^m)^2) * (4 + ((2 : ℝ)^m)^2) *
      (5 * (energy k : ℝ) + 5/8))^j ≤ (k : ℝ)^3 := by
    unfold HeightTest at ht
    have hreal := (Rat.cast_le (K := ℝ)).mpr ht
    push_cast at hreal
    exact hreal
  have hN : 1 ≤ (k : ℝ)^3 := one_le_pow₀ hk1
  apply gap_le hN hj ((hl s hs hz k hk).trans
    (mul_le_mul_of_nonneg_right (norm_factor_le hs hu hi) (by positivity)))
  simpa only [mul_assoc] using ht'

theorem lowZeros_of_sparse (hl : WindowLower) (h : SparseBound)
    (m j : ℕ) (hj : 1 ≤ j) : LowZeros m j := by
  obtain ⟨k, hk, ht⟩ := heightTest_of_sparse h m j 0 hj
  exact lowZeros_of_test hl hj ((le_max_left _ _).trans hk) ht

end PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

end
