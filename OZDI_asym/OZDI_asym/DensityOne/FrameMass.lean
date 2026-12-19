import OZDI_asym.DensityOne.MonoDegree
import OZDI_asym.DensityOne.ShellScale
import OZDI_asym.DensityOne.PatternGrowth

/-!
# Coefficient mass on a dyadic shell

Once the shell size s dominates the jet constant, the number of columns
and the degree, the mass is at most s times (s · s!) to the power s.
Its logarithm fits within the shell allowance U.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

open Filter

private theorem frame_degree_le {t s : ℕ} (ht : ((t + 2) ^ 6) ^ (t + 1) ≤ s) :
    t ≤ s := by
  have h1 : 1 ≤ t + 2 := by omega
  calc
    t ≤ (t + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (t + 2) ^ 6 := pow_le_pow_right₀ h1 (by decide : 1 ≤ 6)
    _ = ((t + 2) ^ 6) ^ 1 := (pow_one _).symm
    _ ≤ ((t + 2) ^ 6) ^ (t + 1) :=
      pow_le_pow_right₀ (one_le_pow₀ h1) (by omega)
    _ ≤ s := ht

private theorem frame_exponent {s : ℝ} (hs : 4 ≤ s) :
    s + s * (s + s * s) ≤ s ^ 10 := by
  have h1 : 1 ≤ s := by linarith
  have h13 : s ≤ s ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 (by decide : 1 ≤ 3)
  have h23 : s ^ 2 ≤ s ^ 3 := pow_le_pow_right₀ h1 (by decide)
  calc
    _ = s + s ^ 2 + s ^ 3 := by ring
    _ ≤ 3 * s ^ 3 := by linarith only [h13, h23]
    _ ≤ s * s ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = s ^ 4 := by ring
    _ ≤ _ := pow_le_pow_right₀ h1 (by decide : 4 ≤ 10)

private theorem frame_dyadic (i : ℕ) : i + 1 ≤ 2 ^ i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [pow_succ]
    omega

private theorem frame_allowance {i : ℕ} (hs : 4 ≤ shellSize i) :
    (shellSize i : ℝ) ^ 10 ≤ shellU (2 ^ i) (shellSize i) := by
  have hp : (0 : ℝ) < shellSize i := Nat.cast_pos.mpr (by omega)
  have h16 : shellSize i ^ 16 ≤ 2 ^ i :=
    (shellSize_pow_le i).trans ((Nat.le_succ i).trans (frame_dyadic i))
  apply (le_div_iff₀ (pow_pos hp 6)).mpr
  rw [← pow_add, show (10 + 6 : ℕ) = 16 by rfl]
  exact_mod_cast h16

private theorem frame_mass_aux {s t : ℕ} (hs : 4 ≤ s) (hc : jetMassConstant ≤ s)
    (ht : t ≤ s) (hm : ((t + 1) ^ 2 + 1) ^ t ≤ s) :
    (∑ j ∈ monoCols t, ∑' l : ℕ, ‖coefficients (monoBasis j) (l + 1)‖) ≤
      Real.exp ((s : ℝ) ^ 10) := by
  have he : (s : ℝ) ≤ Real.exp s := by linarith [Real.add_one_le_exp (s : ℝ)]
  have hf : (Nat.factorial t : ℝ) ≤ Real.exp ((s : ℝ) * s) := by
    have h : (Nat.factorial t : ℝ) ≤ (s : ℝ) ^ s := by
      exact_mod_cast (Nat.factorial_le ht).trans (Nat.factorial_le_pow s)
    rw [Real.exp_nat_mul]
    exact h.trans (pow_le_pow_left₀ (Nat.cast_nonneg s) he s)
  have hb : jetMassConstant * (Nat.factorial t : ℝ) ≤ Real.exp (s + (s : ℝ) * s) := by
    rw [Real.exp_add]
    exact mul_le_mul (hc.trans he) hf (Nat.cast_nonneg _) (Real.exp_pos _).le
  have hp : (jetMassConstant * (Nat.factorial t : ℝ)) ^ t ≤
      Real.exp ((s : ℝ) * (s + (s : ℝ) * s)) := by
    rw [Real.exp_nat_mul]
    exact (pow_le_pow_right₀ (jetMassRate_ge_one t) ht).trans
      (pow_le_pow_left₀ (zero_le_one.trans (jetMassRate_ge_one t)) hb s)
  refine (monoCols_mass t).trans ?_
  refine (mul_le_mul ((Nat.cast_le.mpr hm).trans he) hp
    (pow_nonneg (zero_le_one.trans (jetMassRate_ge_one t)) _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_monotone (frame_exponent (by exact_mod_cast hs))

theorem frame_mass :
    ∀ᶠ i : ℕ in atTop,
      (∑ j ∈ monoCols (shellDegree i), ∑' l : ℕ, ‖coefficients (monoBasis j) (l + 1)‖) ≤
        Real.exp (shellU (2 ^ i) (shellSize i)) := by
  have hg : Tendsto (fun i : ℕ => (shellSize i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp shellSize_tendsto
  filter_upwards [shellSize_tendsto.eventually_ge_atTop 4,
    hg.eventually_ge_atTop jetMassConstant, shellDegree_bound, shellDegree_monomials]
    with i hs hc ht hm
  exact (frame_mass_aux hs hc (frame_degree_le ht) hm).trans
    (Real.exp_monotone (frame_allowance hs))

end Secondgen.Admission.OZDIAsym.DensityOne

end
