import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandXi
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Growth on disks before centering

A common exponent lets finite sums, products and fixed translates share
one growth estimate. The constant may depend on the object. Passing
between consecutive dyadic radii gives the exponent log₂ 3 < 2.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open OverflowResidueRH

def Envelope (f : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ s : ℂ, ‖s‖ ≤ 2^n → ‖f s‖ ≤ Real.exp (C * 3^n)

namespace Envelope

variable {f g : ℂ → ℂ}

theorem const (a : ℂ) : Envelope (fun _ => a) := by
  refine ⟨‖a‖, norm_nonneg _, fun n _ _ => ?_⟩
  exact (le_mul_of_one_le_right (norm_nonneg _)
    (one_le_pow₀ (n := n) (by norm_num : (1 : ℝ) ≤ 3))).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

theorem mul (hf : Envelope f) (hg : Envelope g) : Envelope (fun s => f s * g s) := by
  obtain ⟨C, hC, u⟩ := hf
  obtain ⟨D, hD, v⟩ := hg
  refine ⟨C+D, add_nonneg hC hD, fun n s hs => ?_⟩
  rw [norm_mul, add_mul, Real.exp_add]
  exact mul_le_mul (u n s hs) (v n s hs) (norm_nonneg _) (Real.exp_pos _).le

theorem add (hf : Envelope f) (hg : Envelope g) : Envelope (fun s => f s + g s) := by
  obtain ⟨C, hC, u⟩ := hf
  obtain ⟨D, hD, v⟩ := hg
  refine ⟨C+D+1, by positivity, fun n s hs => ?_⟩
  have hp : 0 ≤ (3 : ℝ)^n := by positivity
  have hu := (u n s hs).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) hp))
  have hv := (v n s hs).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) hp))
  refine ((norm_add_le _ _).trans (add_le_add hu hv)).trans ?_
  rw [← mul_two, add_mul (C+D) 1, one_mul, Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  linarith only [one_le_pow₀ (n := n) (by norm_num : (1 : ℝ) ≤ 3),
    Real.add_one_le_exp ((3 : ℝ)^n)]

theorem sum {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (h : ∀ i, Envelope (F i)) :
    Envelope (fun s => ∑ i ∈ S, F i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem prod {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (h : ∀ i, Envelope (F i)) :
    Envelope (fun s => ∏ i ∈ S, F i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

theorem comp (hf : Envelope f) (g : ℂ → ℂ)
    (h : ∀ s, ‖g s‖ ≤ 1 + ‖s‖) : Envelope (fun s => f (g s)) := by
  obtain ⟨C, hC, u⟩ := hf
  refine ⟨3*C, by positivity, fun n s hs => ?_⟩
  have hg : ‖g s‖ ≤ 2^(n+1) := by
    rw [pow_succ]
    linarith only [h s, hs, one_le_pow₀ (n := n) (by norm_num : (1 : ℝ) ≤ 2)]
  refine (u _ _ hg).trans_eq ?_
  rw [pow_succ]
  ring_nf

theorem translate (hf : Envelope f) (a : ℂ) : Envelope (fun s => f (s+a)) := by
  obtain ⟨C, hC, u⟩ := hf
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 + ‖a‖) (by norm_num : (1 : ℝ) < 2)
  refine ⟨C * 3^k, by positivity, fun n s hs => ?_⟩
  have hb : ‖s+a‖ ≤ 2^(k+n) := by
    rw [pow_add]
    have hn := one_le_pow₀ (n := n) (by norm_num : (1 : ℝ) ≤ 2)
    linarith only [norm_add_le s a, hs, le_mul_of_one_le_right (norm_nonneg a) hn,
      mul_le_mul_of_nonneg_right hk.le (zero_le_one.trans hn)]
  simpa only [pow_add, mul_assoc] using u _ _ hb

theorem order {Z : ℂ → Prop} (A : Completed Z) (hf : Envelope A.value) : A.OrderBound := by
  obtain ⟨C, hC, u⟩ := hf
  let θ := Real.logb 2 3
  have hb : (1 : ℝ) < 2 := by norm_num
  have hθ : 1 ≤ θ := (Real.le_logb_iff_rpow_le hb (by norm_num : (0 : ℝ) < 3)).mpr
    (by rw [Real.rpow_one]; norm_num)
  have ht : θ < 2 := (Real.logb_lt_iff_lt_rpow hb (by norm_num : (0 : ℝ) < 3)).mpr
    (by rw [Real.rpow_two]; norm_num)
  refine ⟨3*C, θ, by positivity, hθ, ht, fun s => ?_⟩
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near
    (le_add_of_nonneg_right (norm_nonneg s) : 1 ≤ 1 + ‖s‖) hb
  have he : (2 : ℝ)^θ = 3 := Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have hp : (3 : ℝ)^n ≤ (1 + ‖s‖)^θ := by
    rw [← he, Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.rpow_le_rpow (by positivity) hn (zero_le_one.trans hθ)
  refine (u (n+1) s (by linarith only [hn'])).trans (Real.exp_le_exp.mpr ?_)
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left hp hC]

theorem xi : Envelope entireRiemannXi := by
  let J := entireXiPullbackThetaDyadicBoundaryGrowthData
  have ha := J.A_nonneg
  have hb := J.A₀_nonneg
  refine ⟨2 * J.A * 3^J.lower + J.A₀, by positivity, fun n s hs => ?_⟩
  have hh : ‖s‖ ≤ entireXiPullbackJensenOuterRadius (J.lower+n) := by
    rw [entireXiPullbackJensenOuterRadius, entireXiPullbackJensenInnerRadius, pow_add]
    linarith only [hs, norm_nonneg s, le_mul_of_one_le_left
      (by positivity : 0 ≤ (2 : ℝ)^n)
      (one_le_pow₀ (n := J.lower) (by norm_num : (1 : ℝ) ≤ 2))]
  refine (Xi.in_disk J _ (Nat.le_add_right _ _) s hh).trans (Real.exp_le_exp.mpr ?_)
  rw [pow_add]
  linarith only [le_mul_of_one_le_right hb (one_le_pow₀ (n := n) (by norm_num : (1 : ℝ) ≤ 3))]

end Envelope

end Secondgen.Admission.OddURH.GrandReadout

end
