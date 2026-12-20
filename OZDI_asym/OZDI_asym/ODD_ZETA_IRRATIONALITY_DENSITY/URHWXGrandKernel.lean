import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandEnvelope
import RiemannHypothesis.ComplexAnalysis.FactorialDyadicGrowth
import Mathlib.NumberTheory.LSeries.AbstractFuncEq

/-!
# Two distinct kernels in a Mellin functional equation

The decay rates on the two sides can differ. First extend each
large-x estimate down to 1, keeping the modified value at 1 separate.
Inversion uses the dual kernel. No self-duality is required.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

namespace Kernel

open Asymptotics Filter Set OverflowResidueRH

def Decays (f : ℝ → ℂ) : Prop :=
  ∃ p A : ℝ, 0 < p ∧ 0 ≤ A ∧ ∀ x : ℝ, 1 ≤ x → ‖f x‖ ≤ A * Real.exp (-(p*x))

theorem modified (P : WeakFEPair ℂ) (F : ℝ → ℝ)
    (he : ∀ x, P.f x - P.f₀ = (F x : ℂ)) (hc : ContinuousOn F (Ioi 0))
    (ho : ∃ p : ℝ, 0 < p ∧ IsBigO atTop F (fun x => Real.exp (-p*x))) :
    Decays P.f_modif := by
  obtain ⟨p, hp, h⟩ := ho
  obtain ⟨C, hC, hbound⟩ := h.exists_nonneg
  obtain ⟨X, hX⟩ := eventually_atTop.mp hbound.bound
  let S := Icc 1 (max 1 X)
  have hs : S ⊆ Ioi 0 := fun _ hx => zero_lt_one.trans_le hx.1
  have hw : ContinuousOn (fun x => ‖F x‖ * Real.exp (p*x)) S :=
    (hc.mono hs).norm.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn
  obtain ⟨y, _, hy⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (le_max_left 1 X)) hw
  let B := ‖F y‖ * Real.exp (p*y)
  have ha : 0 ≤ max C B := hC.trans (le_max_left _ _)
  refine ⟨p, max C B, hp, ha, fun x hx => ?_⟩
  rcases hx.eq_or_lt with rfl | hx'
  · simp only [show P.f_modif 1 = 0 by simp [WeakFEPair.f_modif], norm_zero]
    exact mul_nonneg ha (Real.exp_pos _).le
  have hm : P.f_modif x = (F x : ℂ) := by
    simpa [WeakFEPair.f_modif, hx', hx'.le] using he x
  rw [hm, Complex.norm_real]
  by_cases hxX : x ≤ max 1 X
  · have hb : ‖F x‖ * Real.exp (p*x) ≤ B := hy ⟨hx, hxX⟩
    calc
      _ = ‖F x‖ * Real.exp (p*x) * Real.exp (-(p*x)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hb.trans (le_max_right _ _)) (Real.exp_pos _).le
  · have hl := hX x ((le_max_right _ _).trans (le_of_not_ge hxX))
    have hb : ‖F x‖ ≤ C * Real.exp (-(p*x)) := by
      simpa only [neg_mul, Real.norm_of_nonneg (Real.exp_pos _).le] using hl
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

private theorem weaken {p q A B x : ℝ} (ha : 0 ≤ A) (hab : A ≤ B)
    (hp : q ≤ p) (hx : 0 ≤ x) :
    A * Real.exp (-(p*x)) ≤ B * Real.exp (-(q*x)) :=
  mul_le_mul hab (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hp hx)))
    (Real.exp_pos _).le (ha.trans hab)

theorem two_sided (P : WeakFEPair ℂ) (hε : P.ε = 1)
    (hf : Decays P.f_modif) (hg : Decays P.symm.f_modif) :
    ∃ H : MellinTwoSidedExponentialDecay P.f_modif, H.k = P.k := by
  obtain ⟨p, A, hp, hA, hu⟩ := hf
  obtain ⟨q, B, hq, hB, hv⟩ := hg
  refine ⟨⟨P.k, min p q, max A B, lt_min hp hq, hA.trans (le_max_left _ _),
    fun x hx => (hu x hx).trans (weaken hA (le_max_left _ _) (min_le_left _ _)
      (zero_le_one.trans hx)), ?_⟩, rfl⟩
  intro x hx hx1
  have hy : 0 < 1 / x := one_div_pos.mpr hx
  have hv' : ‖P.g_modif (1 / x)‖ ≤ max A B * Real.exp (-(min p q * (1 / x))) :=
    (hv (1 / x) (one_le_one_div hx hx1)).trans
      (weaken hB (le_max_right _ _) (min_le_right _ _) hy.le)
  have hi : P.f_modif x = (((1 / x)^P.k : ℝ) : ℂ) • P.g_modif (1 / x) := by
    simpa [hε, hx.ne'] using P.hf_modif_FE (1 / x) hy
  rw [hi, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hy.le _)]
  refine (mul_le_mul_of_nonneg_left hv' (Real.rpow_nonneg hy.le _)).trans_eq ?_
  rw [one_div, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
  ring_nf

theorem envelope (P : WeakFEPair ℂ) (hε : P.ε = 1) (hk : P.k ≤ 2)
    (hf : Decays P.f_modif) (hg : Decays P.symm.f_modif) : Envelope P.Λ₀ := by
  obtain ⟨H, hH⟩ := two_sided P hε hf hg
  let C := factorialDyadicGrowthRate (2 * H.A) (1 / H.p) 1
  have hc : 0 ≤ C := factorialDyadicGrowthRate_nonneg _ _ _
    (mul_nonneg (by norm_num) H.A_nonneg) (div_nonneg zero_le_one H.p_pos.le)
  refine ⟨2*C, by positivity, fun n s hs => ?_⟩
  let N : ℕ := 2^n + 1
  have hN : (N : ℝ) = 2^n + 1 := by simp [N]
  have hr := abs_le.mp ((Complex.abs_re_le_norm s).trans hs)
  have hu : s.re - 1 ≤ N := by rw [hN]; linarith only [hr.2]
  have hl : -(N : ℝ) - 2 ≤ s.re - 1 - H.k := by
    rw [hN, hH]
    linarith only [hr.1, hk]
  have hm : MellinConvergent P.f_modif s :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  refine (H.norm_mellin_le_exp_dyadic s 1 n N hu hl hm (by simp [N])).trans
    (Real.exp_le_exp.mpr ?_)
  change C * (((n+1 : ℕ) : ℝ) * 2^n) ≤ 2*C * 3^n
  rw [Nat.cast_add, Nat.cast_one]
  have hd : ((n : ℝ)+1) * 2^n ≤ 2 * 3^n :=
    (mul_le_mul_of_nonneg_right (by linarith : (n : ℝ)+1 ≤ (n : ℝ)+2)
      (by positivity : 0 ≤ (2 : ℝ)^n)).trans (Xi.rate n)
  linarith only [mul_le_mul_of_nonneg_left hd hc]

end Kernel

end Secondgen.Admission.OddURH.GrandReadout

end
