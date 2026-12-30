import CollatzUniformPrefixBound.Spine.Transform
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
For the pair at position k in the reversed word the number of unexposed
bits after the pair is t - (2*k+2). The lifted phase is chosen canonically,
so that only the counts of pairs strictly before k affect its value.
-/

noncomputable section
namespace CollatzUniformPrefixBound
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

def pairPhase {h : ℕ} (z : Res h) (t j : ℕ) (c : ℕ → ℕ) (k : ℕ) : Res h :=
  z * 3^(j + ∑ i ∈ range k, c i) * 2^(t-(2*k+2))

def phaseLift {h : ℕ} (z : Res h) (t j : ℕ) (c : ℕ → ℕ) (k : ℕ) : ℤ :=
  (pairPhase z t j c k).valMinAbs

def phaseCarry {h : ℕ} (z : Res h) (t j : ℕ) (c : ℕ → ℕ) (k : ℕ) : ℤ :=
  (4 * phaseLift z t j c (k+1) - 3^(c k) * phaseLift z t j c k) / 3^(h+1)

theorem pairPhase_start {h : ℕ} (z : Res h) (t j : ℕ) (c : ℕ → ℕ) :
    pairPhase z (t+2) j c 0 = z * 3^j * 2^t := by
  simp [pairPhase]

theorem pairPhase_tail {h : ℕ} (z : Res h) (t j : ℕ) (c : ℕ → ℕ) (k : ℕ) :
    pairPhase z (t+2) j c (k+1) = pairPhase z t (j+c 0) (fun i => c (i+1)) k := by
  unfold pairPhase
  rw [sum_range_succ', show t+2-(2*(k+1)+2) = t-(2*k+2) by omega]
  rw [show j + ((∑ i ∈ range k, c (i+1)) + c 0) =
    j + c 0 + ∑ i ∈ range k, c (i+1) by omega]

theorem phaseLift_cast {h : ℕ} (z : Res h) (t j : ℕ) (c : ℕ → ℕ) (k : ℕ) :
    (phaseLift z t j c k : Res h) = pairPhase z t j c k :=
  ZMod.coe_valMinAbs _

theorem phaseLift_centered {h : ℕ} (z : Res h) (t j : ℕ) (c : ℕ → ℕ) (k : ℕ) :
    2 * |phaseLift z t j c k| ≤ (3 : ℤ)^(h+1) := by
  have hm := (pairPhase z t j c k).valMinAbs_mem_Ioc
  have hl : -((3^(h+1) : ℕ) : ℤ) < phaseLift z t j c k * 2 := hm.1
  have hu : phaseLift z t j c k * 2 ≤ ((3^(h+1) : ℕ) : ℤ) := hm.2
  push_cast at hl hu
  rcases le_total 0 (phaseLift z t j c k) with hn | hn
  · rw [abs_of_nonneg hn]
    linarith only [hu]
  · rw [abs_of_nonpos hn]
    linarith only [hl]

theorem phaseLift_history {h : ℕ} (z : Res h) (t j : ℕ) {c d : ℕ → ℕ} {k : ℕ}
    (hc : ∀ i < k, c i = d i) : phaseLift z t j c k = phaseLift z t j d k := by
  have hh : ∑ i ∈ range k, c i = ∑ i ∈ range k, d i :=
    sum_congr rfl fun i hi => hc i (mem_range.mp hi)
  simp only [phaseLift, pairPhase, hh]

theorem phaseLift_ne_zero {h : ℕ} {z : Res h} (hz : z * 3^h ≠ 0)
    (t j : ℕ) (c : ℕ → ℕ) (k : ℕ) (hk : j + ∑ i ∈ range k, c i ≤ h) :
    phaseLift z t j c k ≠ 0 := by
  have h2 : IsUnit (2 : Res h) := by
    simpa only [Nat.cast_ofNat] using
      (ZMod.isUnit_iff_coprime 2 (3^(h+1))).2
        ((show Nat.Coprime 2 3 by decide).pow_right _)
  intro he
  have hz0 : pairPhase z t j c k = 0 := by
    rw [← phaseLift_cast, he, Int.cast_zero]
  let r := j + ∑ i ∈ range k, c i
  have hu : IsUnit ((2 : Res h)^(t-(2*k+2))) := h2.pow _
  have hx : z * 3^r = 0 := hu.mul_left_eq_zero.mp hz0
  apply hz
  calc
    _ = z * 3^r * 3^(h-r) := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hk]
    _ = 0 := by rw [hx, zero_mul]

theorem pairPhase_step {h : ℕ} (z : Res h) (t j : ℕ) (c : ℕ → ℕ)
    (k : ℕ) (hk : 2*(k+1)+2 ≤ t) :
    4 * pairPhase z t j c (k+1) = 3^(c k) * pairPhase z t j c k := by
  have ht : t-(2*k+2) = (t-(2*(k+1)+2)) + 2 := by omega
  unfold pairPhase
  rw [sum_range_succ, ← Nat.add_assoc j, pow_add (3 : Res h) _ (c k),
    ht, pow_add (2 : Res h) _ 2]
  ring

theorem phaseCarry_step {h : ℕ} (z : Res h) (t j : ℕ) (c : ℕ → ℕ)
    (k : ℕ) (hk : 2*(k+1)+2 ≤ t) :
    4 * phaseLift z t j c (k+1) =
      3^(c k) * phaseLift z t j c k + phaseCarry z t j c k * 3^(h+1) := by
  have hd : ((3^(h+1) : ℕ) : ℤ) ∣
      4 * phaseLift z t j c (k+1) - 3^(c k) * phaseLift z t j c k := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, phaseLift_cast]
    exact sub_eq_zero.mpr (pairPhase_step z t j c k hk)
  push_cast at hd
  unfold phaseCarry
  rw [Int.ediv_mul_cancel hd]
  ring

/-- The first two conjuncts give Carry.Chain and Carry.Centered by definition.
An initial path may use n transitions when the pair at index n still exists. -/
theorem phase_chain {h : ℕ} {z : Res h} (hz : z * 3^h ≠ 0)
    (t j : ℕ) (hj : j ≤ h) (c : ℕ → ℕ) (n : ℕ) (ht : 2*n+2 ≤ t) :
    ∃ b m : ℕ → ℤ,
      (∀ k < n, 4 * b (k+1) = 3^(c k) * b k + m k * 3^(h+1)) ∧
      (∀ k ≤ n, 2 * |b k| ≤ 3^(h+1)) ∧ b 0 ≠ 0 ∧
      (∀ k, (b k : Res h) = pairPhase z t j c k) := by
  refine ⟨phaseLift z t j c, phaseCarry z t j c, ?_, ?_, ?_, phaseLift_cast z t j c⟩
  · exact fun k hk => phaseCarry_step z t j c k (by omega)
  · exact fun k _ => phaseLift_centered z t j c k
  · exact phaseLift_ne_zero hz t j c 0 (by simpa using hj)

def pairRho : ℝ := Real.cos (Real.pi / 14)

theorem pairRho_nonneg : 0 ≤ pairRho := by
  unfold pairRho
  apply Real.cos_nonneg_of_mem_Icc
  constructor <;> linarith only [Real.pi_pos]

theorem pairRho_lt_one : pairRho < 1 := by
  have hx : Real.pi / 14 ≤ Real.pi := by linarith only [Real.pi_pos]
  simpa only [pairRho, Real.cos_zero] using
    Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ)) hx (by positivity)

private theorem pair_norm_sq (θ : ℝ) :
    ‖(1 : ℂ) + Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)‖^2 =
      (2 * Real.cos θ)^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_one,
    one_mul, Complex.conj_re, Complex.exp_ofReal_mul_I_re,
    Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, Real.cos_two_mul]
  ring

/-- Chord bound on the centered interval for the positive character. -/
theorem centered_pair_norm {D : ℕ} [NeZero D] (b : ℤ)
    (hc : 2 * |b| ≤ (D : ℤ)) (hl : (D : ℤ) ≤ 14 * |b|) :
    ‖(1 : ℂ) + ZMod.stdAddChar (b : ZMod D)‖ ≤ 2 * pairRho := by
  let θ := Real.pi * (b : ℝ) / (D : ℝ)
  have hD : 0 < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
  have hc' : 2 * |(b : ℝ)| ≤ (D : ℝ) := by exact_mod_cast hc
  have hl' : (D : ℝ) ≤ 14 * |(b : ℝ)| := by exact_mod_cast hl
  have hθ : |θ| = Real.pi * |(b : ℝ)| / (D : ℝ) := by
    unfold θ
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hD]
  have low : Real.pi/14 ≤ |θ| := by
    rw [hθ, le_div_iff₀ hD]
    linarith only [mul_le_mul_of_nonneg_left hl' Real.pi_pos.le]
  have high : |θ| ≤ Real.pi/2 := by
    rw [hθ, div_le_iff₀ hD]
    linarith only [mul_le_mul_of_nonneg_left hc' Real.pi_pos.le]
  have hn : 0 ≤ Real.cos |θ| :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith only [low, Real.pi_pos], high⟩
  have hu : Real.cos |θ| ≤ pairRho :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith only [high,Real.pi_pos]) low
  have harg : 2 * (Real.pi : ℂ) * Complex.I * b / D =
      ((2 * θ : ℝ) : ℂ) * Complex.I := by
    unfold θ
    push_cast
    ring
  rw [ZMod.stdAddChar_coe, harg]
  have hlhs := norm_nonneg ((1 : ℂ) + Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I))
  have hrhs : 0 ≤ 2 * pairRho := mul_nonneg (by norm_num) pairRho_nonneg
  apply (sq_le_sq₀ hlhs hrhs).mp
  rw [pair_norm_sq, ← Real.cos_abs θ]
  exact pow_le_pow_left₀ (mul_nonneg (by norm_num) hn)
    (mul_le_mul_of_nonneg_left hu (by norm_num)) 2

theorem pairPhase_contraction {h : ℕ} (z : Res h) (t j : ℕ) (c : ℕ → ℕ) (k : ℕ)
    (hl : (3 : ℤ)^(h+1) ≤ 14 * |phaseLift z t j c k|) :
    ‖(1 : ℂ) + ZMod.stdAddChar (pairPhase z t j c k)‖ ≤ 2 * pairRho := by
  rw [← phaseLift_cast]
  apply centered_pair_norm
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using phaseLift_centered z t j c k
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using hl

end CollatzUniformPrefixBound
end
