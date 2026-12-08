import MasterPackage.WeilThetaGaussianCanonicalScalesV63_uncompiled
import MasterPackage.WeilXiThetaEnvelopeV50_uncompiled
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

set_option autoImplicit false
noncomputable section

namespace MasterPackage.WeilThetaGaussianMajorantV64

open MasterPackage.WeilThetaSeriesDerivativeV54
open MasterPackage.WeilXiThetaEnvelopeV50

/-!
SOURCE ONLY — UNCOMPILED.

Give a rational upper bound for the fixed theta Fourier derivative
majorant from V54:

  A_theta = 3*pi * sum_{n in Z} |n|^2 exp(-pi*n^2).

V50's weighted exponential inequality at B=1 gives
  x*exp(-x) <= 2*exp(-x/2).

For x=pi*n^2, pi>3 and n>=1 imply
  n^2*exp(-pi*n^2) <= exp(-3*n/2) <= (1/2)^n.

Pairing positive and negative integer modes then gives
  sum_{n in Z} |n|^2 exp(-pi*n^2) <= 4.

Since pi<4, A_theta<=48. Therefore V54's prefactor derivative
constant A_theta/2+2 is at most 26.

This is a coarse but fully rational analytic envelope. It is intended
to make V55's mesh derivative error rationally upper-boundable once
the V60 logarithmic moment interval is inserted.
-/

/-- Positive Gaussian derivative mode. -/
def thetaPositiveDerivativeTerm (n : ℕ) : ℝ :=
  (n:ℝ)^2*Real.exp (-Real.pi*(n:ℝ)^2)

/-- The weighted exponential inequality controls each positive mode. -/
theorem thetaPositiveDerivativeTerm_le
    (n : ℕ) (hn : 1≤n) :
    thetaPositiveDerivativeTerm n≤(1/2:ℝ)^n := by
  let x : ℝ := Real.pi*(n:ℝ)^2
  have hx : 0<x := by
    dsimp [x]
    positivity
  have hweighted := pow_mul_exp_neg_le 1 x hx.le
  have hpi : 3≤Real.pi := Real.pi_gt_three.le
  have hnR : 1≤(n:ℝ) := by exact_mod_cast hn
  have hnSq : (n:ℝ)≤(n:ℝ)^2 := by nlinarith [sq_nonneg ((n:ℝ)-1)]
  have hscale : (3/2:ℝ)*(n:ℝ)≤x/2 := by
    dsimp [x]
    nlinarith [mul_nonneg (sub_nonneg.mpr hpi) (sq_nonneg (n:ℝ)),
      mul_nonneg (by norm_num : (0:ℝ)≤3/2) (sub_nonneg.mpr hnSq)]
  have hexpThreeHalves : (2:ℝ)<Real.exp (3/2) := by
    calc
      (2:ℝ)<Real.exp 1 := Real.exp_one_gt_two
      _ ≤ Real.exp (3/2) := Real.exp_le_exp.mpr (by norm_num)
  have hhalf : Real.exp (-(3/2:ℝ))≤(1/2:ℝ) := by
    rw [Real.exp_neg]
    exact one_div_le_one_div_of_le (by norm_num) hexpThreeHalves.le
  have hpow : Real.exp (-(3/2:ℝ)*(n:ℝ))≤(1/2:ℝ)^n := by
    rw [show -(3/2:ℝ)*(n:ℝ)=(n:ℝ)*(-(3/2:ℝ)) by ring,
      Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) hhalf n
  have hfirst :
      (n:ℝ)^2*Real.exp (-x)≤Real.exp (-x/2) := by
    have hbase :
        x*Real.exp (-x)≤2*Real.exp (-x/2) := by
      simpa [x] using hweighted
    have hEq :
        (n:ℝ)^2*Real.exp (-x)=
          (1/Real.pi)*(x*Real.exp (-x)) := by
      dsimp [x]
      field_simp [Real.pi_pos.ne']
      ring
    rw [hEq]
    calc
      _ ≤ (1/Real.pi)*(2*Real.exp (-x/2)) :=
        mul_le_mul_of_nonneg_left hbase (by positivity)
      _ ≤ Real.exp (-x/2) := by
        have hratio : 2/Real.pi≤1 :=
          (div_le_iff₀ Real.pi_pos).2 (by linarith [Real.pi_gt_three])
        have he : 0≤Real.exp (-x/2) := Real.exp_nonneg _
        nlinarith
  have hsecond : Real.exp (-x/2)≤Real.exp (-(3/2:ℝ)*(n:ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  unfold thetaPositiveDerivativeTerm
  exact (hfirst.trans (hsecond.trans hpow))

/-- The derivative Fourier series is even. -/
def thetaDerivativeIntegerTerm (n : ℤ) : ℝ :=
  thetaSeriesDerivativeTerm 1 n

theorem thetaDerivativeIntegerTerm_even :
    Function.Even thetaDerivativeIntegerTerm := by
  intro n
  simp [thetaDerivativeIntegerTerm,thetaSeriesDerivativeTerm]

theorem thetaDerivativeIntegerTerm_summable :
    Summable thetaDerivativeIntegerTerm := by
  simpa [thetaDerivativeIntegerTerm] using summable_thetaDerivativeMajorantTerm

theorem thetaDerivativeIntegerTsum_le_four :
    (∑' n : ℤ, thetaDerivativeIntegerTerm n)≤4 := by
  have hs := thetaDerivativeIntegerTerm_summable
  have heven := thetaDerivativeIntegerTerm_even
  have hsplit := tsum_int_eq_zero_add_two_mul_tsum_pnat heven hs
  have hzero : thetaDerivativeIntegerTerm 0=0 := by
    simp [thetaDerivativeIntegerTerm,thetaSeriesDerivativeTerm]
  have hNat : Summable (fun n : ℕ => thetaDerivativeIntegerTerm n) := by
    exact hs.comp_injective (fun a b h => Int.ofNat.inj h)
  have hShift :
      Summable (fun n : ℕ => thetaDerivativeIntegerTerm (n+1)) := by
    simpa only [Int.ofNat_add,Int.ofNat_one] using
      (summable_nat_add_iff 1).2 hNat
  have hgeom (n : ℕ) :
      thetaDerivativeIntegerTerm (n+1)≤(1/2:ℝ)^n := by
    have hterm := thetaPositiveDerivativeTerm_le (n+1) (by omega)
    have hpow : (1/2:ℝ)^(n+1)≤(1/2:ℝ)^n := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) (by norm_num)
    simpa [thetaDerivativeIntegerTerm,thetaSeriesDerivativeTerm,
      Int.natCast_add,Int.natCast_one] using hterm.trans hpow
  have hpos :
      (∑' n : ℕ+,thetaDerivativeIntegerTerm n)≤2 := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => thetaDerivativeIntegerTerm n)]
    calc
      _ ≤ ∑' n : ℕ,(1/2:ℝ)^n :=
        Summable.tsum_le_tsum hgeom hShift summable_geometric_two
      _ = 2 := tsum_geometric_two
  calc
    _ = thetaDerivativeIntegerTerm 0+
        2*(∑' n : ℕ+,thetaDerivativeIntegerTerm n) := hsplit
    _ = 2*(∑' n : ℕ+,thetaDerivativeIntegerTerm n) := by rw [hzero]; ring
    _ ≤ 2*2 := mul_le_mul_of_nonneg_left hpos (by norm_num)
    _ = 4 := by norm_num

/-- Rational upper bound for the theta derivative series constant. -/
theorem thetaDerivativeMajorant_le_48 :
    thetaDerivativeMajorant≤48 := by
  unfold thetaDerivativeMajorant
  have hsum := thetaDerivativeIntegerTsum_le_four
  have hpi : Real.pi≤4 := Real.pi_lt_four.le
  calc
    _ ≤ 3*Real.pi*4 :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 48 := by nlinarith

/-- V54's theta-prefactor derivative envelope is at most 26. -/
theorem thetaPrefactorDerivativeBound_le_26 :
    thetaPrefactorDerivativeBound≤26 := by
  unfold thetaPrefactorDerivativeBound
  have hA := thetaDerivativeMajorant_le_48
  linarith

/-- A rational constant sufficient for the V55 moment-density mesh
    derivative envelope. -/
def thetaPrefactorDerivativeRationalBound : ℚ := 26

theorem thetaPrefactorDerivative_le_rational :
    thetaPrefactorDerivativeBound≤
      (thetaPrefactorDerivativeRationalBound:ℝ) := by
  exact thetaPrefactorDerivativeBound_le_26

end MasterPackage.WeilThetaGaussianMajorantV64

#print axioms MasterPackage.WeilThetaGaussianMajorantV64.thetaPositiveDerivativeTerm_le
#print axioms MasterPackage.WeilThetaGaussianMajorantV64.thetaDerivativeIntegerTsum_le_four
#print axioms MasterPackage.WeilThetaGaussianMajorantV64.thetaDerivativeMajorant_le_48
#print axioms MasterPackage.WeilThetaGaussianMajorantV64.thetaPrefactorDerivativeBound_le_26
