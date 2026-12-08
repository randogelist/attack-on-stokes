import MasterPackage.WeilThetaGaussianRationalNodesV57_uncompiled
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section

namespace MasterPackage.WeilThetaGaussianRationalExpV58

open WeilThetaGaussianRationalNodesV57

/-!
SOURCE ONLY — UNCOMPILED.

A rational, finite-operation enclosure kernel for exp(-x).

For q >= 0 and M=2^s with q<=M, put y=q/M. The tangent inequality
for the exponential gives

  1-y <= exp(-y) <= 1/(1+y),   0<=y<=1.

Using exp(-y)^M=exp(-q), we obtain rational endpoints

  L(q,s) = (1-q/2^s)^(2^s),
  U(q,s) = (2^s/(2^s+q))^(2^s),

with L(q,s) <= exp(-q) <= U(q,s).

This is a genuine rational arithmetic construction, not an interval
field whose endpoints are supplied without an algorithm. Its only
precondition is the scale choice 2^s >= q. The bracket width is itself
a rational number which can be checked and refined by increasing s.

A second theorem propagates these rational endpoints through any
rational bracket for a nonnegative real exponent. This is the kernel
needed for the Gaussian terms exp(-pi*m^2*t) in V56/V57.

This file does not yet generate rational brackets for pi, log(t), or
arbitrary real boundary parameters T. Those are separate input-bound
producers and remain explicit next tasks.
-/

/-- Rational lower endpoint for exp(-q), at dyadic scale 2^s. -/
def rationalExpNegLower (q : ℚ) (s : ℕ) : ℚ :=
  (1-q/(2:ℚ)^s)^(2^s)

/-- Rational upper endpoint for exp(-q), at dyadic scale 2^s. -/
def rationalExpNegUpper (q : ℚ) (s : ℕ) : ℚ :=
  ((2:ℚ)^s/((2:ℚ)^s+q))^(2^s)

/-- Exact rational width of the exponential enclosure. -/
def rationalExpNegWidth (q : ℚ) (s : ℕ) : ℚ :=
  rationalExpNegUpper q s-rationalExpNegLower q s

theorem rationalExpNegLower_nonneg
    (q : ℚ) (s : ℕ) (hq : 0≤q) (hscale : q≤(2:ℚ)^s) :
    0≤rationalExpNegLower q s := by
  unfold rationalExpNegLower
  apply pow_nonneg
  apply sub_nonneg.mpr
  exact (div_le_one (by positivity : 0<(2:ℚ)^s)).2 hscale

theorem rationalExpNegUpper_pos
    (q : ℚ) (s : ℕ) (hq : 0≤q) :
    0<rationalExpNegUpper q s := by
  unfold rationalExpNegUpper
  apply pow_pos
  apply div_pos
  · positivity
  · positivity

/-- Core dyadic rational enclosure for a rational nonnegative exponent. -/
theorem RATIONAL_EXP_NEG_ENCLOSURE
    (q : ℚ) (s : ℕ) (hq : 0≤q)
    (hscale : q≤(2:ℚ)^s) :
    (rationalExpNegLower q s:ℝ)≤Real.exp (-(q:ℝ)) ∧
      Real.exp (-(q:ℝ))≤(rationalExpNegUpper q s:ℝ) := by
  let M : ℕ := 2^s
  let y : ℝ := (q:ℝ)/(M:ℝ)
  have hM : 0<(M:ℝ) := by
    dsimp [M]
    positivity
  have hy0 : 0≤y := by
    dsimp [y]
    exact div_nonneg (by exact_mod_cast hq) hM.le
  have hy1 : y≤1 := by
    dsimp [y,M]
    have hs : (q:ℝ)≤(2:ℝ)^s := by exact_mod_cast hscale
    exact (div_le_one hM).2 hs
  have hmul : (M:ℝ)*y=(q:ℝ) := by
    dsimp [y]
    field_simp
  have hlow : 1-y≤Real.exp (-y) := by
    have h := Real.add_one_le_exp (-y)
    linarith
  have hupper : Real.exp (-y)≤(1+y)⁻¹ := by
    have h := Real.add_one_le_exp y
    have hi := (inv_le_inv₀ (by positivity : 0<1+y) (Real.exp_pos y)).2 h
    simpa [Real.exp_neg] using hi
  have hpow : (Real.exp (-y))^M=Real.exp (-(q:ℝ)) := by
    have heq : -(q:ℝ)=(M:ℝ)*(-y) := by
      rw [← hmul]
      ring
    rw [heq,Real.exp_nat_mul]
  have hlowM := pow_le_pow_left₀ (by linarith : 0≤1-y) hlow M
  have hupperM := pow_le_pow_left₀ (by positivity : 0≤Real.exp (-y)) hupper M
  rw [hpow] at hlowM hupperM
  have hlowerCast :
      (rationalExpNegLower q s:ℝ)=(1-y)^M := by
    unfold rationalExpNegLower
    dsimp [y,M]
    push_cast
    congr 1
    field_simp
  have hupperCast :
      (rationalExpNegUpper q s:ℝ)=((1+y)⁻¹)^M := by
    unfold rationalExpNegUpper
    dsimp [y,M]
    push_cast
    congr 1
    field_simp
  exact ⟨by rw [hlowerCast]; exact hlowM,
    by rw [hupperCast]; exact hupperM⟩

theorem rationalExpNegWidth_nonneg
    (q : ℚ) (s : ℕ) (hq : 0≤q)
    (hscale : q≤(2:ℚ)^s) :
    0≤rationalExpNegWidth q s := by
  unfold rationalExpNegWidth
  have h := RATIONAL_EXP_NEG_ENCLOSURE q s hq hscale
  have hcast : (rationalExpNegLower q s:ℝ)≤
      (rationalExpNegUpper q s:ℝ) := h.1.trans h.2
  exact_mod_cast hcast

/-- A rational interval name for a nonnegative real exponent. -/
structure RationalNonnegativeExponentBracket (x : ℝ) where
  lower : ℚ
  upper : ℚ
  lower_nonneg : 0≤lower
  lower_le_x : (lower:ℝ)≤x
  x_le_upper : x≤(upper:ℝ)

namespace RationalNonnegativeExponentBracket

variable {x : ℝ}
variable (P : RationalNonnegativeExponentBracket x)

/-- Propagate rational endpoint enclosures through the decreasing map
    x |-> exp(-x). The two dyadic scales can be chosen independently. -/
theorem EXP_NEG_BRACKET
    (sLower sUpper : ℕ)
    (hLowerScale : P.lower≤(2:ℚ)^sLower)
    (hUpperScale : P.upper≤(2:ℚ)^sUpper) :
    (rationalExpNegLower P.upper sUpper:ℝ)≤Real.exp (-x) ∧
      Real.exp (-x)≤(rationalExpNegUpper P.lower sLower:ℝ) := by
  have hlo := RATIONAL_EXP_NEG_ENCLOSURE P.lower sLower
    P.lower_nonneg hLowerScale
  have hupperNonneg : 0≤P.upper := by
    exact_mod_cast (show (0:ℝ)≤(P.upper:ℝ) by
      linarith [P.lower_nonneg,P.lower_le_x,P.x_le_upper])
  have hhi := RATIONAL_EXP_NEG_ENCLOSURE P.upper sUpper
    hupperNonneg hUpperScale
  constructor
  · calc
      _ ≤ Real.exp (-(P.upper:ℝ)) := hhi.1
      _ ≤ Real.exp (-x) := Real.exp_le_exp.mpr (neg_le_neg P.x_le_upper)
  · calc
      Real.exp (-x) ≤ Real.exp (-(P.lower:ℝ)) :=
        Real.exp_le_exp.mpr (neg_le_neg P.lower_le_x)
      _ ≤ _ := hlo.2

end RationalNonnegativeExponentBracket

/-- Finite certificate object for a real negative exponential. -/
structure RationalExpNegCertificate (x : ℝ) where
  argument : RationalNonnegativeExponentBracket x
  lowerScale : ℕ
  upperScale : ℕ
  lowerScale_ok : argument.lower≤(2:ℚ)^lowerScale
  upperScale_ok : argument.upper≤(2:ℚ)^upperScale

namespace RationalExpNegCertificate

variable {x : ℝ}
variable (P : RationalExpNegCertificate x)

def lower : ℚ :=
  rationalExpNegLower P.argument.upper P.upperScale

def upper : ℚ :=
  rationalExpNegUpper P.argument.lower P.lowerScale

def width : ℚ := P.upper-P.lower

theorem sound :
    (P.lower:ℝ)≤Real.exp (-x) ∧
      Real.exp (-x)≤(P.upper:ℝ) :=
  P.argument.EXP_NEG_BRACKET P.lowerScale P.upperScale
    P.lowerScale_ok P.upperScale_ok

theorem width_nonneg : 0≤P.width := by
  unfold width lower upper
  have h := P.sound
  have hreal : (P.lower:ℝ)≤(P.upper:ℝ) := h.1.trans h.2
  exact_mod_cast hreal

end RationalExpNegCertificate

/-- Gaussian exponent bracket interface. The arithmetic expression
    pi*m^2*t is the only non-rational input; its rational enclosure is
    an explicit independently checkable proof field. -/
def gaussianExponentBracket
    (m : ℕ) (t : ℝ) (ht : 0≤t)
    (lo hi : ℚ)
    (hlo : (lo:ℝ)≤Real.pi*(m:ℝ)^2*t)
    (hhi : Real.pi*(m:ℝ)^2*t≤(hi:ℝ))
    (hlo0 : 0≤lo) :
    RationalNonnegativeExponentBracket
      (Real.pi*(m:ℝ)^2*t) :=
  ⟨lo,hi,hlo0,hlo,hhi⟩

/-- The resulting exact rational interval for one Gaussian term. -/
def gaussianTermRationalCertificate
    (m : ℕ) (t : ℝ) (ht : 0≤t)
    (lo hi : ℚ)
    (hlo : (lo:ℝ)≤Real.pi*(m:ℝ)^2*t)
    (hhi : Real.pi*(m:ℝ)^2*t≤(hi:ℝ))
    (hlo0 : 0≤lo)
    (sLower sUpper : ℕ)
    (hLowerScale : lo≤(2:ℚ)^sLower)
    (hUpperScale : hi≤(2:ℚ)^sUpper) :
    RationalExpNegCertificate (Real.pi*(m:ℝ)^2*t) where
  argument := gaussianExponentBracket m t ht lo hi hlo hhi hlo0
  lowerScale := sLower
  upperScale := sUpper
  lowerScale_ok := hLowerScale
  upperScale_ok := hUpperScale

theorem GAUSSIAN_TERM_RATIONAL_INTERVAL
    (m : ℕ) (t : ℝ) (ht : 0≤t)
    (lo hi : ℚ)
    (hlo : (lo:ℝ)≤Real.pi*(m:ℝ)^2*t)
    (hhi : Real.pi*(m:ℝ)^2*t≤(hi:ℝ))
    (hlo0 : 0≤lo)
    (sLower sUpper : ℕ)
    (hLowerScale : lo≤(2:ℚ)^sLower)
    (hUpperScale : hi≤(2:ℚ)^sUpper) :
    ((gaussianTermRationalCertificate m t ht lo hi hlo hhi hlo0
      sLower sUpper hLowerScale hUpperScale).lower:ℝ)≤
        Real.exp (-Real.pi*(m:ℝ)^2*t) ∧
      Real.exp (-Real.pi*(m:ℝ)^2*t)≤
        ((gaussianTermRationalCertificate m t ht lo hi hlo hhi hlo0
          sLower sUpper hLowerScale hUpperScale).upper:ℝ) := by
  have h := (gaussianTermRationalCertificate m t ht lo hi hlo hhi hlo0
    sLower sUpper hLowerScale hUpperScale).sound
  simpa [RationalExpNegCertificate.lower,RationalExpNegCertificate.upper,
    gaussianTermRationalCertificate,gaussianExponentBracket] using h

end MasterPackage.WeilThetaGaussianRationalExpV58

#print axioms MasterPackage.WeilThetaGaussianRationalExpV58.RATIONAL_EXP_NEG_ENCLOSURE
#print axioms MasterPackage.WeilThetaGaussianRationalExpV58.RationalNonnegativeExponentBracket.EXP_NEG_BRACKET
#print axioms MasterPackage.WeilThetaGaussianRationalExpV58.GAUSSIAN_TERM_RATIONAL_INTERVAL
