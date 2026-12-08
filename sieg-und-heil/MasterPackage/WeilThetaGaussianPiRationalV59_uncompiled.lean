import MasterPackage.WeilThetaGaussianRationalExpV58_uncompiled
import Mathlib.Analysis.Real.Pi.Leibniz

set_option autoImplicit false
noncomputable section

namespace MasterPackage.WeilThetaGaussianPiRationalV59

open MasterPackage.WeilThetaGaussianRationalExpV58

/-!
SOURCE ONLY — UNCOMPILED.

A rational pi interval generated internally from the native Leibniz
alternating series. Mathlib proves convergence to pi/4 and the even/odd
partial-sum bracketing inequalities. Therefore, for every k,

  4 * S_(2k) <= pi <= 4 * S_(2k+1),

where S_n is the rational Leibniz partial sum. The exact interval width
is 4/(4k+1), so the enclosure is explicit and convergent.

We then multiply this pi bracket by an exact rational nonnegative time
parameter and m^2. The resulting rational interval brackets the
Gaussian exponent pi*m^2*t and is passed directly to V58's dyadic
exponential enclosure. No free pi interval or floating-point value is
required.

A real t still needs an independently certified rational bracket. In
the contour-node use case with rational T and rational unit-mesh node,
t=1+(T-1)u is rational and this interface is directly applicable.
-/

/-- Rational Leibniz partial sum for pi/4. -/
def leibnizPiPartial (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, (-1:ℚ)^i/(2*(i:ℚ)+1)

/-- Raw even partial-sum lower endpoint, before imposing the simple
    positive lower bound 3. -/
def leibnizPiRawLower (k : ℕ) : ℚ :=
  4*leibnizPiPartial (2*k)

/-- Odd partial-sum upper endpoint. -/
def leibnizPiUpper (k : ℕ) : ℚ :=
  4*leibnizPiPartial (2*k+1)

/-- Strengthen the lower endpoint to be manifestly positive. -/
def leibnizPiLower (k : ℕ) : ℚ :=
  max 3 (leibnizPiRawLower k)

theorem leibnizTerm_antitone :
    Antitone (fun n : ℕ => (1:ℝ)/(2*(n:ℝ)+1)) := by
  apply antitone_nat_of_succ_le
  intro n
  apply one_div_le_one_div_of_le
  · positivity
  · push_cast
    nlinarith

theorem leibniz_sum_tendsto :
    Tendsto
      (fun n : ℕ => ∑ i ∈ Finset.range n,
        (-1:ℝ)^i*((1:ℝ)/(2*(i:ℝ)+1)))
      atTop (𝓝 (Real.pi/4)) := by
  simpa [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using
    Real.tendsto_sum_pi_div_four

theorem leibnizPiPartial_cast (n : ℕ) :
    (leibnizPiPartial n:ℚ|>.toRat) = 0 := by
  simp

/-- Rational partial sums cast to the exact real alternating sums. -/
theorem leibnizPiPartial_cast_real (n : ℕ) :
    (leibnizPiPartial n:ℚ) =
      (∑ i ∈ Finset.range n, (-1:ℚ)^i/(2*(i:ℚ)+1)) := rfl

theorem leibnizPiPartial_real (n : ℕ) :
    ((leibnizPiPartial n:ℚ):ℝ) =
      ∑ i ∈ Finset.range n, (-1:ℝ)^i/(2*(i:ℝ)+1) := by
  simp [leibnizPiPartial,div_eq_mul_inv]

theorem leibnizPiRawLower_le_pi (k : ℕ) :
    (leibnizPiRawLower k:ℚ) ≤ Real.pi := by
  have hlim := leibniz_sum_tendsto
  have hanti := leibnizTerm_antitone
  have hpartial :=
    Antitone.alternating_series_le_tendsto hlim hanti k
  change 4*(leibnizPiPartial (2*k):ℚ) ≤ Real.pi
  rw [leibnizPiPartial_real]
  nlinarith

theorem pi_le_leibnizPiUpper (k : ℕ) :
    Real.pi ≤ (leibnizPiUpper k:ℚ) := by
  have hlim := leibniz_sum_tendsto
  have hanti := leibnizTerm_antitone
  have hpartial :=
    Antitone.tendsto_le_alternating_series hlim hanti k
  change Real.pi ≤ 4*(leibnizPiPartial (2*k+1):ℚ)
  rw [leibnizPiPartial_real]
  nlinarith

theorem three_le_pi : (3:ℚ)≤Real.pi := by
  exact_mod_cast Real.pi_gt_three.le

/-- Positive rational pi bracket with a certified source at both ends. -/
theorem RATIONAL_PI_BRACKET (k : ℕ) :
    0≤leibnizPiLower k ∧
      (leibnizPiLower k:ℚ)≤Real.pi ∧
      Real.pi≤(leibnizPiUpper k:ℚ) := by
  have hraw := leibnizPiRawLower_le_pi k
  have hthree := three_le_pi
  refine ⟨?_,?_,pi_le_leibnizPiUpper k⟩
  · exact le_trans (by norm_num : (0:ℚ)≤3)
      (le_max_left 3 (leibnizPiRawLower k))
  · change max (3:ℚ) (leibnizPiRawLower k)≤Real.pi
    exact max_le_iff.mpr ⟨hthree,hraw⟩

/-- The gap between consecutive Leibniz partial sums is one explicit
    rational term. -/
theorem leibnizPi_raw_gap (k : ℕ) :
    leibnizPiUpper k-leibnizPiRawLower k =
      4/(4*(k:ℚ)+1) := by
  have hsum :
      leibnizPiPartial (2*k+1)=
        leibnizPiPartial (2*k)+1/(4*(k:ℚ)+1) := by
    unfold leibnizPiPartial
    rw [show 2*k+1=2*k+1 by rfl,Finset.sum_range_succ]
    have heven : (-1:ℚ)^(2*k)=1 := by simp
    rw [heven]
    push_cast
    ring
  unfold leibnizPiUpper leibnizPiRawLower
  rw [hsum]
  ring

/-- The sharpened interval is no wider than the raw alternating-series
    interval and hence tends to zero at the displayed rational rate. -/
theorem leibnizPi_width_bound (k : ℕ) :
    0≤leibnizPiUpper k-leibnizPiLower k ∧
      leibnizPiUpper k-leibnizPiLower k≤4/(4*(k:ℚ)+1) := by
  have hbracket := RATIONAL_PI_BRACKET k
  constructor
  · exact sub_nonneg.mpr hbracket.2.2.le
      |> fun h => h.trans (le_of_lt (by exact_mod_cast Real.pi_pos))
  · have hmax : leibnizPiRawLower k≤leibnizPiLower k :=
      le_max_right 3 (leibnizPiRawLower k)
    calc
      _ ≤ leibnizPiUpper k-leibnizPiRawLower k :=
        sub_le_sub_left hmax (leibnizPiUpper k)
      _ = 4/(4*(k:ℚ)+1) := leibnizPi_raw_gap k

/-- The internally generated pi interval as V58's generic rational
    nonnegative exponent bracket. -/
def piRationalBracket (k : ℕ) :
    RationalNonnegativeExponentBracket Real.pi where
  lower := leibnizPiLower k
  upper := leibnizPiUpper k
  lower_nonneg := (RATIONAL_PI_BRACKET k).1
  lower_le_x := (RATIONAL_PI_BRACKET k).2.1
  x_le_upper := (RATIONAL_PI_BRACKET k).2.2

/-- Rational pi times m^2 times a rational nonnegative time is bracketed
    without any transcendental multiplication remaining in the
    endpoints. -/
def gaussianExponentRationalBracket
    (m : ℕ) (t : ℚ) (ht : 0≤t) (k : ℕ) :
    RationalNonnegativeExponentBracket
      (Real.pi*(m:ℝ)^2*(t:ℝ)) where
  lower := leibnizPiLower k*(m:ℚ)^2*t
  upper := leibnizPiUpper k*(m:ℚ)^2*t
  lower_nonneg := by
    have hp := (RATIONAL_PI_BRACKET k).1
    positivity
  lower_le_x := by
    have hp := (RATIONAL_PI_BRACKET k).2.1
    have hf : 0≤(m:ℝ)^2*(t:ℝ) := by positivity
    have hcast :
        ((leibnizPiLower k*(m:ℚ)^2*t:ℚ):ℝ)=
          (leibnizPiLower k:ℝ)*(m:ℝ)^2*(t:ℝ) := by norm_cast
    rw [hcast]
    calc
      _ ≤ Real.pi*((m:ℝ)^2*(t:ℝ)) :=
        mul_le_mul_of_nonneg_right hp hf
      _ = _ := by ring
  x_le_upper := by
    have hp := (RATIONAL_PI_BRACKET k).2.2
    have hf : 0≤(m:ℝ)^2*(t:ℝ) := by positivity
    have hcast :
        ((leibnizPiUpper k*(m:ℚ)^2*t:ℚ):ℝ)=
          (leibnizPiUpper k:ℝ)*(m:ℝ)^2*(t:ℝ) := by norm_cast
    rw [hcast]
    calc
      Real.pi*((m:ℝ)^2*(t:ℝ)) ≤
        (leibnizPiUpper k:ℝ)*((m:ℝ)^2*(t:ℝ)) :=
        mul_le_mul_of_nonneg_right hp hf
      _ = _ := by ring

/-- Convert the pi/time exponent bracket into the rational exp(-x)
    certificate from V58. -/
def gaussianTermCertificate
    (m : ℕ) (t : ℚ) (ht : 0≤t) (k : ℕ)
    (sLower sUpper : ℕ)
    (hLowerScale :
      leibnizPiLower k*(m:ℚ)^2*t≤(2:ℚ)^sLower)
    (hUpperScale :
      leibnizPiUpper k*(m:ℚ)^2*t≤(2:ℚ)^sUpper) :
    RationalExpNegCertificate (Real.pi*(m:ℝ)^2*(t:ℝ)) where
  argument := gaussianExponentRationalBracket m t ht k
  lowerScale := sLower
  upperScale := sUpper
  lowerScale_ok := hLowerScale
  upperScale_ok := hUpperScale

theorem GAUSSIAN_TERM_CERTIFICATE_SOUND
    (m : ℕ) (t : ℚ) (ht : 0≤t) (k : ℕ)
    (sLower sUpper : ℕ)
    (hLowerScale :
      leibnizPiLower k*(m:ℚ)^2*t≤(2:ℚ)^sLower)
    (hUpperScale :
      leibnizPiUpper k*(m:ℚ)^2*t≤(2:ℚ)^sUpper) :
    ((gaussianTermCertificate m t ht k sLower sUpper
      hLowerScale hUpperScale).lower:ℝ)≤
        Real.exp (-Real.pi*(m:ℝ)^2*(t:ℝ)) ∧
      Real.exp (-Real.pi*(m:ℝ)^2*(t:ℝ))≤
        ((gaussianTermCertificate m t ht k sLower sUpper
          hLowerScale hUpperScale).upper:ℝ) :=
  (gaussianTermCertificate m t ht k sLower sUpper
    hLowerScale hUpperScale).sound

end MasterPackage.WeilThetaGaussianPiRationalV59

#print axioms MasterPackage.WeilThetaGaussianPiRationalV59.RATIONAL_PI_BRACKET
#print axioms MasterPackage.WeilThetaGaussianPiRationalV59.leibnizPi_width_bound
#print axioms MasterPackage.WeilThetaGaussianPiRationalV59.gaussianExponentRationalBracket
#print axioms MasterPackage.WeilThetaGaussianPiRationalV59.GAUSSIAN_TERM_CERTIFICATE_SOUND
