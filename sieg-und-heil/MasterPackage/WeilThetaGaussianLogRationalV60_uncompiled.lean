import MasterPackage.WeilThetaGaussianPiRationalV59_uncompiled
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section

namespace MasterPackage.WeilThetaGaussianLogRationalV60

/-!
SOURCE ONLY — UNCOMPILED.

A rational interval generator for log(t)/2 when t>=1 is rational.

Set z=(t-1)/(t+1), so 0<=z<1 and (1+z)/(1-z)=t. The native
Mathlib logarithm expansion gives

  S_N(z) <= (1/2)*log(t)
  |(1/2)*log(t)-S_N(z)| <= z^(2N+1)/(1-z^2),

where S_N(z)=sum_{j<N} z^(2j+1)/(2j+1).

Both endpoints are rational for rational t. This supplies rigorous
rational lower/upper endpoints for the logarithmic moment weights
(log(t)/2)^k/k!, with no floating-point evaluation.

Together, V58 (dyadic rational exp), V59 (Leibniz rational pi),
and this module cover the transcendental scalar functions appearing
in each finite Gaussian moment node, provided the time node t itself
is rational. The next layer will combine these scalar intervals by
positive rational interval arithmetic into V57 node certificates.
-/

/-- Rational coordinate z=(t-1)/(t+1) for the atanh logarithm expansion. -/
def logHalfCoordinate (t : ℚ) : ℚ :=
  (t-1)/(t+1)

/-- Rational partial sum for log(t)/2. -/
def logHalfPartial (t : ℚ) (N : ℕ) : ℚ :=
  ∑ i ∈ Finset.range N,
    (logHalfCoordinate t)^(2*i+1)/(2*i+1)

/-- Explicit rational remainder radius for log(t)/2. -/
def logHalfTailRadius (t : ℚ) (N : ℕ) : ℚ :=
  (logHalfCoordinate t)^(2*N+1)/
    (1-(logHalfCoordinate t)^2)

/-- Upper endpoint is the partial sum plus its certified positive tail. -/
def logHalfUpper (t : ℚ) (N : ℕ) : ℚ :=
  logHalfPartial t N+logHalfTailRadius t N

theorem logHalfCoordinate_nonneg
    (t : ℚ) (ht : 1≤t) :
    0≤logHalfCoordinate t := by
  unfold logHalfCoordinate
  apply div_nonneg
  · linarith
  · positivity

theorem logHalfCoordinate_lt_one
    (t : ℚ) (ht : 1≤t) :
    logHalfCoordinate t<1 := by
  unfold logHalfCoordinate
  apply (div_lt_one (by positivity : 0<t+1)).2
  linarith

theorem logHalfCoordinate_sq_lt_one
    (t : ℚ) (ht : 1≤t) :
    (logHalfCoordinate t)^2<1 := by
  have h0 := logHalfCoordinate_nonneg t ht
  have h1 := logHalfCoordinate_lt_one t ht
  nlinarith [sq_nonneg (logHalfCoordinate t)]

theorem logHalfTailRadius_nonneg
    (t : ℚ) (ht : 1≤t) (N : ℕ) :
    0≤logHalfTailRadius t N := by
  unfold logHalfTailRadius
  apply div_nonneg
  · exact pow_nonneg (logHalfCoordinate_nonneg t ht) _
  · have h := logHalfCoordinate_sq_lt_one t ht
    positivity

/-- Rational-series representation after casting to the real numbers. -/
theorem logHalfPartial_cast
    (t : ℚ) (N : ℕ) :
    ((logHalfPartial t N:ℚ):ℝ) =
      ∑ i ∈ Finset.range N,
        (((logHalfCoordinate t:ℚ):ℝ)^(2*i+1)/(2*i+1)) := by
  simp [logHalfPartial]

theorem logHalfTailRadius_cast
    (t : ℚ) (N : ℕ) :
    ((logHalfTailRadius t N:ℚ):ℝ) =
      (((logHalfCoordinate t:ℚ):ℝ)^(2*N+1)/
        (1-((logHalfCoordinate t:ℚ):ℝ)^2)) := by
  simp [logHalfTailRadius]

/-- Main rational enclosure for the logarithmic moment argument. -/
theorem LOG_HALF_RATIONAL_ENCLOSURE
    (t : ℚ) (ht : 1≤t) (N : ℕ) :
    (logHalfPartial t N:ℝ)≤Real.log (t:ℝ)/2 ∧
      Real.log (t:ℝ)/2≤(logHalfUpper t N:ℝ) := by
  let z : ℝ := (logHalfCoordinate t:ℝ)
  have hz0 : 0≤z := by
    exact_mod_cast logHalfCoordinate_nonneg t ht
  have hz1 : z<1 := by
    exact_mod_cast logHalfCoordinate_lt_one t ht
  have habs : |z|<1 := by
    rw [abs_of_nonneg hz0]
    exact hz1
  have hfrac : (1+z)/(1-z)=(t:ℝ) := by
    dsimp [z,logHalfCoordinate]
    have ht1 : (t:ℝ)+1≠0 := by positivity
    have hden : 1-((t:ℝ)-1)/((t:ℝ)+1)=2/((t:ℝ)+1) := by
      field_simp [ht1]
      ring
    rw [hden]
    field_simp [ht1]
    <;> ring
  have hseries : (logHalfPartial t N:ℝ)=
      ∑ i ∈ Finset.range N, z^(2*i+1)/(2*i+1) := by
    rw [logHalfPartial_cast]
    simp [z]
  have htail : (logHalfTailRadius t N:ℝ)=
      z^(2*N+1)/(1-z^2) := by
    rw [logHalfTailRadius_cast]
    simp [z]
  have hlow := Real.sum_range_le_log_div hz0 hz1 N
  have herr := Real.sum_range_sub_log_div_le habs N
  have herr' :
      |1/2*Real.log ((1+z)/(1-z))-
        ∑ i ∈ Finset.range N, z^(2*i+1)/(2*i+1)|≤
          z^(2*N+1)/(1-z^2) := by
    simpa [abs_of_nonneg hz0] using herr
  have hlow' : (logHalfPartial t N:ℝ)≤Real.log (t:ℝ)/2 := by
    rw [hseries]
    calc
      _ ≤ 1/2*Real.log ((1+z)/(1-z)) := hlow
      _ = Real.log (t:ℝ)/2 := by rw [hfrac]; ring
  have hupper' :
      Real.log (t:ℝ)/2≤
        (∑ i ∈ Finset.range N, z^(2*i+1)/(2*i+1))+
          z^(2*N+1)/(1-z^2) := by
    have h := (abs_le.mp herr').2
    rw [hfrac] at h
    linarith
  constructor
  · exact hlow'
  · rw [logHalfUpper,← hseries,← htail]
    exact hupper'

theorem LOG_HALF_UPPER_NONNEG
    (t : ℚ) (ht : 1≤t) (N : ℕ) :
    0≤logHalfUpper t N := by
  unfold logHalfUpper logHalfPartial logHalfTailRadius
  have hz := logHalfCoordinate_nonneg t ht
  have hz2 := logHalfCoordinate_sq_lt_one t ht
  apply add_nonneg
  · exact Finset.sum_nonneg fun i hi => by positivity
  · apply div_nonneg
    · positivity
    · linarith

/-- Rational enclosure for the k-th positive logarithmic moment weight. -/
def momentWeightLower (t : ℚ) (N k : ℕ) : ℚ :=
  (logHalfPartial t N)^k/(k.factorial:ℚ)

/-- Rational upper enclosure for the k-th positive logarithmic moment weight. -/
def momentWeightUpper (t : ℚ) (N k : ℕ) : ℚ :=
  (logHalfUpper t N)^k/(k.factorial:ℚ)

theorem MOMENT_WEIGHT_RATIONAL_ENCLOSURE
    (t : ℚ) (ht : 1≤t) (N k : ℕ) :
    0≤momentWeightLower t N k ∧
      (momentWeightLower t N k:ℝ)≤
        ((Real.log (t:ℝ)/2)^k/(k.factorial:ℝ)) ∧
      ((Real.log (t:ℝ)/2)^k/(k.factorial:ℝ))≤
        (momentWeightUpper t N k:ℚ) := by
  have hlog := LOG_HALF_RATIONAL_ENCLOSURE t ht N
  have hlowNonneg : 0≤logHalfPartial t N := by
    unfold logHalfPartial
    exact Finset.sum_nonneg fun i _hi => by
      exact div_nonneg
        (pow_nonneg (logHalfCoordinate_nonneg t ht) _)
        (by positivity)
  have hupperNonneg := LOG_HALF_UPPER_NONNEG t ht N
  have hlowNonnegReal : 0≤(logHalfPartial t N:ℝ) := by exact_mod_cast hlowNonneg
  have hupperNonnegReal : 0≤(logHalfUpper t N:ℝ) := by exact_mod_cast hupperNonneg
  have hactualNonneg : 0≤Real.log (t:ℝ)/2 :=
    le_trans hlowNonnegReal hlog.1
  have hfac : 0<(k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hpowLow := pow_le_pow_left₀ hlowNonnegReal hlog.1 k
  have hpowHigh := pow_le_pow_left₀ hactualNonneg hlog.2 k
  have hcastLow : ((momentWeightLower t N k:ℚ):ℝ)=
      (logHalfPartial t N:ℝ)^k/(k.factorial:ℝ) := by simp [momentWeightLower]
  have hcastHigh : ((momentWeightUpper t N k:ℚ):ℝ)=
      (logHalfUpper t N:ℝ)^k/(k.factorial:ℝ) := by simp [momentWeightUpper]
  constructor
  · unfold momentWeightLower
    exact div_nonneg (pow_nonneg hlowNonneg (k)) (by positivity)
  constructor
  · rw [hcastLow]
    exact div_le_div_of_nonneg_right hpowLow hfac.le
  · rw [hcastHigh]
    exact div_le_div_of_nonneg_right hpowHigh hfac.le

end MasterPackage.WeilThetaGaussianLogRationalV60

#print axioms MasterPackage.WeilThetaGaussianLogRationalV60.LOG_HALF_RATIONAL_ENCLOSURE
#print axioms MasterPackage.WeilThetaGaussianLogRationalV60.MOMENT_WEIGHT_RATIONAL_ENCLOSURE
