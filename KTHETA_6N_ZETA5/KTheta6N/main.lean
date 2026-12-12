import KTheta6N.Spine.Classes
import KTheta6N.Spine.CheckedMiddle
import KTheta6N.Spine.Partition
import KTheta6N.Spine.RealBound
import KTheta6N.Spine.Sharp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
The target is irrationality of the actual zeta value from the fixed
6n determinant. Two unproved inputs are explicit theorem arguments.
The middle-prime contribution uses the concrete rational windows.
-/
open KTheta Filter Topology
namespace KTheta6N

/-- The signed multiplier is the original one at every index. -/
theorem normalized_bound (hcap : RealEstimate.ElementaryCap) :
    RateUpper (fun n => Real.log (signedValue n)) (-(17881/15000 : ℝ)) :=
  signedRate MiddleCell.concreteMiddle (rawRate_of_elementary_cap hcap)

/-- Keep the signed integer polynomial identity in the same conclusion
as the upper and lower inequalities. -/
theorem certificate (hval : GroupValuations) (hcap : RealEstimate.ElementaryCap) :
    ∀ᶠ n : ℕ in atTop, Lift n (Q n) ∧ (Q n).natDegree ≤ 6*n ∧
      0 < (Q n).eval₂ (Int.castRingHom ℝ) xi ∧
      (Q n).eval₂ (Int.castRingHom ℝ) xi < Real.exp (-((n : ℝ)^2)) :=
  (Q_lift (high_of_valuations hval)).and
    (fixed_estimate (high_of_valuations hval) MiddleCell.concreteMiddle
      (rawRate_of_elementary_cap hcap))

/-- The actual logarithmic rate for the evaluated integer polynomials. -/
theorem polynomial_rate (hval : GroupValuations) (hcap : RealEstimate.ElementaryCap) :
    RateUpper (fun n => Real.log ((Q n).eval₂ (Int.castRingHom ℝ) xi))
      (-(17881/15000 : ℝ)) := by
  intro ε hε
  filter_upwards [Q_lift (high_of_valuations hval), normalized_bound hcap ε hε]
    with n hn hb
  rw [(degree_eval_of_lift hn).2]
  exact hb

/-- Full limit for the normalized values on the same polynomial sequence. -/
theorem kTheta_limit (hval : GroupValuations) (hcap : RealEstimate.ElementaryCap) :
    Tendsto (fun n : ℕ =>
      ((Q n).eval₂ (Int.castRingHom ℝ) xi) ^ (1 / (6 * (n : ℝ)))) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ)/6))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 6))
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [certificate hval hcap] with n hn
    exact Real.rpow_nonneg hn.2.2.1.le _
  · filter_upwards [certificate hval hcap, eventually_gt_atTop (0 : ℕ)] with n h hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hl := (Real.log_lt_iff_lt_exp h.2.2.1).mpr h.2.2.2
    rw [Real.rpow_def_of_pos h.2.2.1, Real.exp_le_exp]
    calc
      _ ≤ -((n : ℝ)^2) * (1 / (6 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hl.le (by positivity)
      _ = -((n : ℝ)/6) := by field_simp <;> ring

/-- Conditional bridge. The unconditional target has neither binder. -/
theorem irrational_of_fixed_family (hval : GroupValuations)
    (hcap : RealEstimate.ElementaryCap) :
    Irrational (riemannZeta (5 : ℂ)).re := by
  apply irrational_of_small_integer_polynomials Q
  filter_upwards [certificate hval hcap] with n hn
  exact hn.2

/-- Alternative interface for comparison with the archived partition. -/
theorem irrational_of_partition (hval : GroupValuations)
    (P : ProfilePartition) (hdata : P.Matches) (hcap : RealEstimate.ElementaryCap) :
    Irrational (riemannZeta (5 : ℂ)).re :=
  irrational_of_three_bounds (high_of_valuations hval) (P.middleRate hdata)
    (rawRate_of_elementary_cap hcap)

end KTheta6N

#print axioms KTheta6N.classCounts
#print axioms KTheta6N.integerLift_iff_highAt
#print axioms KTheta6N.rawPositive
#print axioms KTheta6N.MiddleCell.concreteMiddle
#print axioms KTheta6N.normalized_bound
#print axioms KTheta6N.certificate
#print axioms KTheta6N.polynomial_rate
#print axioms KTheta6N.kTheta_limit
#print axioms KTheta6N.irrational_of_fixed_family
