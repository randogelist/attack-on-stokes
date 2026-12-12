import KTheta6N.Spine.Finite
import KTheta6N.Spine.Bands
import KTheta6N.Spine.P9Comparison
import KTheta6N.Spine.N3HighAssembly

/-!
The degree, the evaluated real number and the logarithmic estimate refer
to one and the same integer lift of the signed multiplier. The three
arguments of fixed_estimate are mathematical obligations.
-/

open Filter KTheta Polynomial
open scoped BigOperators
namespace KTheta6N
noncomputable section

def signedValue (n : ℕ) : ℝ :=
  (Normalization.Profile.multiplier n : ℝ) * rawValue n

theorem signedValue_pos (n : ℕ) : 0 < signedValue n := by
  unfold signedValue
  exact mul_pos (Rat.cast_pos.mpr (multiplier_positive n)) (Positive.rawValue_pos n)

theorem signedValue_log (n : ℕ) :
    Real.log (signedValue n) = Real.log (rawValue n) - CustomPrimeSum.total n := by
  have hm : 0 < (Normalization.Profile.multiplier n : ℝ) :=
    Rat.cast_pos.mpr (multiplier_positive n)
  unfold signedValue
  rw [Real.log_mul hm.ne' (Positive.rawValue_pos n).ne', multiplier_log,
    sub_eq_add_neg, add_comm] <;> rfl

theorem highRate : RateLower CustomPrimeSum.high (-(145/4 : ℝ)) :=
  Phase2.Rates.high_rate_of_profile_comparison 1 (by norm_num)
    Phase9.Comparison.highProfileComparison_one

theorem sharp_gap :
    -(24689/625 : ℝ) + 1/3 + 1727/1000 + 145/4 = -(17881/15000 : ℝ) := by
  norm_num

/-- The epsilon formulation retains the exact quadratic coefficient. -/
theorem signedRate
    (hm : RateLower CustomPrimeSum.middle (-(1727/1000 : ℝ)))
    (ha : RateUpper (fun n => Real.log (rawValue n)) (-(24689/625 : ℝ))) :
    RateUpper (fun n => Real.log (signedValue n)) (-(17881/15000 : ℝ)) := by
  intro ε hε
  have he : 0 < ε/4 := by positivity
  filter_upwards [CustomChain.NextPrime.smallBandRate (ε/4) he, hm (ε/4) he,
    highRate (ε/4) he, ha (ε/4) he] with n hs hm' hh ha'
  rw [signedValue_log, CustomPrimeSum.total_eq_bands]
  linear_combination ha' + hs + hm' + hh

theorem signedSmall
    (hm : RateLower CustomPrimeSum.middle (-(1727/1000 : ℝ)))
    (ha : RateUpper (fun n => Real.log (rawValue n)) (-(24689/625 : ℝ))) :
    ∀ᶠ n : ℕ in atTop, signedValue n < Real.exp (-((n : ℝ)^2)) := by
  filter_upwards [signedRate hm ha (1/10) (by norm_num), eventually_gt_atTop (0 : ℕ)]
    with n hb hn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmargin : -(17881/15000 : ℝ) + 1/10 < -1 := by norm_num
  have hlt := hb.trans_lt (mul_lt_mul_of_pos_right hmargin (sq_pos_of_pos hnR))
  apply (Real.log_lt_iff_lt_exp (signedValue_pos n)).mp
  simpa only [neg_one_mul] using hlt

def Lift (n : ℕ) (Q : Polynomial ℤ) : Prop :=
  Q.map (Int.castRingHom ℚ) = C (Normalization.Profile.multiplier n) * Family.F n

/-- Values at the finitely many indices where integrality is unavailable
are assigned zero. They play no role in the eventual estimates. -/
def Q (n : ℕ) : Polynomial ℤ := by
  classical
  exact if h : IntegerLiftAt n then Classical.choose h else 0

theorem Q_lift (hh : CustomChain.HighCoefficients) :
    ∀ᶠ n : ℕ in atTop, Lift n (Q n) := by
  classical
  filter_upwards [integerLift_iff_highCoefficients.mpr hh] with n hn
  unfold Q
  rw [dif_pos hn]
  exact Classical.choose_spec hn

theorem degree_eval_of_lift {n : ℕ} {q : Polynomial ℤ} (h : Lift n q) :
    q.natDegree ≤ 6*n ∧ q.eval₂ (Int.castRingHom ℝ) xi = signedValue n := by
  have heq : Int.castRingHom ℚ = algebraMap ℤ ℚ := Subsingleton.elim _ _
  unfold Lift at h
  rw [heq] at h
  refine ⟨Normalizer.natDegree_of_lift n (Normalization.Profile.multiplier n) q h, ?_⟩
  have he := Normalizer.eval_of_lift n (Normalization.Profile.multiplier n) q h
  rw [aeval_def] at he
  rw [show Int.castRingHom ℝ = algebraMap ℤ ℝ from Subsingleton.elim _ _]
  exact he

theorem fixed_estimate
    (hh : CustomChain.HighCoefficients)
    (hm : RateLower CustomPrimeSum.middle (-(1727/1000 : ℝ)))
    (ha : RateUpper (fun n => Real.log (rawValue n)) (-(24689/625 : ℝ))) :
    ∀ᶠ n : ℕ in atTop, (Q n).natDegree ≤ 6*n ∧
      0 < (Q n).eval₂ (Int.castRingHom ℝ) xi ∧
      (Q n).eval₂ (Int.castRingHom ℝ) xi < Real.exp (-((n : ℝ)^2)) := by
  filter_upwards [Q_lift hh, signedSmall hm ha] with n h hn
  obtain ⟨hd, he⟩ := degree_eval_of_lift h
  rw [he]
  exact ⟨hd, signedValue_pos n, hn⟩

theorem irrational_of_three_bounds
    (hh : CustomChain.HighCoefficients)
    (hm : RateLower CustomPrimeSum.middle (-(1727/1000 : ℝ)))
    (ha : RateUpper (fun n => Real.log (rawValue n)) (-(24689/625 : ℝ))) :
    Irrational (riemannZeta (5 : ℂ)).re :=
  irrational_of_small_integer_polynomials Q (fixed_estimate hh hm ha)

end
end KTheta6N
