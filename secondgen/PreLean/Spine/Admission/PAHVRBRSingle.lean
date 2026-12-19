import PreLean.Spine.Admission.PAHVRBRGrowing
import PreLean.Spine.Admission.PAHVRBRDecode

/-!
# A single centered reading on a relation

The polynomial accuracy and diagonal error arguments are adapted from
`DAI/PAHVRPNT_TaylorBridge.lean`. At index N the finite value error absorbs
the cost of rescaling the product rule. The resulting expansion gives
coefficient estimates and gradient recovery from this one sequence.
-/

noncomputable section

namespace Secondgen.Admission

open Filter MvPolynomial
open scoped Topology

/-- Polynomial evaluation preserves the base-four accuracy of the input. -/
theorem brFourEval (p : Poly) :
    Tendsto (fun n : ℕ => (4 : ℂ) ^ n * (aeval (ahvrExplicitInput n) p - evalP p))
      atTop (𝓝 0) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [evalP, aeval_C, sub_self, mul_zero]
    exact tendsto_const_nhds
  | add p q hp hq =>
    have h := hp.add hq
    rw [add_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp only [map_add]
    ring
  | mul_X p i hp =>
    have hx : Tendsto (fun n => ahvrExplicitInput n i) atTop (𝓝 (zetaJet i)) := by
      simpa only [evalP, aeval_X] using brRead_eval_limit (X i)
    have hi : Tendsto (fun n : ℕ => (4 : ℂ) ^ n * (ahvrExplicitInput n i - zetaJet i))
        atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa only [norm_mul, norm_pow, Complex.norm_ofNat] using ahvrExplicitInput_four_accuracy i
    have h := (hp.mul hx).add (hi.const_mul (evalP p))
    rw [zero_mul, mul_zero, add_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp only [evalP, map_mul, aeval_X]
    ring

/-- The multiplier index and both finite cutoffs use the same stage. -/
def brSingle (p : Poly) (N : ℕ) : ℂ :=
  brRead (brCentered N * p) N / (4 / 9 : ℂ) ^ N

/-- The value term has an extra geometric factor (5/4) / (4 · 4/9) = 45/64. -/
private theorem brSingle_value_error (p : Poly) (hp : Relation p) :
    Tendsto (fun N => aeval (ahvrExplicitInput N) p * brRead (brCentered N) N /
      (4 / 9 : ℂ) ^ N) atTop (𝓝 0) := by
  have hv := brFourEval p
  simp only [(relation_iff_eval_eq_zero p).mp hp, sub_zero] at hv
  have hc : Tendsto (fun N => brRead (brCentered N) N / (5 / 4 : ℂ) ^ N)
      atTop (𝓝 (Real.log 2 : ℂ)) := by
    simpa only [id_eq, map_one, mul_one] using
      brRead_diagonal_limit 1 id (Eventually.of_forall fun _ => le_rfl)
  have hg := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (by norm_num [norm_div, Complex.norm_ofNat] : ‖(45 / 64 : ℂ)‖ < 1)
  have ht := (hv.mul hc).mul hg
  rw [zero_mul, zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards with N
  have h4 : (4 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
  have h5 : (5 / 4 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
  have hpow : (45 / 64 : ℂ) ^ N =
      (5 / 4 : ℂ) ^ N / ((4 : ℂ) ^ N * (4 / 9 : ℂ) ^ N) := by
    rw [← mul_pow, ← div_pow]
    norm_num
  rw [hpow, ← mul_div_assoc, mul_assoc ((4 : ℂ) ^ N * _), div_mul_cancel₀ _ h5,
    mul_assoc, mul_div_mul_left _ _ h4]

theorem brSingle_error (p : Poly) (hp : Relation p) :
    Tendsto (fun N => brSingle p N - (8 / 27 : ℂ) * brExact p N) atTop (𝓝 0) := by
  have hj := (brDifferenceJet_limit id (Eventually.of_forall fun _ => le_rfl)).mul
    (brRead_div_five_four p)
  have he : Tendsto (fun N => brRead p N - brExact p N) atTop (𝓝 0) :=
    ahvrFiniteBinomial_error ahvrExplicitInput_accuracy p.vars p
  have ht := (hj.add (brSingle_value_error p hp)).add (he.const_mul (8 / 27 : ℂ))
  simp only [id_eq, zero_mul, mul_zero, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards with N
  have hm : brRead (brCentered N * p) N =
      aeval (ahvrExplicitInput N) (brCentered N) * brRead p N +
      aeval (ahvrExplicitInput N) p * brRead (brCentered N) N :=
    ahvrFiniteBinomial_mul_vars _ _ _ _
  have hcancel (b c : ℂ) : (5 / 4 : ℂ) ^ N * b * (c / (5 / 4 : ℂ) ^ N) = b * c := by
    rw [mul_comm _ b, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero N (by norm_num))]
  rw [hcancel, brSingle, hm]
  ring

theorem brSingle_sub_difference (p : Poly) (hp : Relation p) (k l : ℕ → ℕ)
    (hk : ∀ᶠ N in atTop, N ≤ k N) (hl : ∀ᶠ N in atTop, k N < l N) :
    Tendsto (fun N => brSingle p N - brDifference p k l N) atTop (𝓝 0) := by
  have ht := (brSingle_error p hp).sub (brDifference_relation_error p k l hk hl hp)
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards with N
  ring

theorem brSingle_tail_limit (p : Poly) (hp : Relation p) (M : ℕ) :
    Tendsto (fun N => (brSingle p N - (8 / 27 : ℂ) * brPrefix p M N) / brBase M ^ N)
      atTop (𝓝 ((8 / 27 : ℂ) * mangoldtBeta p.vars p M)) :=
  brTail_limit_of_error (brSingle p) p (brSingle_error p hp) M

theorem brSingle_asymptotics (p : Poly) (hp : Relation p)
    (hg : ∃ i ∈ p.vars, gradient p i ≠ 0) :
    ∃ m, BRLeadingAsymptotics p (brSingle p) m :=
  brLeading_of_error p (brSingle p) hg (brSingle_error p hp)

/-- The estimator uses the readings alone, without the exact prefix. -/
theorem brSingle_estimate_limit (p : Poly) (hp : Relation p) (m : ℕ) :
    Tendsto (brEstimate (brSingle p) m) atTop (𝓝 (mangoldtBeta p.vars p m)) :=
  brEstimate_of_tail p (brSingle p) m (brSingle_tail_limit p hp m)

theorem brSingle_decode_limit (I : Finset Index) {a : ℕ} (ha : Nat.Prime a) (b : ℕ)
    (p : Poly) (hI : p.vars ⊆ I) (hp : Relation p) :
    Tendsto (brDecode I ha b (brSingle p)) atTop (𝓝 (ahvrGradient I p)) :=
  brDecode_of_estimates I ha b p hI (brSingle p) fun j =>
    brSingle_estimate_limit p hp (powerAtomIndex a b j.val)

theorem brSingle_sublinear_shifts (p : Poly) (hp : Relation p)
    (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (hs : Tendsto (fun N => (d N : ℝ) / (N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N => Real.log (1 + ‖brShift (d N) (brSingle p) N‖) / (N : ℝ))
      atTop (𝓝 0) :=
  brShift_subexponential_of_expansion p (brSingle p) (brSingle_tail_limit p hp) d hd hs

theorem brSingle_sqrt_shifts (p : Poly) (hp : Relation p) :
    Tendsto (fun N => Real.log (1 + ‖brShift (Nat.sqrt N) (brSingle p) N‖) / (N : ℝ))
      atTop (𝓝 0) :=
  brSingle_sublinear_shifts p hp Nat.sqrt brSqrt_sublinear.1 brSqrt_sublinear.2

end Secondgen.Admission
