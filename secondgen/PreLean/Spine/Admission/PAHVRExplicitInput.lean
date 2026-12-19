import PreLean.Spine.Admission.PAHVRFiniteInput

/-!
# A fixed Dirichlet cutoff for every odd-zeta jet

Lowering the exponent from 2k + 3 to 2k + 2 leaves an absolutely convergent
series. Its tail bounds the error multiplied by the number of terms.
-/

noncomputable section

namespace Secondgen.Admission

open Filter Secondgen.Foundations.A4
open scoped Topology

def ahvrExplicitInput (n : ℕ) (i : Index) : ℂ :=
  ahvrJetPartial (4 ^ n) i

private def jetTerm (i : Index) (m : ℕ) : ℂ :=
  ((GP.weight m * GP.feature i.1 i.2 m : ℝ) : ℂ)

private theorem jetTerm_weighted_summable (i : Index) :
    Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * ‖jetTerm i m‖) := by
  have hs : 1 < ((2 * i.1 + 2 : ℕ) : ℂ).re := by
    rw [Complex.natCast_re]
    exact_mod_cast (show 1 < 2 * i.1 + 2 by omega)
  have h := (zeta_log_summable i.2 hs).LSeriesHasSum
  unfold LSeriesHasSum at h
  rw [← hasSum_nat_add_iff' 1] at h
  have hm : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℂ) * jetTerm i m) := by
    refine (h.mul_left ((-1 : ℂ) ^ i.2)).summable.congr ?_
    intro m
    have hn : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have he := shifted_term i.1 i.2 0 m
    rw [pow_zero, mul_one] at he
    rw [jetTerm, he, LSeries.term_of_ne_zero (Nat.succ_ne_zero m),
      LSeries.term_of_ne_zero (Nat.succ_ne_zero m), Complex.cpow_natCast,
      Complex.cpow_natCast, show 2 * (i.1 + 0) + 3 = 2 * i.1 + 2 + 1 by omega,
      pow_succ _ (2 * i.1 + 2), ← div_div, Nat.succ_eq_add_one m,
      mul_left_comm ((m + 1 : ℕ) : ℂ), mul_div_cancel₀ _ hn]
  simpa only [norm_mul, norm_natCast] using (summable_norm_iff.mpr hm)

/-- The truncation error is little-o of the reciprocal of the cutoff. -/
theorem ahvrJetPartial_weighted_error (i : Index) :
    Tendsto (fun N : ℕ => (N : ℝ) * ‖ahvrJetPartial N i - zetaJet i‖) atTop (𝓝 0) := by
  let b (m : ℕ) := ((m + 1 : ℕ) : ℝ) * ‖jetTerm i m‖
  have hb : Summable b := jetTerm_weighted_summable i
  have hs : HasSum (jetTerm i) (zetaJet i) := by
    have h := shiftedJet_hasSum 0 i
    simp only [pow_zero, mul_one, shiftedJet, Nat.add_zero] at h
    exact h
  refine squeeze_zero (fun N => by positivity) ?_ (tendsto_sum_nat_add b)
  intro N
  rw [norm_sub_rev, ← norm_natCast (α := ℂ) N, ← norm_mul]
  have ht := ((hasSum_nat_add_iff' N).mpr hs).mul_left (N : ℂ)
  refine ht.norm_le_of_bounded ((summable_nat_add_iff N).mpr hb).hasSum ?_
  intro m
  rw [norm_mul, norm_natCast]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : N ≤ m + N + 1))
    (norm_nonneg _)

theorem ahvrExplicitInput_four_accuracy (i : Index) :
    Tendsto (fun n : ℕ => (4 : ℝ) ^ n * ‖ahvrExplicitInput n i - zetaJet i‖) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Nat.cast_pow, Nat.cast_ofNat, ahvrExplicitInput] using
    (ahvrJetPartial_weighted_error i).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (4 : ℕ)))

theorem ahvrExplicitInput_accuracy (i : Index) :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ n * ‖ahvrExplicitInput n i - zetaJet i‖) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => by positivity) ?_ (ahvrExplicitInput_four_accuracy i)
  intro n
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
    (norm_nonneg _)

end Secondgen.Admission
