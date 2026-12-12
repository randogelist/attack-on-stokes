import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.PrimePerturbation

/-!
# Rational polynomial phases on the factorial progressions

Once D divides (j + 1)!, every prime in the window satisfies T(p) ≡ T(1)
modulo D. All characters are then constant on the window, independently
of the choice of weights. The normalization is valid at positive mass.
-/

noncomputable section
open Filter
open scoped BigOperators Topology

namespace BKQ

theorem rational_phase_translate (l q : ℤ) (x : ℝ) :
    phaseChar l (x + (q : ℝ)) = phaseChar l x := by
  calc
    phaseChar l (x + (q : ℝ)) =
        phaseChar l x * Complex.exp (((l * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      unfold phaseChar
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    _ = phaseChar l x := by rw [Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem rational_phase_value (T : Polynomial ℤ) (l : ℤ) {D p : ℕ}
    (hd : 0 < D) (hp : 1 ≤ p) (hdiv : D ∣ p - 1) :
    phaseChar l (((T.eval (p : ℤ) : ℤ) : ℝ) / (D : ℝ)) =
      phaseChar l (((T.eval 1 : ℤ) : ℝ) / (D : ℝ)) := by
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hint : (D : ℤ) ∣ (p : ℤ) - 1 := by
    have h : (D : ℤ) ∣ ((p - 1 : ℕ) : ℤ) := by exact_mod_cast hdiv
    rwa [Nat.cast_sub hp, Nat.cast_one] at h
  obtain ⟨q, hq⟩ := hint.trans (Polynomial.sub_dvd_eval_sub (p : ℤ) 1 T)
  have he : ((T.eval (p : ℤ) : ℤ) : ℝ) - ((T.eval 1 : ℤ) : ℝ) = (D : ℝ) * (q : ℝ) := by
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using
      congrArg (fun a : ℤ => (a : ℝ)) hq
  have hx : ((T.eval (p : ℤ) : ℤ) : ℝ) / (D : ℝ) =
      ((T.eval 1 : ℤ) : ℝ) / (D : ℝ) + (q : ℝ) := by
    apply (div_eq_iff hD).mpr
    rw [add_mul, div_mul_cancel₀ _ hD, mul_comm (q : ℝ)]
    linarith
  rw [hx, rational_phase_translate]

/-- Every cutoff with positive mass has exactly the same moment once
the progression modulus absorbs the denominator. -/
theorem rational_moment_eq (k j X : ℕ) (T : Polynomial ℤ) (D : ℕ)
    (hd : 0 < D) (hj : D ∣ (j + 1).factorial) (l : ℤ) (hm : 0 < pairMass k j X) :
    normalizedMoment k j X l (fun p => ((T.eval (p : ℤ) : ℤ) : ℝ) / (D : ℝ)) =
      phaseChar l (((T.eval 1 : ℤ) : ℝ) / (D : ℝ)) := by
  have hne : (pairMass k j X : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold normalizedMoment
  apply (div_eq_iff hne).mpr
  rw [mul_comm (phaseChar l _), pairMass, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  unfold primeWindow at hp
  obtain ⟨_, hprime, hcong⟩ := Finset.mem_filter.mp hp
  rw [rational_phase_value T l hd hprime.one_le (hj.trans hcong)]

/-- The threshold in j is uniform over all integer frequencies. The
limiting character is the value at the residue class 1. -/
theorem rational_moment (k : ℕ) (T : Polynomial ℤ) (D : ℕ) (hd : 0 < D) :
    ∀ᶠ j in atTop, ∀ l : ℤ, ∃ z : ℂ, ‖z‖ = 1 ∧
      Tendsto (fun X => normalizedMoment k j X l
        (fun p => ((T.eval (p : ℤ) : ℤ) : ℝ) / (D : ℝ))) atTop (𝓝 z) := by
  filter_upwards [eventually_ge_atTop D] with j hj
  have hfac : D ∣ (j + 1).factorial := Nat.dvd_factorial hd (by omega)
  intro l
  let z := phaseChar l (((T.eval 1 : ℤ) : ℝ) / (D : ℝ))
  refine ⟨z, ?_, ?_⟩
  · unfold z phaseChar
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  · have hconst : Tendsto (fun _ : ℕ => z) atTop (𝓝 z) := tendsto_const_nhds
    apply hconst.congr'
    filter_upwards [pairMass_eventually_pos k j] with X hm
    exact (rational_moment_eq k j X T D hd hfac l hm).symm

end BKQ
end
