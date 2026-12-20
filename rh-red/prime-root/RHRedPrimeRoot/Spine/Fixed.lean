import RHRedPrimeRoot.Spine.Principal
import RHRedPrimeRoot.Spine.Convolution

/-! Character orthogonality at the fixed level. The residue 1 is the only
one needed by the root window. We keep the harmonic weights. -/

namespace RHRedPrimeRoot
open ArithmeticFunction Finset DirichletCharacter

private noncomputable def htwist {Q : ℕ} (χ : DirichletCharacter ℂ Q) (N : ℕ) : ℂ :=
  ∑ d ∈ Icc 1 N, χ (d : ZMod Q) * (Λ d : ℂ) / (d : ℂ)

private theorem principal_htwist (Q : ℕ) [NeZero Q] (N : ℕ) :
    htwist (1 : DirichletCharacter ℂ Q) N =
      ((∑ d ∈ Icc 1 N, if d.Coprime Q then Λ d / (d : ℝ) else 0 : ℝ) : ℂ) := by
  rw [htwist, Complex.ofReal_sum]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d.Coprime Q
  · have hu := (ZMod.isUnit_iff_coprime d Q).mpr hd
    rw [if_pos hd, MulChar.one_apply hu, one_mul, Complex.ofReal_div, Complex.ofReal_natCast]
  · have hu : ¬ IsUnit (d : ZMod Q) := mt (ZMod.isUnit_iff_coprime d Q).mp hd
    rw [if_neg hd, MulChar.map_nonunit _ hu, zero_mul, zero_div, Complex.ofReal_zero]

private theorem sum_htwist (Q : ℕ) [NeZero Q] (hQ : 1 < Q) (N : ℕ) :
    ∑ χ : DirichletCharacter ℂ Q, htwist χ N =
      ((∑ d ∈ Icc 1 N, if d % Q = 1 then (Q.totient : ℝ) * Λ d / (d : ℝ)
        else 0 : ℝ) : ℂ) := by
  classical
  unfold htwist
  rw [sum_comm, Complex.ofReal_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_div, ← sum_mul, sum_characters_eq ℂ]
  have hc : (d : ZMod Q) = 1 ↔ d % Q = 1 := by
    simpa only [Nat.cast_one, Nat.mod_eq_of_lt hQ] using
      (ZMod.natCast_eq_natCast_iff' d 1 Q)
  by_cases h : d % Q = 1
  · simp only [if_pos (hc.mpr h), if_pos h, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_natCast]
  · rw [if_neg (mt hc.mp h), if_neg h, zero_mul, zero_div, Complex.ofReal_zero]

/-- At each fixed Q the harmonic Mangoldt sum in the unit class has bounded
discrepancy. No rate uniform in Q is needed. -/
theorem fixed_mertens (Q : ℕ) [NeZero Q] (hQ : 1 < Q) :
    ∃ C : ℝ, ∀ N : ℕ, |(∑ d ∈ Icc 1 N, if d % Q = 1 then
      (Q.totient : ℝ) * Λ d / (d : ℝ) else 0) - Real.log (N : ℝ)| ≤ C := by
  classical
  have hb : ∀ χ : DirichletCharacter ℂ Q, ∃ C : ℝ, ∀ N : ℕ,
      ‖htwist χ N - (if χ = 1 then (Real.log N : ℂ) else 0)‖ ≤ C := by
    intro χ
    by_cases hχ : χ = 1
    · subst χ
      obtain ⟨C, hC⟩ := principal_harmonic_bound Q
      refine ⟨C, fun N => ?_⟩
      rw [if_pos rfl, principal_htwist, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      exact hC N
    · obtain ⟨C, hC⟩ := twist_harmonic_bound χ hχ
      refine ⟨C, fun N => ?_⟩
      rw [if_neg hχ, sub_zero]
      exact hC N
  choose C hC using hb
  refine ⟨∑ χ, C χ, fun N => ?_⟩
  have h : ‖∑ χ : DirichletCharacter ℂ Q,
      (htwist χ N - (if χ = 1 then (Real.log N : ℂ) else 0))‖ ≤ ∑ χ, C χ :=
    (norm_sum_le _ _).trans (sum_le_sum fun χ _ => hC χ N)
  rw [sum_sub_distrib, sum_htwist Q hQ,
    Fintype.sum_ite_eq' (1 : DirichletCharacter ℂ Q) (fun _ => (Real.log N : ℂ)),
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

end RHRedPrimeRoot
