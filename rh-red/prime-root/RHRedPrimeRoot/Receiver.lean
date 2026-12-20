import RHCriterion

/-!
The PrimeRoot receiver uses the argument of RHInterchange.fromFixedBound
in RHCriterion. The parameter, modulus, one-sided criterion
and reflection are unchanged. Express the two bounds on the exponent by
comparing 8ε with 64ε, and use subtraction directly for reflection.
-/

namespace RHRedPrimeRoot.Receiver
open DirichletCharacter Filter Complex
open RHInterchange (FixedPrimeBound auxPrimeCongruences)

theorem fromFixedBound (H : FixedPrimeBound) : _root_.RiemannHypothesis := by
  have halfPlane (s : ℂ) (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
    intro hz
    have hinduced : entireL (1 : DirichletCharacter ℂ 18480) s = 0 := by
      have hprincipal : entireL (1 : DirichletCharacter ℂ 18480) = LFunctionTrivChar₁ 18480 := by
        simp [entireL]
      rw [hprincipal, LFunctionTrivChar₁, Function.update_of_ne hs1]
      simp only [LFunctionTrivChar_eq_mul_riemannZeta (N := 18480) hs1, hz, mul_zero]

    let ε : ℝ := (min s.re 1 - 1 / 2) / 64
    have hpos : (1 / 2 : ℝ) < min s.re 1 := lt_min hs (by norm_num)
    have h64 : (0 : ℝ) < 64 := by norm_num
    have he : 0 < ε := div_pos (sub_pos.mpr hpos) h64
    have hε : 0 < ε / 6 ∧ ε < 1 / 100 := by
      refine ⟨div_pos he (by norm_num), (div_lt_iff₀ h64).mpr ?_⟩
      have hb : min s.re 1 - 1 / 2 ≤ 1 - 1 / 2 :=
        sub_le_sub (min_le_right s.re 1) le_rfl
      exact hb.trans_lt (by norm_num)
    have hβ : 1 / 2 < 8 * ε + (2 : ℝ)⁻¹ := by
      rw [one_div]
      exact lt_add_of_pos_left _ (mul_pos (by norm_num) he)
    have hgap : 8 * ε + (2 : ℝ)⁻¹ < s.re := by
      have h : 8 * ε < min s.re 1 - 1 / 2 := calc
        8 * ε < 64 * ε := mul_lt_mul_of_pos_right (by norm_num) he
        _ = min s.re 1 - 1 / 2 := mul_div_cancel₀ _ h64.ne'
      rw [← one_div]
      exact (lt_sub_iff_add_lt.mp h).trans_le (min_le_left _ _)
    have hu : IsUnit (9239 : ZMod 18480) :=
      .of_mul_eq_one (9239 : ZMod 18480) (by
        change (9239 * 9239 : Fin 18480) = 1
        exact Fin.ext rfl)

    refine entireL_ne_zero_of_primeError_le hβ hu (fun d hd ↦ ?_) s hgap
      (1 : DirichletCharacter ℂ 18480) hinduced
    let P : Parameters := ⟨18480, d.1, dvd_refl _, d.2, auxPrimeCongruences d hd⟩
    exact ⟨⟨P.instHeegD.2, (P.coprime_N₁_d 0).coprime_mul_right⟩, H d hd ε hε⟩
  intro s hz htriv hsOne
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num [riemannZeta_zero] at hz
  have hGamma : Gammaℝ s ≠ 0 := by
    intro hg
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hg
    cases n with
    | zero => exact hs0 (by simpa using hn)
    | succ n =>
        apply htriv
        refine ⟨n, ?_⟩
        simpa only [Nat.cast_succ, neg_mul] using hn
  have hcomp : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hs0] at hz
    simpa only [zero_mul] using (div_eq_iff hGamma).mp hz
  have hreflect : riemannZeta (1 - s) = 0 := by
    rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr hsOne.symm),
      completedRiemannZeta_one_sub, hcomp, zero_div]
  apply le_antisymm
  · exact le_of_not_gt fun hright => halfPlane s hright hsOne hz
  · apply le_of_not_gt
    intro hleft
    exact halfPlane (1 - s) (by
      rw [Complex.sub_re, Complex.one_re]
      calc
        (1 : ℝ) / 2 = 1 - 1 / 2 := (sub_half _).symm
        _ < 1 - s.re := by gcongr) (fun eq => hs0 (sub_eq_self.mp eq)) hreflect

#print axioms fromFixedBound
end RHRedPrimeRoot.Receiver
