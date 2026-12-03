import ClassCounts

set_option maxHeartbeats 6000000

noncomputable section
namespace NativeClassEuler

open Complex Filter Finset MeasureTheory Set GRHReorg.SignedLandau
open ArithmeticFunction.vonMangoldt
open scoped BigOperators Topology Asymptotics LSeries.notation

/-- Euler product, class-one character orthogonality, and removal of the principal pole. -/
theorem classEulerSeries (M : ℕ) [NeZero M] (s : ℂ) (hs : 1 < s.re) :
    LSeries (fun n : ℕ => ((residueClass (1 : ZMod M) n : ℝ) : ℂ)) s =
      (M.totient : ℂ)⁻¹ * (1 / (s - 1) - ∑ χ : DirichletCharacter ℂ M, logDeriv (entireL χ) s) := by
  classical
  apply LSeriesHasSum.LSeries_eq
  change LSeriesHasSum ↗(residueClass (1 : ZMod M)) s _
  rw [residueClass_eq (isUnit_one : IsUnit (1 : ZMod M))]
  have h := (LSeriesHasSum.sum (S := Finset.univ) (fun (χ : DirichletCharacter ℂ M) _ =>
    LSeriesHasSum_mul_vonMangoldt χ hs)).smul ((M.totient : ℂ)⁻¹)
  have principal : (∑ χ : DirichletCharacter ℂ M, if χ = 1 then (1 : ℂ) else 0) = 1 := by
    simp
  have hvalue :
      (∑ χ : DirichletCharacter ℂ M, ((if χ = 1 then (1 : ℂ) else 0) / (s-1)
           - logDeriv (entireL χ) s)) =
        1 / (s-1) - ∑ χ : DirichletCharacter ℂ M, logDeriv (entireL χ) s := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, principal]
  simpa only [ZMod.inv_one M, map_one, one_smul, hvalue] using h

private theorem residueSum_bigO (M : ℕ) :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, residueClass (1 : ZMod M) k)
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (Real.log 4 + 4)
  refine Filter.Eventually.of_forall fun n => ?_
  have h := classPsi_le_linear M (x := (n : ℝ)) (Nat.cast_nonneg n)
  rw [classPsi_eq_residueSum] at h
  have hpos : 0 ≤ ∑ k ∈ Finset.Icc 1 n, residueClass (1 : ZMod M) k :=
    Finset.sum_nonneg (fun k _ => residueClass_nonneg _ k)
  simpa [Real.norm_eq_abs, abs_of_nonneg hpos, abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))] using h

/-- Mellin integral of the actual class-one counting function, on the Euler-product half-plane. -/
theorem classPsiMellin (M : ℕ) [NeZero M] (s : ℂ) (hs : 1 < s.re) :
    s * (∫ t : ℝ in Set.Ioi 1, (classPsi M t : ℂ) * (t : ℂ) ^ (-(s+1))) =
      (M.totient : ℂ)⁻¹ * (1 / (s-1) - ∑ χ : DirichletCharacter ℂ M, logDeriv (entireL χ) s) := by
  have h := LSeries_eq_mul_integral_of_nonneg (residueClass (1 : ZMod M))
    (r := 1) zero_le_one hs (residueSum_bigO M) (residueClass_nonneg _)
  simpa only [classPsi_eq_residueSum, Complex.ofReal_sum] using h.symm.trans (classEulerSeries M s hs)

theorem classPsiMellin_integrable (M : ℕ) (s : ℂ) (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ => (classPsi M t : ℂ) * (t : ℂ) ^ (-(s+1))) (Set.Ioi 1) := by
  have hi := (integrableOn_Ioi_rpow_of_lt (show -s.re < -1 by linarith) zero_lt_one).const_mul
    (Real.log 4 + 4)
  have hm : Measurable (classPsi M) := classPsi_measurable M
  refine hi.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi ?_)
  intro t ht
  have ht' : 0 < t := zero_lt_one.trans ht
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (classPsi_nonneg M t),
    Complex.norm_cpow_eq_rpow_re_of_pos ht', Complex.neg_re, Complex.add_re, Complex.one_re]
  have he : t * t ^ (-(s.re + 1)) = t ^ (-s.re) := by
    calc
      _ = t ^ (1 : ℝ) * t ^ (-(s.re + 1)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add ht', show (1 : ℝ) + -(s.re + 1) = -s.re by ring]
  calc
    _ ≤ ((Real.log 4 + 4) * t) * t ^ (-(s.re + 1)) :=
      mul_le_mul_of_nonneg_right (classPsi_le_linear M ht'.le) (Real.rpow_nonneg ht'.le _)
    _ = _ := by rw [mul_assoc, he]

/-- The ordinary prime-power deficit has its precise pole-removed transform. -/
theorem deficitMellin (M : ℕ) [NeZero M] (s : ℂ) (hs : 1 < s.re) :
    (∫ t : ℝ in Set.Ioi 1,
      (((t / (M.totient : ℝ) - classPsi M t : ℝ) : ℂ) * (t : ℂ) ^ (-(s+1)))) =
      (1 + ∑ χ : DirichletCharacter ℂ M, logDeriv (entireL χ) s) / ((M.totient : ℂ) * s) := by
  classical
  have hsneg : (-s).re < -1 := by simpa using (neg_lt_neg hs)
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos (zero_lt_one.trans hs)
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr fun he => by simpa [he] using hs
  have hφ : (M.totient : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M.totient
  have hp := classPsiMellin M s hs
  have hψ : (∫ t : ℝ in Set.Ioi 1, (classPsi M t : ℂ) * (t : ℂ) ^ (-(s+1))) =
      ((M.totient : ℂ)⁻¹ * (1 / (s-1) - ∑ χ : DirichletCharacter ℂ M, logDeriv (entireL χ) s)) / s :=
    (eq_div_iff hs0).mpr ((mul_comm _ _).trans hp)
  calc
    _ = ∫ t : ℝ in Set.Ioi 1, (M.totient : ℂ)⁻¹ * (t : ℂ) ^ (-s) -
           (classPsi M t : ℂ) * (t : ℂ) ^ (-(s+1)) := by
      apply MeasureTheory.integral_congr_ae
      apply ae_restrict_of_forall_mem measurableSet_Ioi
      intro t ht
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
      have he : (t : ℂ) * (t : ℂ) ^ (-(s+1)) = (t : ℂ) ^ (-s) := by
        calc
          _ = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(s+1)) := by rw [Complex.cpow_one]
          _ = _ := by rw [← Complex.cpow_add _ _ htc, show (1 : ℂ) + -(s+1) = -s by ring]
      simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast, sub_mul]
      rw [← he]
      ring
    _ = _ := by
      rw [integral_sub ((integrableOn_Ioi_cpow_of_lt hsneg zero_lt_one).const_mul _)
          (classPsiMellin_integrable M s hs), integral_const_mul, integral_Ioi_cpow_of_lt hsneg zero_lt_one, hψ]
      simp only [Complex.ofReal_one, Complex.one_cpow]
      rw [show -s + 1 = -(s-1) by ring]
      field_simp [hs0, hs1, hφ] <;> ring

end NativeClassEuler
end

#print axioms NativeClassEuler.classEulerSeries
#print axioms NativeClassEuler.classPsiMellin
#print axioms NativeClassEuler.deficitMellin
