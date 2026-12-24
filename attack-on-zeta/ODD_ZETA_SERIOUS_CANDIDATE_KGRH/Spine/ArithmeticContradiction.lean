import ODD_ZETA_SERIOUS_CANDIDATE_KGRH.Spine.PhaseCollapse
import ODD_ZETA_SERIOUS_CANDIDATE_KGRH.Spine.LogDerivative
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.Algebra.Module.Basic

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace AttackOnZetaSeriousCandidateKGRH

/-- Continuity of each fixed finite prime sum at the exponent-one boundary. -/
theorem primeTerm_continuous (L n : ℕ) :
    Continuous (fun sigma : ℝ => primeTerm L n sigma) := by
  by_cases hn : n = 0
  · subst n
    simpa [primeTerm, progressionPrimeWeight] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  · have hnpos : 0 < (n : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hn
    have hpow : Continuous (fun sigma : ℝ => (n : ℝ) ^ sigma) :=
      continuous_iff_continuousAt.mpr fun sigma =>
        Real.continuousAt_const_rpow hnpos.ne'
    change Continuous (fun sigma : ℝ =>
      progressionPrimeWeight L n / (n : ℝ) ^ sigma)
    exact continuous_const.div hpow
      (fun sigma => (Real.rpow_pos_of_pos hnpos sigma).ne')

/-- The real prime Dirichlet term is nonnegative. -/
theorem primeTerm_nonneg (L n : ℕ) (sigma : ℝ) :
    0 ≤ primeTerm L n sigma := by
  exact div_nonneg (progressionPrimeWeight_nonneg L n)
    (Real.rpow_nonneg (Nat.cast_nonneg n) sigma)

/-- At exponent one, the finite Dirichlet terms are the prime harmonic weights. -/
theorem primeTerm_one (L n : ℕ) :
    primeTerm L n 1 =
      progressionPrimeWeight L n / (n : ℝ) := by
  simp [primeTerm, Real.rpow_one]

/-- A zero-free holomorphic KGRH continuation has an analytic logarithmic derivative. -/
theorem logDerivative_analyticAt {k L : ℕ}
    (H : StrongKGRHSlice k L) :
    AnalyticAt ℂ (logDerivative H) 1 := by
  have hK : AnalyticAt ℂ H.K 1 :=
    H.analytic 1 (by norm_num)
  have hK0 : H.K 1 ≠ 0 :=
    H.zeroFree 1 (by norm_num)
  change AnalyticAt ℂ (fun z => -(deriv H.K z / H.K z)) 1
  exact (hK.deriv.div hK hK0).neg

/-- The logarithmic derivative is bounded on a sufficiently small right-hand
neighborhood of one. -/
theorem logDerivative_norm_bounded_eventually {k L : ℕ}
    (H : StrongKGRHSlice k L) :
    ∀ᶠ sigma : ℝ in nhdsWithin 1 (Ioi 1),
      ‖logDerivative H (sigma : ℂ)‖ ≤
        ‖logDerivative H 1‖ + 1 := by
  have hcast :
      Tendsto (fun sigma : ℝ => (sigma : ℂ))
        (nhdsWithin 1 (Ioi 1)) (𝓝 (1 : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hD :
      Tendsto (fun sigma : ℝ => logDerivative H (sigma : ℂ))
        (nhdsWithin 1 (Ioi 1)) (𝓝 (logDerivative H 1)) :=
    (logDerivative_analyticAt H).continuousAt.tendsto.comp hcast
  have hball := hD.eventually
    (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hball] with sigma hsigma
  have hclose :
      ‖logDerivative H (sigma : ℂ) - logDerivative H 1‖ < 1 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hsigma
  calc
    ‖logDerivative H (sigma : ℂ)‖ =
        ‖(logDerivative H (sigma : ℂ) - logDerivative H 1) +
          logDerivative H 1‖ := by congr 1 <;> abel
    _ ≤ ‖logDerivative H (sigma : ℂ) - logDerivative H 1‖ +
          ‖logDerivative H 1‖ := norm_add_le _ _
    _ ≤ 1 + ‖logDerivative H 1‖ := add_le_add hclose.le le_rfl
    _ = ‖logDerivative H 1‖ + 1 := by ring

/--
A single strong KGRH slice excludes a rational odd-zeta value whenever its
denominator divides the modulus. The contradiction uses Mathlib's existing
nonsummability theorem for the prime-restricted von-Mangoldt series.
-/
theorem rational_value_contradicts_strong_slice
    {k L : ℕ} (H : StrongKGRHSlice k L)
    (r : ℚ)
    (hr : oddZeta k = (r : ℝ))
    (hqL : r.den ∣ L) : False := by
  let C : ℝ := ‖logDerivative H 1‖ + 1
  have hphi : 0 < (L.totient : ℝ) := by
    have hL : 0 < L := lt_of_lt_of_le (by decide : 0 < 2) H.modulus_ge_two
    exact_mod_cast (Nat.totient_pos.mpr hL)
  have hnormBound := logDerivative_norm_bounded_eventually H
  have hfiniteBound (N : ℕ) :
      ∀ᶠ sigma : ℝ in nhdsWithin 1 (Ioi 1),
        (L.totient : ℝ) *
          (∑ n ∈ Finset.range N, primeTerm L n sigma) ≤ C := by
    filter_upwards [hnormBound, self_mem_nhdsWithin] with sigma hnorm hsigma
    have hsigma' : 1 < sigma := hsigma
    have hbridge :=
      strongKGRH_logDerivativeAgreement (H := H) (s := (sigma : ℂ))
        (by simpa using hsigma')
    have hcollapse :=
      kingsPrimeSeries_eq_real_of_rat H.modulus_ge_two r hr hqL sigma
    have hreal :
        (logDerivative H (sigma : ℂ)).re =
          (L.totient : ℝ) * primeSeries L sigma := by
      rw [hbridge, hcollapse]
      simp [primeSeries]
    have hsum :
        (∑ n ∈ Finset.range N, primeTerm L n sigma) ≤
          primeSeries L sigma :=
      (primeSeries_summable L H.modulus_ge_two sigma hsigma').sum_le_tsum
        (Finset.range N) (fun n _ => primeTerm_nonneg L n sigma)
    calc
      (L.totient : ℝ) *
          (∑ n ∈ Finset.range N, primeTerm L n sigma)
        ≤ (L.totient : ℝ) * primeSeries L sigma :=
          mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
      _ = (logDerivative H (sigma : ℂ)).re := hreal.symm
      _ ≤ ‖logDerivative H (sigma : ℂ)‖ := Complex.re_le_norm _
      _ ≤ C := hnorm

  have hfiniteContinuous (N : ℕ) :
      Continuous (fun sigma : ℝ =>
        (L.totient : ℝ) *
          ∑ n ∈ Finset.range N, primeTerm L n sigma) :=
    continuous_const.mul
      (continuous_finsetSum _ (fun n _ => primeTerm_continuous L n))

  have hfiniteLimit (N : ℕ) :
      Tendsto
        (fun sigma : ℝ =>
          (L.totient : ℝ) *
            ∑ n ∈ Finset.range N, primeTerm L n sigma)
        (nhdsWithin 1 (Ioi 1))
        (𝓝 ((L.totient : ℝ) *
          ∑ n ∈ Finset.range N, primeTerm L n 1)) :=
    (show ContinuousAt
      (fun sigma : ℝ =>
        (L.totient : ℝ) *
          ∑ n ∈ Finset.range N, primeTerm L n sigma) 1 from
        (hfiniteContinuous N).continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds

  have hpartialBound (N : ℕ) :
      (∑ n ∈ Finset.range N,
        progressionPrimeWeight L n / (n : ℝ)) ≤ C / (L.totient : ℝ) := by
    have hlim := le_of_tendsto (hfiniteLimit N) (hfiniteBound N)
    have hrewrite :
        (∑ n ∈ Finset.range N, primeTerm L n 1) =
          ∑ n ∈ Finset.range N,
            progressionPrimeWeight L n / (n : ℝ) := by
      apply Finset.sum_congr rfl
      intro n hn
      exact primeTerm_one L n
    rw [hrewrite] at hlim
    apply (le_div_iff₀ hphi).2
    simpa [mul_comm] using hlim

  have hdiv := progressionPrimePartialSums_tendsto_atTop
    L H.modulus_ge_two
  have hlarge :
      ∀ᶠ N : ℕ in atTop,
        C / (L.totient : ℝ) + 1 ≤
          ∑ n ∈ Finset.range N,
            progressionPrimeWeight L n / (n : ℝ) := by
    exact (tendsto_atTop.1 hdiv) (C / (L.totient : ℝ) + 1)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hlarge
  have hstrict := hN N le_rfl
  have hbound := hpartialBound N
  linarith

/--
The zeta(7)-only specialization. It uses only the k=3 cofinal KGRH
slice; the logarithmic-derivative bridge is proved internally.
-/ 
theorem zeta7_irrational_of_KGRHStrongCofinalSeven
    (CX03 : KGRHStrongCofinalSeven) :
    Irrational (oddZeta 3) := by
  by_contra hnot
  obtain ⟨r, hr⟩ := exists_rat_of_not_irrational hnot
  let J := max 2 r.den
  have hJ : 2 ≤ J := le_max_left 2 r.den
  obtain ⟨j, hj, Hne⟩ := CX03 J hJ
  obtain ⟨H⟩ := Hne
  have hden_le : r.den ≤ j :=
    le_trans (le_max_right 2 r.den) hj
  have hden : r.den ∣ j.factorial :=
    Nat.dvd_factorial r.den_pos hden_le
  exact rational_value_contradicts_strong_slice H r hr hden

/--
The canonical conditional all-odd theorem. CX03 is the only conjectural
input. The logarithmic-derivative bridge is proved from Mathlib's LSeries
derivative theorem; prime-progression divergence is reused from
Mathlib.NumberTheory.LSeries.PrimesInAP.
-/
theorem ODD_ZETA_SERIOUS_CANDIDATE
    (CX03 : KGRHStrongCofinal) :
    ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) := by
  intro k hk
  by_contra hnot
  obtain ⟨r, hr⟩ := exists_rat_of_not_irrational hnot
  let J := max 2 r.den
  have hJ : 2 ≤ J := le_max_left 2 r.den
  obtain ⟨j, hj, Hne⟩ := CX03 k hk J hJ
  obtain ⟨H⟩ := Hne
  have hden_le : r.den ≤ j :=
    le_trans (le_max_right 2 r.den) hj
  have hden : r.den ∣ j.factorial :=
    Nat.dvd_factorial r.den_pos hden_le
  exact rational_value_contradicts_strong_slice H r hr hden

#print axioms ODD_ZETA_SERIOUS_CANDIDATE

end AttackOnZetaSeriousCandidateKGRH
