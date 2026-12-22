import AnnihilatorPNT.Spine.Cofinal

/-!
# Annihilator PNT

Source reconstruction of GGDMRH BX-37 and BX-38. The polynomial and threshold
criteria extend the historical statement. Prepared for Lean 4.33.0, uncompiled.

The original paper argument is in attack-on-zeta-odd/GGDMRH/
GGDMRH_URH_JUNCTION_B-TIER.txt, section 17, at attack-on-stokes revision
3a85ec3ca589195a0f0daf5de6080d00dbb39cf1.

* PRIME_ROOT_BERNOULLI_ANNIHILATOR_PNT gives the full rational and irrational
  limits of the signed dyadic integral. LinearEquidistribution is the weighted
  prime theorem for irrational rotations. AP primeWeight is fixed-modulus PNT.
  UnitMoment evaluates a finite sum over reduced residues. Thin .roots bounds
  the logarithmic mass excluded from the primes. Thin .primes is proved here.
* odd_zeta_annihilator_iff and odd_zeta_cofinal_iff only assume
  LinearEquidistribution and Thin for the selected family. The constant
  function in LinearEquidistribution already gives ordinary prime mass.
* odd_zeta_of_all_prime_tests only assumes the stated polynomial tests.
  At a zero relation the harmonic error is o(1/r), forcing B₂ towards 1/6.
  The Chebyshev bound then gives an eventual lower bound log(2)/96 for
  both the normalized sum and the signed integral. This is a sufficient
  threshold. No optimality claim is made.

These are reductions. Establishing the tests for every nonconstant rational
polynomial is open in this source. No proof of algebraic independence is assumed
in a reverse implication.
-/

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace AnnihilatorPNT

/-- Slope, pointwise cancellation and the signed common-cutoff limit. -/
def Law (s : Family) (Z : ℕ → ℝ) (c : ℝ) : Prop :=
  Slope s Z c ∧
  Tendsto (fun x : ℝ => annihilator (W s Z) x / x) atTop (𝓝 0) ∧
  Response s Z (2 * Real.log 2 * c)

theorem law_of_slope {s : Family} {Z : ℕ → ℝ} {c : ℝ} (h : Slope s Z c) :
    Law s Z c := ⟨h, pointwise_limit (W s Z) h, response_of_slope h⟩

/-- BX-38. The full single-phase formula, including every reduced denominator.
For all primes use thin_primes. Only the root case needs a sieve estimate. -/
theorem PRIME_ROOT_BERNOULLI_ANNIHILATOR_PNT
    {s : Family} {Z : ℕ → ℝ} {α : ℝ}
    (hv : LinearEquidistribution) (hap : AP primeWeight) (hu : UnitMoment)
    (hs : Thin s) (hZ : Phase Z α) :
    (Irrational α → Law s Z 0) ∧
    (∀ q : ℚ, α = (q : ℝ) → Law s Z (rationalSlope q)) ∧
    (Response s Z 0 ↔ Irrational α) := by
  refine ⟨fun ha => law_of_slope (slope_irrational hv hs hZ ha), ?_, ?_⟩
  · intro q hq
    rw [hq] at hZ
    exact law_of_slope (slope_rational q hap hu hs hZ)
  · refine ⟨?_, irrational_response hv hs hZ⟩
    intro hz
    rintro ⟨q, hq⟩
    rw [← hq] at hZ
    have hr := response_of_slope (slope_rational q hap hu hs hZ)
    have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    exact (mul_ne_zero (mul_ne_zero (by norm_num) hlog) (rationalSlope_ne q))
      (tendsto_nhds_unique hr hz)

/-- All positive integer multiples remove the need for the residue theorem
and finite moment. A rational input is caught at its own denominator. -/
theorem irrational_iff_all_multiples
    {s : Family} {Z : ℕ → ℝ} {α : ℝ}
    (hv : LinearEquidistribution) (hs : Thin s) (hZ : Phase Z α) :
    Irrational α ↔ ∀ m : ℕ, 0 < m → Response s (fun n => (m : ℝ) * Z n) 0 := by
  have scale (m : ℕ) : Phase (fun n => (m : ℝ) * Z n) ((m : ℝ) * α) := by
    unfold Phase at hZ ⊢
    have h := hZ.const_mul (m : ℝ)
    rw [mul_zero] at h
    exact h.congr' (Eventually.of_forall fun n => by ring)
  constructor
  · intro ha m hm
    exact irrational_response hv hs (scale m) (ha.natCast_mul hm.ne')
  · intro h
    rintro ⟨q, hq⟩
    have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    have hphase := scale q.den
    have he : (q.den : ℝ) * α = (q.num : ℝ) := by
      rw [← hq, Rat.cast_def, mul_div_cancel₀ _ hd]
    rw [he] at hphase
    exact log_third_ne (tendsto_nhds_unique
      (integer_response (mass_of_linear hv) hs hphase) (h q.den q.den_pos))

/-- The arithmetic test uses only finite harmonic sums and the chosen prime family.
The zeta values occur only on the left side of each equivalence. -/
theorem odd_zeta_annihilator_iff {s : Family}
    (hv : LinearEquidistribution) (hs : Thin s) :
    (AlgebraicIndependent ℚ oddZeta ↔ AllVanish s) ∧
    (AlgebraicIndependent ℚ oddZeta ↔ AvoidIntegerValue s) := by
  have f := independence_implies_vanishing hv hs
  have g := avoidance_implies_independence (mass_of_linear hv) hs
  exact ⟨⟨f, vanishing_implies_independence hs⟩,
    ⟨fun h => vanishing_implies_avoidance (f h), g⟩⟩

/-- Reverse direction using only the vanishing tests on all primes.
No prime number theorem, rational coefficient or equidistribution input. -/
theorem odd_zeta_of_all_prime_vanishing
    (h : ∀ P : MvPolynomial ℕ ℚ, Nonconstant P →
      Tendsto (cutoff (W .primes (harmonicPhase P))) atTop (𝓝 0)) :
    AlgebraicIndependent ℚ oddZeta :=
  vanishing_implies_independence thin_primes h

/-- A direct route from the prime-root exclusion tests back to independence. -/
theorem odd_zeta_of_prime_root_exclusion
    (hm : Mass) (hs : Thin .roots)
    (h : ∀ P : MvPolynomial ℕ ℚ, Nonconstant P →
      ¬ Tendsto (cutoff (W .roots (harmonicPhase P))) atTop (𝓝 (Real.log 2 / 3))) :
    AlgebraicIndependent ℚ oddZeta :=
  avoidance_implies_independence hm hs h

/-- The same criterion using all primes needs no sieve input. -/
theorem odd_zeta_all_primes_iff (hv : LinearEquidistribution) :
    AlgebraicIndependent ℚ oddZeta ↔
      ∀ P : MvPolynomial ℕ ℚ, Nonconstant P →
        Tendsto (cutoff (W .primes (harmonicPhase P))) atTop (𝓝 0) :=
  (odd_zeta_annihilator_iff hv thin_primes).1

/-- A fixed one-sided threshold suffices. Neither test assumes convergence. -/
theorem odd_zeta_cofinal_iff {s : Family} (hv : LinearEquidistribution) (hs : Thin s) :
    (AlgebraicIndependent ℚ oddZeta ↔ Dips s) ∧
    (AlgebraicIndependent ℚ oddZeta ↔ FiniteTests s) :=
  ⟨⟨fun hi => dips_of_vanishing (independence_implies_vanishing hv hs hi),
      independence_of_dips hs⟩,
    ⟨finite_tests_of_independence hv hs, independence_of_finite_tests hs⟩⟩

/-- Either arithmetic hypothesis by itself suffices in the all-prime case. -/
theorem odd_zeta_of_all_prime_tests (h : Dips .primes ∨ FiniteTests .primes) :
    AlgebraicIndependent ℚ oddZeta :=
  h.elim (independence_of_dips thin_primes) (independence_of_finite_tests thin_primes)

end AnnihilatorPNT

end
