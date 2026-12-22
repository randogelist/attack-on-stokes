import AnnihilatorPNT.Spine.Limits

/-! GGDMRH §17, BX-38. The dyadic prime test is independent of its zeta applications. -/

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

#check PRIME_ROOT_BERNOULLI_ANNIHILATOR_PNT
#print axioms PRIME_ROOT_BERNOULLI_ANNIHILATOR_PNT

end AnnihilatorPNT

end
