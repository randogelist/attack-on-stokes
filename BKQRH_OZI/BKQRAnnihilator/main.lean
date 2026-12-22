import AnnihilatorPNT.Spine.BernoulliPNT
import KTheta6N.Spine.PNTA_Consequences

/-!
BX-38 in the BKQRH_OZI package. The same progression theorem used by
BKQRH_OZI.Spine.Density applies to every reduced residue and a real cutoff.
A non-reduced residue contains only primes dividing the modulus.
-/

set_option autoImplicit false

noncomputable section

open Filter Asymptotics
open scoped Topology

namespace AnnihilatorPNT

private theorem residue_stair_eq (d v : ℕ) (x : ℝ) :
    stair (fun n => if n % d = v then primeWeight n else 0) x =
      ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, if p % d = v then Real.log p else 0 := by
  let f (p : ℕ) := if p % d = v then primeWeight p else 0
  calc
    _ = ∑ n ∈ Finset.Iic ⌊x⌋₊, f n := by
      change (∑ n ∈ Finset.Icc 2 ⌊x⌋₊, f n) = _
      apply Finset.sum_subset
      · intro n hn
        exact Finset.mem_Iic.mpr (Finset.mem_Icc.mp hn).2
      · intro n hn hnot
        have hnp : ¬ Nat.Prime n :=
          fun hp => hnot (Finset.mem_Icc.mpr ⟨hp.two_le, Finset.mem_Iic.mp hn⟩)
        simp [f, primeWeight, hnp]
    _ = _ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro n _
      by_cases hp : Nat.Prime n <;> simp [f, primeWeight, hp]

private theorem nonunit_zero {d v : ℕ} (hd : 0 < d) (hv : ¬ v.Coprime d)
    {n : ℕ} (hn : d < n) :
    (if n % d = v then primeWeight n else 0) = 0 := by
  by_cases he : n % d = v
  · rw [if_pos he, primeWeight]
    refine if_neg ?_
    intro hp
    have hc : n.Coprime d := hp.coprime_iff_not_dvd.mpr
      (fun h => (not_le_of_gt hn) (Nat.le_of_dvd hd h))
    apply hv
    rw [← he, Nat.Coprime, ← Nat.gcd_rec d n]
    exact hc.symm
  · exact if_neg he

/-- All moduli, including d = 1. The proof uses the fixed-modulus PNT from
the historical package, with no hypothesis about irrational phases. -/
theorem primeWeight_AP : AP primeWeight := by
  intro d hd v hv
  by_cases hc : v.Coprime d
  · rw [if_pos hc]
    have hφ : (d.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd).ne'
    have hne : ∀ᶠ x : ℝ in atTop, x / (d.totient : ℝ) ≠ 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_ne_zero hx.ne' hφ
    have hp := chebyshev_asymptotic_pnt hd hc (Finset.mem_range.mp hv)
    have hlim := (isEquivalent_iff_tendsto_one hne).mp hp
    refine (hlim.div_const (d.totient : ℝ)).congr' ?_
    filter_upwards with x
    simp only [Pi.div_apply, residue_stair_eq]
    rw [div_div_eq_mul_div, div_right_comm, mul_div_cancel_right₀ _ hφ]
  · rw [if_neg hc]
    let f (n : ℕ) := if n % d = v then primeWeight n else 0
    let C : ℝ := ∑ n ∈ Finset.Icc 2 d, f n
    have hlim : Tendsto (fun x : ℝ => C / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (d : ℝ)] with x hx
    have hs : C = stair f x := by
      change (∑ n ∈ Finset.Icc 2 d, f n) = ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, f n
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.le_floor hx)) ?_
      intro n hn hn'
      have hdn : d < n := lt_of_not_ge
        (fun h => hn' (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, h⟩))
      exact nonunit_zero hd hc hdn
    exact congrArg (fun t : ℝ => t / x) hs

theorem primeWeight_mass : Mass := ap_pnt primeWeight_AP

/-- The arithmetic progression input of BX-38 is now supplied internally. -/
theorem PRIME_ROOT_BERNOULLI_ANNIHILATOR_PNT_of_BKQR
    {s : Family} {Z : ℕ → ℝ} {α : ℝ}
    (hv : LinearEquidistribution) (hu : UnitMoment)
    (hs : Thin s) (hZ : Phase Z α) :
    (Irrational α → Law s Z 0) ∧
    (∀ q : ℚ, α = (q : ℝ) → Law s Z (rationalSlope q)) ∧
    (Response s Z 0 ↔ Irrational α) :=
  PRIME_ROOT_BERNOULLI_ANNIHILATOR_PNT hv primeWeight_AP hu hs hZ

/-- A concrete branch of the signed integral without any arithmetic hypothesis. -/
theorem all_primes_zero_response :
    Response .primes (fun _ => 0) (Real.log 2 / 3) := by
  apply integer_response (a := 0) primeWeight_mass thin_primes
  simpa [Phase] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

#check PRIME_ROOT_BERNOULLI_ANNIHILATOR_PNT
#check PRIME_ROOT_BERNOULLI_ANNIHILATOR_PNT_of_BKQR
#print axioms primeWeight_AP
#print axioms PRIME_ROOT_BERNOULLI_ANNIHILATOR_PNT
#print axioms PRIME_ROOT_BERNOULLI_ANNIHILATOR_PNT_of_BKQR
#print axioms all_primes_zero_response

end AnnihilatorPNT

end
