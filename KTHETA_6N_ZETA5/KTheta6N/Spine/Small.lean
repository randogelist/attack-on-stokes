import KTheta6N.Spine.KThetaNormalizerProfile
import KTheta6N.Spine.KThetaStage2Small
import KTheta6N.Spine.Apery_Arith_TauBound
import KTheta6N.Spine.Apery_Arith_PoleFun

/-!
Exact small-band bridge for the frozen normalizer.

This module deliberately does NOT prove the p-adic pullback/Newton estimate.
That estimate is the explicit hypothesis `SmallCoefficientCost`.  The
prime-mass estimate used below is also an explicit hypothesis: it may later
be supplied by a separately audited prime-number-theorem development.
No declaration in this module introduces proof holes, new axioms, or native decision.
The proofs are untested Lean 4.33.0 candidates.
-/

namespace KTheta.CustomSmall

open Filter
open scoped BigOperators

noncomputable section

/-- The exponent in the frozen normalizer is exactly the negative of the
previously defined small-prime cost, with no discarded divisibility credit. -/
theorem lsmall_eq_neg_cost (n p : ℕ) :
    Normalization.Profile.Lsmall n p =
      -(Stage2.SmallCore.localCost n p : ℤ) := by
  change -(36 * (n : ℤ) * (Nat.log p (34*n+2) : ℤ)) -
      6 * (n : ℤ) * (padicValNat p 24 : ℤ) =
    -((36*n*Nat.log p (34*n+2) + 6*n*padicValNat p 24 : ℕ) : ℤ)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] <;> ring

/-- At and beyond the frozen threshold, `L` selects `Lsmall` in this band. -/
theorem profile_eq_lsmall {n p : ℕ}
    (hn : Normalization.Profile.localThreshold ≤ n) (hcut : 108*p ≤ n) :
    Normalization.Profile.L n p = Normalization.Profile.Lsmall n p := by
  simp only [Normalization.Profile.L, Nat.not_lt.mpr hn, if_false, hcut, if_true]

/-- Reuse the previously compiled generic Newton/Bernoulli estimate at the
exact KTheta degree and loss. The crucial remaining work is to exhibit the
polynomial part and prove its degree and interpolation-value hypotheses. -/
theorem polynomial_part_depth (n p : ℕ) [Fact p.Prime] (P : Polynomial ℚ)
    (hdegree : P.natDegree ≤ 34*n+1)
    (hvalues : ∀ m ≤ 34*n+1,
      Apery.VG p (P.eval (m : ℚ))
        (-(2 * (Nat.log p (34*n+2) : ℚ)))) :
    Apery.VG p (Apery.tau P)
      (-(6 * (Nat.log p (34*n+2) : ℚ)) - (padicValNat p 24 : ℚ)) := by
  have h := Apery.tau_bound (p := p) (P := P) (d := 34*n+1)
    (β := -(2 * (Nat.log p (34*n+2) : ℚ))) hdegree hvalues
  have hidx : 34*n+1+1 = 34*n+2 := by omega
  rw [hidx] at h
  have heq : -(2 * (Nat.log p (34*n+2) : ℚ)) -
      4 * (Nat.log p (34*n+2) : ℚ) - (padicValNat p 24 : ℚ) =
      -(6 * (Nat.log p (34*n+2) : ℚ)) - (padicValNat p 24 : ℚ) := by ring
  rw [heq] at h
  exact h

/-- Uniform harmonic-pole loss for every prime, including 2 and 3.
The separate residue bound is still required for the rational pullback. -/
theorem harmonic_pole_depth (n p m : ℕ) [Fact p.Prime]
    (hm : m ≤ 34*n+2) :
    Apery.VG p (Apery.H5 m)
      (-(5 * (Nat.log p (34*n+2) : ℚ))) := by
  unfold Apery.H5
  apply Apery.VG.sum
  intro v hv
  have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
  have hvm : v ≤ 34*n+2 := le_trans (Finset.mem_Icc.mp hv).2 hm
  have hrec := Apery.VG.inv_nat (p := p) (j := v) (n := 34*n+2) hv1 hvm
  have hpow := hrec.pow 5
  have hcomp : -(5 * (Nat.log p (34*n+2) : ℚ)) ≤
      (5 : ℚ) * (-(Nat.log p (34*n+2) : ℚ)) := by
    ring_nf <;> exact le_rfl
  have hbound := hpow.mono hcomp
  simpa only [one_div, inv_pow] using hbound

/-- The paper's unproved-in-Lean coefficient estimate, explicitly stated
for every coefficient and every small prime. -/
def SmallCoefficientCost : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → 108*p ≤ n → ∀ i : ℕ,
    (Family.F n).coeff i = 0 ∨
      -(Stage2.SmallCore.localCost n p : ℤ) ≤
        padicValRat p ((Family.F n).coeff i)

/-- The coefficient estimate for the *exact* selected frozen profile. -/
def FrozenSmallCoefficientBound : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → 108*p ≤ n → ∀ i : ℕ,
    (Family.F n).coeff i = 0 ∨
      Normalization.Profile.L n p ≤
        padicValRat p ((Family.F n).coeff i)

/-- The only local arithmetic input in this edge is the displayed
coefficient estimate above. -/
theorem frozen_coefficients_of_cost
    (hcost : SmallCoefficientCost) : FrozenSmallCoefficientBound := by
  filter_upwards [hcost,
    eventually_ge_atTop Normalization.Profile.localThreshold] with n hn hthreshold
  intro p hp hcut i
  have hexp : Normalization.Profile.L n p =
      -(Stage2.SmallCore.localCost n p : ℤ) := by
    rw [profile_eq_lsmall hthreshold hcut, lsmall_eq_neg_cost]
  simpa only [hexp] using hn p hp hcut i

/-- Weighted prime sum of the exact small-band exponent. -/
def smallDepth (n : ℕ) : ℝ :=
  ∑ p ∈ Stage2.SmallCore.primeWindow n,
    (Normalization.Profile.Lsmall n p : ℝ) * Real.log (p : ℝ)

/-- The same sum written using the whole frozen profile. -/
def frozenSmallDepth (n : ℕ) : ℝ :=
  ∑ p ∈ Stage2.SmallCore.primeWindow n,
    (Normalization.Profile.L n p : ℝ) * Real.log (p : ℝ)

theorem smallDepth_eq_cost (n : ℕ) :
    smallDepth n =
      -(36*(n : ℝ)*Stage2.SmallCore.logarithmicMass n +
        6*(n : ℝ)*Stage2.SmallCore.exceptionalMass n) := by
  unfold smallDepth
  calc
    (∑ p ∈ Stage2.SmallCore.primeWindow n,
        (Normalization.Profile.Lsmall n p : ℝ)*Real.log (p : ℝ)) =
      ∑ p ∈ Stage2.SmallCore.primeWindow n,
        -((Stage2.SmallCore.localCost n p : ℝ)*Real.log (p : ℝ)) := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [lsmall_eq_neg_cost]
          push_cast
          ring
    _ = -(∑ p ∈ Stage2.SmallCore.primeWindow n,
        (Stage2.SmallCore.localCost n p : ℝ)*Real.log (p : ℝ)) := by
          rw [Finset.sum_neg_distrib]
    _ = -(36*(n : ℝ)*Stage2.SmallCore.logarithmicMass n +
        6*(n : ℝ)*Stage2.SmallCore.exceptionalMass n) := by
          rw [Stage2.SmallCore.cost_sum]

theorem frozenSmallDepth_eq (n : ℕ)
    (hn : Normalization.Profile.localThreshold ≤ n) :
    frozenSmallDepth n = smallDepth n := by
  unfold frozenSmallDepth smallDepth
  apply Finset.sum_congr rfl
  intro p hp
  rw [profile_eq_lsmall hn (Stage2.SmallCore.cut_of_mem_window hp)]

/-- The small prime-depth rate is a consequence of the finite logarithmic
bounds from Stage 2 and the explicit prime-mass premise. -/
theorem smallDepth_rate_of_primeMass
    (hprimeMass : Stage2.SmallCore.PrimeMassUpper) :
    RateLower smallDepth (-(1/3 : ℝ)) := by
  intro ε hε
  let δ : ℝ := ε/42
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [hprimeMass δ hδ,
    Stage2.SmallCore.exceptionalMass_sublinear δ hδ] with n hlog h24
  rw [smallDepth_eq_cost]
  have h1 := mul_le_mul_of_nonneg_left hlog
    (show (0 : ℝ) ≤ 36*(n : ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left h24
    (show (0 : ℝ) ≤ 6*(n : ℝ) by positivity)
  dsimp [δ] at h1 h2
  nlinarith only [h1, h2]

/-- The same conditional rate for the actual frozen normalizer exponent. -/
theorem frozenSmallDepth_rate_of_primeMass
    (hprimeMass : Stage2.SmallCore.PrimeMassUpper) :
    RateLower frozenSmallDepth (-(1/3 : ℝ)) := by
  intro ε hε
  filter_upwards [smallDepth_rate_of_primeMass hprimeMass ε hε,
    eventually_ge_atTop Normalization.Profile.localThreshold] with n hrate hn
  rw [frozenSmallDepth_eq n hn]
  exact hrate

end
end KTheta.CustomSmall
