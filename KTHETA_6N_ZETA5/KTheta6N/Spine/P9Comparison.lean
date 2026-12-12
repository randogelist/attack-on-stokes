import KTheta6N.Spine.P9High
import KTheta6N.Spine.P9Profile
import KTheta6N.Spine.P2Rates
import KTheta6N.Spine.P3Arch

/-!
Candidate assembly of the high-prime profile comparison from the exact
integer and real strip bridges. It is not a proof of the full irrationality
chain and must pass external Lean and theorem-level axiom audit.
-/

namespace KTheta.Phase9.Comparison

open Filter

noncomputable section

/-- The audited seven-strip weight is the cast of the frozen scaffold on
the entire high window, including its upper endpoint. -/
theorem profile_eq_scaffold (n p : ℕ) (hlo : 3*n < p) (hhi : p ≤ 12*n) :
    KTheta.Stage3.High.profileWeight n p =
      (KTheta.Phase5.Profile.integerScaffold n p : ℝ) := by
  have hloR : 3*(n : ℝ) < (p : ℝ) := by exact_mod_cast hlo
  have hhiR : (p : ℝ) ≤ 12*(n : ℝ) := by exact_mod_cast hhi
  rw [KTheta.Phase9.Profile.profileWeight_eq_realAffine n p hloR hhiR,
    ← KTheta.Phase9.Profile.affine_cast n p,
    ← KTheta.Phase9.High.scaffold_eq_affine n p hlo hhi]

/-- The remaining endpoint and parity conditions follow for large n from
primality and membership of the high window. -/
theorem high_window_prime_odd (n p : ℕ)
    (hn : KTheta.Normalization.Profile.localThreshold ≤ n)
    (hp : p.Prime) (hlo : 3*n < p) (hhi : p ≤ 12*n) :
    p < 12*n ∧ (p : ℤ) % 2 = 1 := by
  have hn' : 466561 ≤ n := by
    simpa [KTheta.Normalization.Profile.localThreshold] using hn
  have hp2 : 2 < p := by omega
  have hnot : ¬ 2 ∣ p := by
    intro hd
    have hdiv := hp.eq_one_or_self_of_dvd 2 hd
    omega
  have hodd : p % 2 = 1 := by
    have hrem := Nat.mod_lt p (by omega : 0 < 2)
    have hnz : p % 2 ≠ 0 := by
      intro hz
      exact hnot (Nat.dvd_of_mod_eq_zero hz)
    omega
  constructor <;> omega

/-- Candidate discharge of the explicit high-profile comparison at C=1. -/
theorem highProfileComparison_one :
    KTheta.Phase2.Rates.HighProfileComparison 1 := by
  unfold KTheta.Phase2.Rates.HighProfileComparison
  filter_upwards [eventually_ge_atTop KTheta.Normalization.Profile.localThreshold] with n hn
  intro p hpwin hp
  have hw : 3*n < p ∧ p ≤ 12*n := by
    exact Finset.mem_Ioc.mp hpwin
  have hends := high_window_prime_odd n p hn hp hw.1 hw.2
  have hbound := KTheta.Phase7.Profile.profile_lower n p hn hp hw.1 hends.1 hends.2
  have he := profile_eq_scaffold n p hw.1 hw.2
  rw [he]
  have hr : ((KTheta.Phase5.Profile.integerScaffold n p - 1 : ℤ) : ℝ) ≤
      (KTheta.Normalization.Profile.L n p : ℝ) := by
    exact_mod_cast hbound
  push_cast at hr
  exact hr

/-- Candidate root with the high-profile comparison supplied at C = 1.
The four coefficient bounds, canonical configuration bound, and middle rate
remain explicit hypotheses. -/
theorem irrational_of_six_inputs
    (hsmall : KTheta.CustomSmall.FrozenSmallCoefficientBound)
    (hmiddle : KTheta.CustomChain.MiddleCoefficients)
    (hhigh : KTheta.CustomChain.HighCoefficients)
    (htail : KTheta.CustomChain.TailCoefficients)
    (hconfig : KTheta.CustomChain.Arch.FrozenConfigurationBound 0
      (-KTheta.Phase3.Arch.capEnergy))
    (hmiddleRate : KTheta.RateLower KTheta.CustomPrimeSum.middle
      (-(86421/50000 : ℝ))) :
    Irrational (riemannZeta (5 : ℂ)).re :=
  KTheta.Phase3.Arch.irrational_of_canonical_configuration
    hsmall hmiddle hhigh htail hconfig hmiddleRate 1 (by norm_num)
    highProfileComparison_one

end
end KTheta.Phase9.Comparison
