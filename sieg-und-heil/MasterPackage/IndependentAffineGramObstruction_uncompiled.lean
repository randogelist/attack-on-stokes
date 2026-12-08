import MasterPackage.IndependentCofinalGramEdges_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology BigOperators

namespace MasterPackage.IndependentAffineGramObstruction

open LanglandsAssembly
open SectorIdentity SectorIdentityMinimal MomentBKQRRib
open IndependentNormalizedHerglotzEdges IndependentFixedHeightInverse
open IndependentNormalizedMasterClosure IndependentGlobalZeroDefectEdges
open IndependentDenseOnePointEdges IndependentGramMasterObstructions
open ChallengerDefinitions ArithmeticSpecialisations
open AffineCorrelationSectorGPRib AffinePrimePowerStrippingV31
open AffinePrimePowerNativeBoundV32 AffineSingularSeriesPositivityV33
open AffineSingularSeriesConvergenceV34 CofinalPositiveCorrelation
open FinitePoissonMasterWindowEdges NativeCayleyMinimalAX

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
A packed coordinate with a finite wrong limiting value forces a persistent
positive energy floor. In the actual affine sector, failure of a cofinal
prime-pattern tail implies the normalized correlation tends to zero by
prime-power stripping. Since its eligible singular series is positive,
the failure forces a strictly positive Gram-energy obstruction.
-/

theorem encodedMass_injective (n : ℕ) :
    Function.Injective (encodedMass n) := by
  intro x y he
  have hs := congrArg (fun u : ℝ => u/dyadicWeight n-1) he
  simp only [encodedMass_readout] at hs
  simpa only [unsquash_squash] using congrArg unsquash hs

theorem WRONG_COORDINATE_LIMIT_FORCES_ENERGY_FLOOR
    (M : HausdorffMomentData) (cut : ℕ → ℕ)
    (hc : Tendsto cut atTop atTop) (n : ℕ) (c : ℝ)
    (hlim : Tendsto (fun r => packedMoment M r n) atTop (𝓝 c)) :
    ∀ᶠ r : ℕ in atTop,
      (encodedMass n c - encodedMass n (packedTarget M n))^2/8 ≤
        packedGramEnergy M cut r := by
  let d : ℝ := |encodedMass n c - encodedMass n (packedTarget M n)|
  by_cases hd : d = 0
  · have hzero : (encodedMass n c - encodedMass n (packedTarget M n))^2 = 0 := by
      have hh := abs_eq_zero.mp hd
      rw [hh]
      norm_num
    filter_upwards with r
    rw [hzero, zero_div]
    exact IndependentMovingGramRoot.movingGramEnergy_nonneg cut (packedMoment M) (packedTarget M) r
  · have hd0 : 0 < d := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd)
    have hmass := (ENCODED_MASS_CONVERGENCE_IFF n (fun r => packedMoment M r n) c).mpr hlim
    obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp hmass) (d/2) (by linarith)
    filter_upwards [eventually_ge_atTop R, (tendsto_atTop.1 hc) (n+1)] with r hr hcut
    have hh := hR r hr
    rw [Real.dist_eq] at hh
    let x := encodedMass n (packedMoment M r n)
    let t := encodedMass n (packedTarget M n)
    let z := encodedMass n c
    change |x-z| < d/2 at hh
    have htri := abs_add_le (z-x) (x-t)
    rw [show z-x+(x-t) = z-t by ring, abs_sub_comm z x] at htri
    change d ≤ |x-z| + |x-t| at htri
    have hl : d/2 ≤ |x-t| := by linarith
    have hsq := mul_le_mul hl hl (by linarith : 0 ≤ d/2) (abs_nonneg (x-t))
    have hE := packed_mass_sq_le_energy M cut r n (by omega)
    change (x-t)^2 ≤ 2*packedGramEnergy M cut r at hE
    have hdSq : d^2 = (z-t)^2 := sq_abs _
    change (z-t)^2/8 ≤ _
    nlinarith only [hsq, sq_abs (x-t), hdSq, hE]

theorem WRONG_COORDINATE_LIMIT_PERSISTENT_OBSTRUCTION
    (M : HausdorffMomentData) (cut : ℕ → ℕ)
    (hc : Tendsto cut atTop atTop) (n : ℕ) (c : ℝ)
    (hlim : Tendsto (fun r => packedMoment M r n) atTop (𝓝 c))
    (hne : c ≠ packedTarget M n) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ r : ℕ in atTop, B ≤ packedGramEnergy M cut r := by
  have hm : encodedMass n c - encodedMass n (packedTarget M n) ≠ 0 :=
    sub_ne_zero.mpr (fun he => hne (encodedMass_injective n he))
  refine ⟨(encodedMass n c - encodedMass n (packedTarget M n))^2/8, ?_, ?_⟩
  · exact div_pos (sq_pos_of_ne_zero hm) (by norm_num)
  · exact WRONG_COORDINATE_LIMIT_FORCES_ENERGY_FLOOR M cut hc n c hlim

/-- Literal normalized affine correlation is zero in the limit when all
actual prime patterns are absent beyond one fixed threshold. -/
theorem NO_AFFINE_TAIL_FORCES_ZERO_CORRELATION
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes)
    (R : ℕ) (hNo : ∀ n : ℕ, R ≤ n → ¬ S.PrimePatternAt n) :
    Tendsto (fun X => S.weightedCorrelation X / (X : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun X : ℕ => affinePrimePatternMass S 1 R / (X : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => affinePrimePatternMass S 1 R)
      atTop (𝓝 (affinePrimePatternMass S 1 R))).div_atTop tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun X : ℕ => affinePrimePatternMass S 1 X / (X : ℝ)) atTop (𝓝 0) := by
    apply ht.congr'
    filter_upwards [eventually_ge_atTop R] with X hX
    rw [primePatternMass_constant_of_no_tail S R X hX hNo]
  have hcont := NATIVE_AFFINE_CONTAMINATION_VANISHES S hSlopes
  have heq : (fun X : ℕ => S.weightedCorrelation X / (X : ℝ)) =
      (fun X : ℕ => affinePrimePatternMass S 1 X / (X : ℝ) +
        affinePrimePowerContamination S 1 X / (X : ℝ)) := by
    funext X
    change affineTailWeightedMass S 1 X / (X : ℝ) = _
    rw [affineTailWeightedMass_decomposition, add_div]
  rw [heq]
  simpa only [add_zero] using hp.add hcont

theorem AFFINE_TAIL_FAILURE_PERSISTENT_GRAM_FLOOR
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (cut : ℕ → ℕ)
    (hc : Tendsto cut atTop atTop) (hs : AffineSingularSeriesSector)
    (S : FiniteAffineSystem) (hS : S.Eligible)
    (R : ℕ) (hNo : ∀ n : ℕ, R ≤ n → ¬ S.PrimePatternAt n) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ r : ℕ in atTop,
      B ≤ packedGramEnergy (globalRepairedTower U AX P) cut r := by
  have hlim : Tendsto (fun r => packedMoment (globalRepairedTower U AX P) r
      (packedAffineIndex S)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [packedAffineValue U AX P S hS] using
      NO_AFFINE_TAIL_FORCES_ZERO_CORRELATION S hS.2.1 R hNo
  have hpos : 0 < S.singularSeries :=
    ELIGIBLE_SINGULAR_SERIES_POS_OF_CONVERGENCE S hS.2.2 (hs S hS)
  apply WRONG_COORDINATE_LIMIT_PERSISTENT_OBSTRUCTION _ cut hc
    (packedAffineIndex S) 0 hlim
  rw [packedAffineTarget U AX P S hS]
  exact ne_of_lt hpos

theorem NOT_DICKSON_FORCES_PERSISTENT_GRAM_FLOOR
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (cut : ℕ → ℕ)
    (hc : Tendsto cut atTop atTop) (hs : AffineSingularSeriesSector)
    (hFail : ¬ FiniteAffineSystem.DicksonConjecture) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ r : ℕ in atTop,
      B ≤ packedGramEnergy (globalRepairedTower U AX P) cut r := by
  classical
  have hex : ∃ S : FiniteAffineSystem, S.Eligible ∧
      ∃ R : ℕ, ∀ n : ℕ, R ≤ n → ¬ S.PrimePatternAt n := by
    by_contra hn
    apply hFail
    intro S hS R
    by_contra hNo
    exact hn ⟨S, hS, R, fun n hnR hp => hNo ⟨n, hnR, hp⟩⟩
  obtain ⟨S, hS, R, hNo⟩ := hex
  exact AFFINE_TAIL_FAILURE_PERSISTENT_GRAM_FLOOR U AX P cut hc hs S hS R hNo

theorem NATIVE_CAYLEY_NOT_DICKSON_FORCES_GRAM_FLOOR
    (U : UniversalCompletedLFamily) (P : ApproximateSharpPresentation)
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (hFail : ¬ FiniteAffineSystem.DicksonConjecture) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ r : ℕ in atTop,
      B ≤ packedGramEnergy (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P) cut r :=
  NOT_DICKSON_FORCES_PERSISTENT_GRAM_FLOOR U NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    P cut hc NATIVE_AFFINE_SINGULAR_SERIES_SECTOR hFail

#print axioms WRONG_COORDINATE_LIMIT_FORCES_ENERGY_FLOOR
#print axioms NO_AFFINE_TAIL_FORCES_ZERO_CORRELATION
#print axioms NATIVE_CAYLEY_NOT_DICKSON_FORCES_GRAM_FLOOR

end MasterPackage.IndependentAffineGramObstruction
