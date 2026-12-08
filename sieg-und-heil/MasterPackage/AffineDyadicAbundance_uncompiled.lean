import MasterPackage.AffinePrimePowerNativeBoundV32

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.AffineDyadicAbundance_uncompiled

open ChallengerDefinitions
open ArithmeticSpecialisations
open AffinePrimePowerStrippingV31
open AffinePrimePowerNativeBoundV32

/-! UNCOMPILED. A fixed positive normalized affine correlation yields
quantitative lower bounds for the actual unweighted prime-pattern count
in EVERY sufficiently late dyadic interval. No uniformity over systems
or moving shifts is asserted. The native V32 stripping lemma is reused. -/

/-- A finite interval split, including its endpoint conventions. -/
theorem sum_Icc_one_split (f : ℕ → ℝ) (X Y : ℕ) (hXY : X ≤ Y) :
    (∑ n ∈ Finset.Icc 1 Y, f n) =
      (∑ n ∈ Finset.Icc 1 X, f n) +
        ∑ n ∈ Finset.Icc (X + 1) Y, f n := by
  have hd : Disjoint (Finset.Icc 1 X) (Finset.Icc (X + 1) Y) := by
    apply Finset.disjoint_left.mpr
    intro n ha hb
    have ha' := Finset.mem_Icc.mp ha
    have hb' := Finset.mem_Icc.mp hb
    omega
  have hu : Finset.Icc 1 X ∪ Finset.Icc (X + 1) Y = Finset.Icc 1 Y := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  rw [← hu, Finset.sum_union hd]

theorem primePatternMass_split (S : FiniteAffineSystem) (X Y : ℕ)
    (hXY : X ≤ Y) :
    affinePrimePatternMass S 1 Y =
      affinePrimePatternMass S 1 X + affinePrimePatternMass S (X + 1) Y := by
  classical
  unfold affinePrimePatternMass
  exact sum_Icc_one_split
    (fun n => if S.PrimePatternAt n then S.mangoldtProduct n else 0)
    X Y hXY

/-- Prefix convergence, not a local asymptotic assumption, controls a
dyadic block. The error budget is sigma/8 at both endpoints. -/
theorem EVENTUAL_DYADIC_PRIME_MASS_LOWER
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes) {σ : ℝ}
    (hσ : 0 < σ)
    (hCorr : Tendsto (fun X : ℕ => S.weightedCorrelation X / (X : ℝ))
      atTop (𝓝 σ)) :
    ∃ K : ℕ, ∀ X : ℕ, K ≤ X →
      σ / 2 * (X : ℝ) ≤ affinePrimePatternMass S (X + 1) (2 * X) := by
  have hP := primePatternMass_normalized_limit S hSlopes hCorr
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hP)
    (σ / 8) (by linarith)
  refine ⟨max K 1, ?_⟩
  intro X hX
  have hKX : K ≤ X := (le_max_left K 1).trans hX
  have hX1 : 1 ≤ X := (le_max_right K 1).trans hX
  have hX2 : X ≤ 2 * X := by omega
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hy : 0 < ((2 * X : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * X by omega)
  have hd1 := hK X hKX
  have hd2 := hK (2 * X) (hKX.trans hX2)
  rw [Real.dist_eq] at hd1 hd2
  have hupper : affinePrimePatternMass S 1 X / (X : ℝ) < σ + σ / 8 := by
    have hh := (abs_lt.mp hd1).2
    linarith
  have hlower : σ - σ / 8 <
      affinePrimePatternMass S 1 (2 * X) / ((2 * X : ℕ) : ℝ) := by
    have hh := (abs_lt.mp hd2).1
    linarith
  have hu := (div_lt_iff₀ hx).mp hupper
  have hl := (lt_div_iff₀ hy).mp hlower
  push_cast at hl
  have hsplit := primePatternMass_split S X (2 * X) hX2
  have hs : 0 ≤ σ * (X : ℝ) := mul_nonneg hσ.le hx.le
  nlinarith only [hu, hl, hsplit, hs]

/-- Every prime-pattern term is bounded by the product of k equal
bounds, hence weighted mass is at most literal count times B^k. -/
theorem primePatternMass_le_count_mul_pow
    (S : FiniteAffineSystem) (R X : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hBound : ∀ n ∈ Finset.Icc R X, S.PrimePatternAt n →
      ∀ L ∈ S.forms, ArithmeticFunction.vonMangoldt (L.eval n) ≤ B) :
    affinePrimePatternMass S R X ≤
      (affineTailPrimePatternCount S R X : ℝ) * B ^ S.forms.card := by
  classical
  unfold affinePrimePatternMass affineTailPrimePatternCount
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ _n ∈ (Finset.Icc R X).filter (fun n => S.PrimePatternAt n),
        B ^ S.forms.card := by
      apply Finset.sum_le_sum
      intro n hn
      have h := Finset.mem_filter.mp hn
      unfold FiniteAffineSystem.mangoldtProduct
      calc
        _ ≤ ∏ L ∈ S.forms, B := by
          apply Finset.prod_le_prod
          · intro L hL
            exact ArithmeticFunction.vonMangoldt_nonneg
          · intro L hL
            exact hBound n h.1 h.2 L hL
        _ = B ^ S.forms.card := by rw [Finset.prod_const]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- At sufficiently large X, every affine form evaluated through 2X
is at most X^2. Therefore its Mangoldt weight is at most 2 log X
at any actual simultaneous-prime point. -/
theorem dyadic_prime_factor_le_two_log
    (S : FiniteAffineSystem) (X n : ℕ)
    (hX : 3 * affineEnvelopeCoefficient S ≤ X)
    (hX2 : 2 ≤ X) (hn : n ≤ 2 * X)
    (hPrime : S.PrimePatternAt n)
    (L : AffineForm) (hL : L ∈ S.forms) :
    ArithmeticFunction.vonMangoldt (L.eval n) ≤ 2 * Real.log (X : ℝ) := by
  let A := affineEnvelopeCoefficient S
  have hA : 0 < A := affineEnvelopeCoefficient_pos S
  have hAenv : L.eval n ≤ A * (2 * X + 1) :=
    affine_eval_le_envelope S L hL n (2 * X) hn
  have hleft : A * (2 * X + 1) ≤ A * (3 * X) :=
    Nat.mul_le_mul_left A (by omega)
  have hright : A * (3 * X) ≤ X * X := by
    rw [← Nat.mul_assoc, Nat.mul_comm A 3]
    exact Nat.mul_le_mul_right X hX
  have hval : L.eval n ≤ X * X := hAenv.trans (hleft.trans hright)
  have hp := hPrime L hL
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hv : 0 < (L.eval n : ℝ) := by exact_mod_cast hp.pos
  have hvr : (L.eval n : ℝ) ≤ (X : ℝ) * (X : ℝ) := by
    exact_mod_cast hval
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
  calc
    _ ≤ Real.log ((X : ℝ) * (X : ℝ)) := Real.log_le_log hv hvr
    _ = 2 * Real.log (X : ℝ) := by
      rw [Real.log_mul hx.ne' hx.ne']
      ring

/-- Explicit unweighted dyadic lower bound. The factor 2 in the logarithm
is a convenient uniform envelope for each fixed affine system. -/
theorem AFFINE_CORRELATION_TO_DYADIC_ABUNDANCE
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes) {σ : ℝ}
    (hσ : 0 < σ)
    (hCorr : Tendsto (fun X : ℕ => S.weightedCorrelation X / (X : ℝ))
      atTop (𝓝 σ)) :
    ∃ K : ℕ, ∀ X : ℕ, K ≤ X →
      (σ / 2 * (X : ℝ)) / ((2 * Real.log (X : ℝ)) ^ S.forms.card) ≤
        (affineTailPrimePatternCount S (X + 1) (2 * X) : ℝ) := by
  obtain ⟨K, hK⟩ := EVENTUAL_DYADIC_PRIME_MASS_LOWER S hSlopes hσ hCorr
  let M := max 2 (3 * affineEnvelopeCoefficient S)
  refine ⟨max K M, ?_⟩
  intro X hX
  have hKX : K ≤ X := (le_max_left K M).trans hX
  have hMX : M ≤ X := (le_max_right K M).trans hX
  have hX2 : 2 ≤ X := (le_max_left 2 (3 * affineEnvelopeCoefficient S)).trans hMX
  have hXA : 3 * affineEnvelopeCoefficient S ≤ X :=
    (le_max_right 2 (3 * affineEnvelopeCoefficient S)).trans hMX
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast
    (show 1 < X by omega))
  have hB : 0 < 2 * Real.log (X : ℝ) := by positivity
  have hcount := primePatternMass_le_count_mul_pow S (X + 1) (2 * X)
    (2 * Real.log (X : ℝ)) hB.le (by
      intro n hn hp L hL
      exact dyadic_prime_factor_le_two_log S X n hXA hX2
        (Finset.mem_Icc.mp hn).2 hp L hL)
  exact (div_le_iff₀ (pow_pos hB _)).mpr ((hK X hKX).trans hcount)

/-- In particular, one actual prime pattern exists in every late dyadic
window; this is stronger than cofinal existence. -/
theorem AFFINE_CORRELATION_TO_EVENTUAL_DYADIC_HIT
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes) {σ : ℝ}
    (hσ : 0 < σ)
    (hCorr : Tendsto (fun X : ℕ => S.weightedCorrelation X / (X : ℝ))
      atTop (𝓝 σ)) :
    ∃ K : ℕ, ∀ X : ℕ, K ≤ X →
      ∃ n : ℕ, X < n ∧ n ≤ 2 * X ∧ S.PrimePatternAt n := by
  classical
  obtain ⟨K, hK⟩ := AFFINE_CORRELATION_TO_DYADIC_ABUNDANCE S hSlopes hσ hCorr
  refine ⟨max K 2, ?_⟩
  intro X hX
  have hX2 : 2 ≤ X := (le_max_right K 2).trans hX
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast
    (show 1 < X by omega))
  have hp : 0 < (σ / 2 * (X : ℝ)) /
      ((2 * Real.log (X : ℝ)) ^ S.forms.card) := by positivity
  have hc : 0 < (affineTailPrimePatternCount S (X + 1) (2 * X) : ℝ) :=
    hp.trans_le (hK X ((le_max_left K 2).trans hX))
  have hcNat : 0 < affineTailPrimePatternCount S (X + 1) (2 * X) := by
    exact_mod_cast hc
  unfold affineTailPrimePatternCount at hcNat
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hcNat
  have hm := Finset.mem_filter.mp hn
  have hi := Finset.mem_Icc.mp hm.1
  exact ⟨n, by omega, hi.2, hm.2⟩

#print axioms EVENTUAL_DYADIC_PRIME_MASS_LOWER
#print axioms AFFINE_CORRELATION_TO_DYADIC_ABUNDANCE
#print axioms AFFINE_CORRELATION_TO_EVENTUAL_DYADIC_HIT

end MasterPackage.AffineDyadicAbundance_uncompiled
