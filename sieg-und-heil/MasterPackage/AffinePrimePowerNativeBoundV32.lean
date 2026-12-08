import MasterPackage.ReducedCanonicalGPMasterV31

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.AffinePrimePowerNativeBoundV32

open ChallengerDefinitions
open ArithmeticSpecialisations
open AffineTailTwinReductionV30
open AffinePrimePowerStrippingV31

attribute [local instance] Classical.propDecidable

/-!
# V32: native affine prime-power stripping

For a fixed finite positive-slope affine system S with k forms, let Y
bound every evaluated form on [1,X]. The contamination C_S(X) is
nonnegative and bounded by

  C_S(X) <= k * (log Y)^(k-1) * (psi(Y)-theta(Y))
          <= k * (log Y)^(k-1) * C * sqrt(Y).

Indeed, at every non-prime pattern one offending coordinate can be
retained and the other k-1 Mangoldt factors bounded by log Y.
Positive slopes make each coordinate injective. The sum over that
coordinate is therefore bounded by the ordinary higher-prime-power
Mangoldt mass. For fixed S, Y = A*(X+1) suffices, and the bound is o(X).

This is elementary arithmetic, independent of RH, AHVRPNT and the
two-point conjecture. The weighted correlation limit is still an input.
The positivity of the literal singular series is deliberately kept
separate: Multipliable alone does not assert a nonzero product.

Status: source candidate, not native-checked.
-/

/-- Mangoldt weight supported off the ordinary primes. -/
def higherPowerWeight (n : ℕ) : ℝ :=
  if n.Prime then 0 else ArithmeticFunction.vonMangoldt n

theorem higherPowerWeight_nonneg (n : ℕ) : 0 ≤ higherPowerWeight n := by
  unfold higherPowerWeight
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

def higherPowerMass (Y : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 Y, higherPowerWeight n

/-- Literal finite sum, not a new estimate provider. -/
theorem higherPowerMass_eq_chebyshev (Y : ℕ) :
    higherPowerMass Y =
      Chebyshev.psi (Y : ℝ) - Chebyshev.theta (Y : ℝ) := by
  classical
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast,
    Finset.sum_filter]
  unfold higherPowerMass
  apply Finset.sum_congr rfl
  intro n _hn
  by_cases hp : n.Prime <;> simp [higherPowerWeight, hp]

/-- Import the unconditional square-root Chebyshev remainder. -/
theorem higherPowerMass_sqrt_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ,
      higherPowerMass Y ≤ C * Real.sqrt (Y : ℝ) := by
  obtain ⟨c, hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨|c| + 1, by positivity, ?_⟩
  intro Y
  rw [higherPowerMass_eq_chebyshev]
  exact (hc (Y : ℝ)).trans
    (mul_le_mul_of_nonneg_right
      (by linarith [le_abs_self c]) (Real.sqrt_nonneg _))

/-- A positive-slope affine form cannot count one proper prime power twice. -/
theorem affine_eval_injective (L : AffineForm) (hL : 0 < L.slope) :
    Function.Injective L.eval := by
  intro a b hab
  unfold AffineForm.eval at hab
  exact Nat.eq_of_mul_eq_mul_left hL (Nat.add_right_cancel hab)

theorem affine_higherPowerWeight_sum_le
    (L : AffineForm) (hL : 0 < L.slope) (X Y : ℕ)
    (hBound : ∀ n ∈ Finset.Icc 1 X, L.eval n ≤ Y) :
    (∑ n ∈ Finset.Icc 1 X, higherPowerWeight (L.eval n)) ≤
      higherPowerMass Y := by
  classical
  have hinj := affine_eval_injective L hL
  have hsub : (Finset.Icc 1 X).image L.eval ⊆ Finset.Ioc 0 Y := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    have hnpos : 0 < n := by
      have := (Finset.mem_Icc.mp hn).1
      omega
    have hmul := Nat.mul_pos hL hnpos
    apply Finset.mem_Ioc.mpr
    refine ⟨?_, hBound n hn⟩
    unfold AffineForm.eval
    omega
  calc
    _ = ∑ m ∈ (Finset.Icc 1 X).image L.eval, higherPowerWeight m :=
      (Finset.sum_image hinj.injOn).symm
    _ ≤ higherPowerMass Y := by
      unfold higherPowerMass
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun m _ _ => higherPowerWeight_nonneg m)

/-- The literal Mangoldt product is nonnegative. -/
theorem mangoldtProduct_nonneg (S : FiniteAffineSystem) (n : ℕ) :
    0 ≤ S.mangoldtProduct n := by
  unfold FiniteAffineSystem.mangoldtProduct
  exact Finset.prod_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)

/-- At an actual simultaneous-prime point every factor is positive. -/
theorem mangoldtProduct_pos_of_pattern
    (S : FiniteAffineSystem) (n : ℕ) (h : S.PrimePatternAt n) :
    0 < S.mangoldtProduct n := by
  unfold FiniteAffineSystem.mangoldtProduct
  apply Finset.prod_pos
  intro L hL
  have hp := h L hL
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
  exact hp.log_pos

theorem affinePrimePowerContamination_nonneg
    (S : FiniteAffineSystem) (R X : ℕ) :
    0 ≤ affinePrimePowerContamination S R X := by
  classical
  unfold affinePrimePowerContamination
  apply Finset.sum_nonneg
  intro n _hn
  split_ifs
  · exact le_rfl
  · exact mangoldtProduct_nonneg S n

/-- A single offending coordinate controls the non-prime product. -/
theorem contaminationTerm_le_coordinate_sum
    (S : FiniteAffineSystem) (n : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hBound : ∀ L ∈ S.forms, ArithmeticFunction.vonMangoldt (L.eval n) ≤ B) :
    (if S.PrimePatternAt n then 0 else S.mangoldtProduct n) ≤
      B ^ (S.forms.card - 1) *
        (∑ L ∈ S.forms, higherPowerWeight (L.eval n)) := by
  classical
  by_cases h : S.PrimePatternAt n
  · rw [if_pos h]
    exact mul_nonneg (pow_nonneg hB _)
      (Finset.sum_nonneg (fun L _ => higherPowerWeight_nonneg (L.eval n)))
  · rw [if_neg h]
    unfold FiniteAffineSystem.PrimePatternAt at h
    push_neg at h
    obtain ⟨L, hL, hnprime⟩ := h
    have hprod :
        (∏ K ∈ S.forms.erase L, ArithmeticFunction.vonMangoldt (K.eval n)) ≤
          B ^ (S.forms.card - 1) := by
      calc
        _ ≤ ∏ K ∈ S.forms.erase L, B :=
          Finset.prod_le_prod
            (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
            (fun K hK => hBound K (Finset.mem_of_mem_erase hK))
        _ = B ^ (S.forms.card - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem hL]
    have hsingle : higherPowerWeight (L.eval n) ≤
        ∑ K ∈ S.forms, higherPowerWeight (K.eval n) :=
      Finset.single_le_sum (fun K _ => higherPowerWeight_nonneg (K.eval n)) hL
    calc
      S.mangoldtProduct n =
          (∏ K ∈ S.forms.erase L, ArithmeticFunction.vonMangoldt (K.eval n)) *
            ArithmeticFunction.vonMangoldt (L.eval n) := by
        unfold FiniteAffineSystem.mangoldtProduct
        exact (Finset.prod_erase_mul _ _ hL).symm
      _ ≤ B ^ (S.forms.card - 1) *
          ArithmeticFunction.vonMangoldt (L.eval n) :=
        mul_le_mul_of_nonneg_right hprod ArithmeticFunction.vonMangoldt_nonneg
      _ = B ^ (S.forms.card - 1) * higherPowerWeight (L.eval n) := by
        simp [higherPowerWeight, hnprime]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsingle (pow_nonneg hB _)

/-- Finite native bound, uniform in the system and cutoff after choosing Y. -/
theorem NATIVE_AFFINE_CONTAMINATION_FINITE_BOUND :
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : FiniteAffineSystem) (X Y : ℕ), S.PositiveSlopes → 1 ≤ Y →
        (∀ L ∈ S.forms, ∀ n ∈ Finset.Icc 1 X, L.eval n ≤ Y) →
        affinePrimePowerContamination S 1 X ≤
          (Real.log (Y : ℝ)) ^ (S.forms.card - 1) *
            ((S.forms.card : ℝ) * (C * Real.sqrt (Y : ℝ))) := by
  classical
  obtain ⟨C, hC, hMass⟩ := higherPowerMass_sqrt_bound
  refine ⟨C, hC, ?_⟩
  intro S X Y hSlopes hY hBound
  have hlog : 0 ≤ Real.log (Y : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hY)
  have hterm (n : ℕ) (hn : n ∈ Finset.Icc 1 X)
      (L : AffineForm) (hL : L ∈ S.forms) :
      ArithmeticFunction.vonMangoldt (L.eval n) ≤ Real.log (Y : ℝ) := by
    have hnpos : 0 < n := by
      have := (Finset.mem_Icc.mp hn).1
      omega
    have hev : 0 < L.eval n := by
      have hm := Nat.mul_pos (hSlopes L hL) hnpos
      unfold AffineForm.eval
      omega
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast hev) (by exact_mod_cast hBound L hL n hn))
  unfold affinePrimePowerContamination
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 X,
        (Real.log (Y : ℝ)) ^ (S.forms.card - 1) *
          (∑ L ∈ S.forms, higherPowerWeight (L.eval n)) := by
      apply Finset.sum_le_sum
      intro n hn
      exact contaminationTerm_le_coordinate_sum S n _ hlog (hterm n hn)
    _ = (Real.log (Y : ℝ)) ^ (S.forms.card - 1) *
        (∑ L ∈ S.forms, ∑ n ∈ Finset.Icc 1 X, higherPowerWeight (L.eval n)) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (Real.log (Y : ℝ)) ^ (S.forms.card - 1) *
        (∑ _L ∈ S.forms, C * Real.sqrt (Y : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hlog _)
      apply Finset.sum_le_sum
      intro L hL
      exact (affine_higherPowerWeight_sum_le L (hSlopes L hL) X Y
        (hBound L hL)).trans (hMass Y)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- A fixed finite system has a single linear upper envelope. -/
def affineEnvelopeCoefficient (S : FiniteAffineSystem) : ℕ :=
  1 + ∑ L ∈ S.forms, (L.slope + L.intercept)

theorem affineEnvelopeCoefficient_pos (S : FiniteAffineSystem) :
    0 < affineEnvelopeCoefficient S := by
  unfold affineEnvelopeCoefficient
  omega

theorem affine_eval_le_envelope (S : FiniteAffineSystem)
    (L : AffineForm) (hL : L ∈ S.forms) (n X : ℕ) (hn : n ≤ X) :
    L.eval n ≤ affineEnvelopeCoefficient S * (X + 1) := by
  have hs : L.slope + L.intercept ≤
      ∑ K ∈ S.forms, (K.slope + K.intercept) := by
    exact Finset.single_le_sum
      (f := fun K : AffineForm => K.slope + K.intercept)
      (fun K _ => Nat.zero_le (K.slope + K.intercept)) hL
  have hc : L.slope + L.intercept ≤ affineEnvelopeCoefficient S := by
    unfold affineEnvelopeCoefficient
    omega
  have hn1 : n ≤ X + 1 := by omega
  have hOne : 1 ≤ X + 1 := by omega
  unfold AffineForm.eval
  calc
    _ ≤ L.slope * (X + 1) + L.intercept * (X + 1) := by
      exact Nat.add_le_add
        (Nat.mul_le_mul_left L.slope hn1)
        (by simpa using Nat.mul_le_mul_left L.intercept hOne)
    _ = (L.slope + L.intercept) * (X + 1) := by rw [Nat.add_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hc

/-- The higher-prime-power contamination is o(X) for every fixed positive-slope system. -/
theorem NATIVE_AFFINE_CONTAMINATION_VANISHES
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes) :
    Tendsto (fun X : ℕ => affinePrimePowerContamination S 1 X / (X : ℝ))
      atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨C, hC, hBound⟩ := NATIVE_AFFINE_CONTAMINATION_FINITE_BOUND
  let A := affineEnvelopeCoefficient S
  let k := S.forms.card - 1
  let D : ℝ := (S.forms.card : ℝ) * C
  let Y : ℕ → ℕ := fun X => A * (X + 1)
  have hA : 0 < A := affineEnvelopeCoefficient_pos S
  have hAr : 0 < (A : ℝ) := by exact_mod_cast hA
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hYle (X : ℕ) : X ≤ Y X := by
    have hh := Nat.mul_le_mul_right (X + 1) (show 1 ≤ A by omega)
    dsimp [Y]
    simp only [one_mul] at hh
    omega
  have hY1 (X : ℕ) : 1 ≤ Y X := by
    dsimp [Y]
    exact Nat.mul_pos hA (by omega)
  have hY : Tendsto (fun X : ℕ => (Y X : ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨N, hN⟩ := exists_nat_ge b
    exact eventually_atTop.2 ⟨N, fun X hX =>
      hN.trans (by exact_mod_cast (hX.trans (hYle X)))⟩
  apply Metric.tendsto_atTop.2
  intro ε hε
  let η : ℝ := ε / (4 * (A : ℝ) * (D + 1))
  have hden : 0 < 4 * (A : ℝ) * (D + 1) := by positivity
  have hη : 0 < η := div_pos hε hden
  have hlogSmall : ∀ᶠ y : ℝ in atTop,
      ‖Real.log y ^ (k : ℝ)‖ ≤ η * ‖y ^ (1 / 2 : ℝ)‖ :=
    (_root_.isLittleO_log_rpow_rpow_atTop (s := (1 / 2 : ℝ)) (k : ℝ)
      (by norm_num)).bound hη
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hY.eventually hlogSmall)
  refine ⟨max N 1, ?_⟩
  intro X hX
  have hx1 : 1 ≤ X := (le_max_right _ _).trans hX
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hx1r : (1 : ℝ) ≤ X := by exact_mod_cast hx1
  have hy0 : 0 ≤ (Y X : ℝ) := by positivity
  have hylog : 0 ≤ Real.log (Y X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hY1 X)
  have hp := hN X ((le_max_left _ _).trans hX)
  have hp' : (Real.log (Y X : ℝ)) ^ k ≤ η * Real.sqrt (Y X : ℝ) := by
    change ‖Real.log (Y X : ℝ) ^ (k : ℝ)‖ ≤
      η * ‖(Y X : ℝ) ^ (1 / 2 : ℝ)‖ at hp
    rw [Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hylog _),
      abs_of_nonneg (Real.sqrt_nonneg _)] at hp
    exact hp
  have hyupper : (Y X : ℝ) ≤ 2 * (A : ℝ) * (X : ℝ) := by
    calc
      _ = (A : ℝ) * ((X : ℝ) + 1) := by simp [Y]
      _ ≤ (A : ℝ) * (2 * (X : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hAr.le
      _ = _ := by ring
  have hmass : affinePrimePowerContamination S 1 X ≤
      η * (D * (Y X : ℝ)) := by
    calc
      _ ≤ (Real.log (Y X : ℝ)) ^ k * (D * Real.sqrt (Y X : ℝ)) := by
        have hb := hBound S X (Y X) hSlopes (hY1 X)
          (fun L hL n hn => affine_eval_le_envelope S L hL n X
            (Finset.mem_Icc.mp hn).2)
        simpa [k, D, mul_assoc] using hb
      _ ≤ (η * Real.sqrt (Y X : ℝ)) * (D * Real.sqrt (Y X : ℝ)) :=
        mul_le_mul_of_nonneg_right hp' (mul_nonneg hD (Real.sqrt_nonneg _))
      _ = η * (D * (Y X : ℝ)) := by
        rw [show (η * Real.sqrt (Y X : ℝ)) * (D * Real.sqrt (Y X : ℝ)) =
          η * (D * (Real.sqrt (Y X : ℝ))^2) by ring, Real.sq_sqrt hy0]
  have hratio : affinePrimePowerContamination S 1 X / (X : ℝ) ≤
      η * (D * (2 * (A : ℝ))) := by
    apply (div_le_iff₀ hx).2
    calc
      _ ≤ η * (D * (Y X : ℝ)) := hmass
      _ ≤ η * (D * (2 * (A : ℝ) * (X : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hyupper hD) hη.le
      _ = _ := by ring
  have hcoef : D * (2 * (A : ℝ)) < 4 * (A : ℝ) * (D + 1) := by
    nlinarith [mul_nonneg hAr.le hD]
  have hsmall : η * (D * (2 * (A : ℝ))) < ε := by
    dsimp [η]
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ hden).2 (mul_lt_mul_of_pos_left hcoef hε)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (div_nonneg (affinePrimePowerContamination_nonneg S 1 X) hx.le)]
  exact hratio.trans_lt hsmall

/-- Positive normalized correlation transfers to the literal prime-only mass. -/
theorem primePatternMass_normalized_limit
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes) {σ : ℝ}
    (hCorr : Tendsto (fun X : ℕ => S.weightedCorrelation X / (X : ℝ))
      atTop (𝓝 σ)) :
    Tendsto (fun X : ℕ => affinePrimePatternMass S 1 X / (X : ℝ))
      atTop (𝓝 σ) := by
  have heq :
      (fun X : ℕ => S.weightedCorrelation X / (X : ℝ) -
        affinePrimePowerContamination S 1 X / (X : ℝ)) =
      (fun X : ℕ => affinePrimePatternMass S 1 X / (X : ℝ)) := by
    funext X
    rw [← sub_div]
    change (affineTailWeightedMass S 1 X -
      affinePrimePowerContamination S 1 X) / (X : ℝ) = _
    rw [affineTailWeightedMass_decomposition]
    ring
  rw [← heq]
  simpa only [sub_zero] using hCorr.sub
    (NATIVE_AFFINE_CONTAMINATION_VANISHES S hSlopes)

/-- A positive normalized correlation forces cofinal actual prime patterns. -/
theorem POSITIVE_CORRELATION_TO_COFINAL_PATTERN
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes) {σ : ℝ}
    (hσ : 0 < σ)
    (hCorr : Tendsto (fun X : ℕ => S.weightedCorrelation X / (X : ℝ))
      atTop (𝓝 σ)) :
    ∀ R : ℕ, ∃ n : ℕ, R ≤ n ∧ S.PrimePatternAt n := by
  classical
  intro R
  by_contra hNo
  push_neg at hNo
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
    (primePatternMass_normalized_limit S hSlopes hCorr)) (σ / 2) (by linarith)
  obtain ⟨M, hM⟩ := exists_nat_gt
    (2 * affinePrimePatternMass S 1 R / σ)
  let X := max N (max R (M + 1))
  have hNX : N ≤ X := le_max_left _ _
  have hRX : R ≤ X := (le_max_left _ _).trans (le_max_right _ _)
  have hMX : M + 1 ≤ X := (le_max_right _ _).trans (le_max_right _ _)
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hprefix : affinePrimePatternMass S 1 X =
      affinePrimePatternMass S 1 R := by
    unfold affinePrimePatternMass
    symm
    apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hRX)
    intro n hn hnot
    have hRn : R ≤ n := by
      simp only [Finset.mem_Icc] at hn hnot
      omega
    simp [hNo n hRn]
  have hd := hN X hNX
  rw [hprefix, Real.dist_eq] at hd
  have hlower : σ / 2 < affinePrimePatternMass S 1 R / (X : ℝ) := by
    have h := (abs_lt.mp hd).1
    linarith
  have hl := (lt_div_iff₀ hx).mp hlower
  have hm : 2 * affinePrimePatternMass S 1 R / σ < (X : ℝ) :=
    hM.trans_le (by exact_mod_cast (show M ≤ X by omega))
  have hu := (div_lt_iff₀ hσ).mp hm
  nlinarith only [hl, hu]

/-- An actual simultaneous-prime hit gives strict contamination domination. -/
theorem domination_of_prime_pattern
    (S : FiniteAffineSystem) (R X n : ℕ)
    (hRn : R ≤ n) (hnX : n ≤ X) (h : S.PrimePatternAt n) :
    affinePrimePowerContamination S R X < affineTailWeightedMass S R X := by
  classical
  have hpos : 0 < affinePrimePatternMass S R X := by
    let w : ℕ → ℝ := fun m =>
      if S.PrimePatternAt m then S.mangoldtProduct m else 0
    change 0 < ∑ m ∈ Finset.Icc R X, w m
    have hw (m : ℕ) : 0 ≤ w m := by
      dsimp [w]
      by_cases hm : S.PrimePatternAt m
      · simp [hm, mangoldtProduct_nonneg S m]
      · simp [hm]
    have hs : w n ≤ ∑ m ∈ Finset.Icc R X, w m :=
      Finset.single_le_sum
        (fun m _ => hw m)
        (Finset.mem_Icc.mpr ⟨hRn, hnX⟩)
    have hwn : w n = S.mangoldtProduct n := by
      simp [w, h]
    rw [hwn] at hs
    exact (mangoldtProduct_pos_of_pattern S n h).trans_le hs
  rw [affineTailWeightedMass_decomposition]
  linarith

/-- V31's stripping provider reduces to positivity of the literal singular series. -/
theorem NATIVE_STRIPPING_OF_POSITIVE_SINGULAR_SERIES
    (hPos : ∀ S : FiniteAffineSystem, S.Eligible → 0 < S.singularSeries) :
    AffinePrimePowerStrippingProvider := by
  constructor
  intro S hEligible hCorr R
  obtain ⟨n, hRn, hn⟩ := POSITIVE_CORRELATION_TO_COFINAL_PATTERN S
    hEligible.2.1 (hPos S hEligible) hCorr R
  exact ⟨n, hRn, domination_of_prime_pattern S R n n hRn le_rfl hn⟩

/-- The distinguished Hardy--Littlewood pair alone suffices for literal TPC,
    once its positive singular constant is supplied. No global stripping provider. -/
theorem TWIN_PAIR_SECTOR_AND_POSITIVE_SERIES_TO_TPC
    (h : TwinPairSector) (hPos : 0 < (pairPattern 2).singularSeries) :
    AttackOnTPC.TwinPrimeConjecture := by
  intro R
  obtain ⟨n, hRn, hn⟩ := POSITIVE_CORRELATION_TO_COFINAL_PATTERN
    (pairPattern 2).toAffineSystem twinPair_eligible.2.1
    (σ := (pairPattern 2).singularSeries) hPos
    (by simpa [ShiftPattern.weightedCorrelation] using
      (h twinPair_nonempty twinPair_admissible).2) R
  exact ⟨n, hRn, twinAt_of_pairPattern_primePattern hn⟩

theorem HARDY_LITTLEWOOD_FIXED_SHIFT_AND_POSITIVE_TWIN_SERIES_TO_TPC
    (h : FixedShiftSector) (hPos : 0 < (pairPattern 2).singularSeries) :
    AttackOnTPC.TwinPrimeConjecture :=
  TWIN_PAIR_SECTOR_AND_POSITIVE_SERIES_TO_TPC
    (PRIME_PAIR_SECTOR_TO_TWIN_PAIR (FIXED_SHIFT_TO_PRIME_PAIR_SECTOR h)) hPos


/-!
## Integration with the actual canonical GP carrier

The direct route only needs positivity of the twin singular constant.
It does not assume the whole affine-tail law, a global singular-series
positivity provider, or any separate twin-coordinate hypothesis.
-/

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open GPTraceMomentRib
open CanonicalGPHVRRib
open MomentBKQRRib
open AHVRCanonicalGPBridgeV26
open GPMasterInputV27
open CanonicalAllSectorGPMasterV28
open MasterObligationsV5
open ReducedCanonicalGPMasterV31

/-- Affine correlation GP specializes directly to actual twin primes. -/
theorem CANONICAL_AFFINE_CORRELATION_GP_TO_TPC_OF_POSITIVE_TWIN_SERIES
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U)
    (hGP : GPTraceMomentAt
      (gpTraceDataOfHausdorff
        (canonicalAllSectorHausdorffData U AX P)) .affineCorrelation)
    (hPos : 0 < (pairPattern 2).singularSeries) :
    AttackOnTPC.TwinPrimeConjecture := by
  have hAffine : AHVRSectorStatementMinimal U AX .affineCorrelation := by
    apply (P.toPointwise AX zeroBackgroundHausdorffData
      .affineCorrelation).mpr
    simpa [canonicalAllSectorHausdorffData, allSectorHausdorffData] using hGP
  change AffineSector at hAffine
  exact HARDY_LITTLEWOOD_FIXED_SHIFT_AND_POSITIVE_TWIN_SERIES_TO_TPC
    (AFFINE_HARDY_LITTLEWOOD_TO_FIXED_SHIFT hAffine) hPos

/-- Direct absorption of the canonical twin GP coordinate from affine correlation. -/
theorem CANONICAL_AFFINE_CORRELATION_GP_TO_TWIN_GP_OF_POSITIVE_TWIN_SERIES
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U)
    (hGP : GPTraceMomentAt
      (gpTraceDataOfHausdorff
        (canonicalAllSectorHausdorffData U AX P)) .affineCorrelation)
    (hPos : 0 < (pairPattern 2).singularSeries) :
    GPTraceMomentAt
      (gpTraceDataOfHausdorff
        (canonicalAllSectorHausdorffData U AX P)) .twinPair := by
  have hTwin : AHVRSectorStatementMinimal U AX .twinPair := by
    change TwinGPTailSector
    exact AttackOnTPC.TPC_IFF_GP_TAIL_FLOOR.mp
      (CANONICAL_AFFINE_CORRELATION_GP_TO_TPC_OF_POSITIVE_TWIN_SERIES
        U AX P hGP hPos)
  have hTwinGP := (P.toPointwise AX zeroBackgroundHausdorffData
    .twinPair).mp hTwin
  simpa [canonicalAllSectorHausdorffData, allSectorHausdorffData] using hTwinGP

/-- All eligible singular-series positivity supplies the V31 three-sector reduction
    without an independent prime-power-stripping provider. -/
theorem MASTER_AHVR_IFF_THREE_SECTOR_GP_OF_POSITIVE_SINGULAR_SERIES
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U)
    (hPos : ∀ S : FiniteAffineSystem, S.Eligible → 0 < S.singularSeries) :
    MASTER_FORMULATION_AHVR_MINIMAL U AX ↔
      MASTER_FORMULATION_GP_THREE_SECTOR U AX P :=
  MASTER_AHVR_IFF_THREE_SECTOR_GP U AX P
    (NATIVE_STRIPPING_OF_POSITIVE_SINGULAR_SERIES hPos)

end MasterPackage.AffinePrimePowerNativeBoundV32

#print axioms MasterPackage.AffinePrimePowerNativeBoundV32.NATIVE_AFFINE_CONTAMINATION_FINITE_BOUND
#print axioms MasterPackage.AffinePrimePowerNativeBoundV32.NATIVE_AFFINE_CONTAMINATION_VANISHES
#print axioms MasterPackage.AffinePrimePowerNativeBoundV32.POSITIVE_CORRELATION_TO_COFINAL_PATTERN
#print axioms MasterPackage.AffinePrimePowerNativeBoundV32.NATIVE_STRIPPING_OF_POSITIVE_SINGULAR_SERIES
#print axioms MasterPackage.AffinePrimePowerNativeBoundV32.HARDY_LITTLEWOOD_FIXED_SHIFT_AND_POSITIVE_TWIN_SERIES_TO_TPC

#print axioms MasterPackage.AffinePrimePowerNativeBoundV32.CANONICAL_AFFINE_CORRELATION_GP_TO_TPC_OF_POSITIVE_TWIN_SERIES
#print axioms MasterPackage.AffinePrimePowerNativeBoundV32.CANONICAL_AFFINE_CORRELATION_GP_TO_TWIN_GP_OF_POSITIVE_TWIN_SERIES
#print axioms MasterPackage.AffinePrimePowerNativeBoundV32.MASTER_AHVR_IFF_THREE_SECTOR_GP_OF_POSITIVE_SINGULAR_SERIES