import MasterPackage.AffineDyadicAbundance_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.AffineProportionalWindows_uncompiled

open ChallengerDefinitions
open ArithmeticSpecialisations
open AffinePrimePowerStrippingV31
open AffinePrimePowerNativeBoundV32
open AffineDyadicAbundance_uncompiled

/-! UNCOMPILED. Prefix asymptotics imply uniform relative-window
asymptotics at every fixed positive fractional width. No shrinking-window
error rate, moving affine system, or conjectural input is suppressed. -/

/-- The window error is bounded by the sum of the two prefix errors. -/
theorem EVENTUAL_AFFINE_WINDOW_MASS_ERROR
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes) {σ : ℝ}
    (hCorr : Tendsto (fun X : ℕ => S.weightedCorrelation X / (X : ℝ))
      atTop (𝓝 σ)) (η : ℝ) (hη : 0 < η) :
    ∃ K : ℕ, ∀ X Y : ℕ, K ≤ X → X ≤ Y →
      |affinePrimePatternMass S (X + 1) Y -
        σ * ((Y : ℝ) - (X : ℝ))| ≤ η * ((X : ℝ) + (Y : ℝ)) := by
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp
    (primePatternMass_normalized_limit S hSlopes hCorr)) η hη
  refine ⟨max K 1, ?_⟩
  intro X Y hX hXY
  have hx : 0 < (X : ℝ) := by
    exact_mod_cast (show 0 < X from lt_of_lt_of_le Nat.zero_lt_one
      ((le_max_right K 1).trans hX))
  have hxy : (X : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hXY
  have hy : 0 < (Y : ℝ) := hx.trans_le hxy
  have hKX := (le_max_left K 1).trans hX
  have h1 := hK X hKX
  have h2 := hK Y (hKX.trans hXY)
  rw [Real.dist_eq] at h1 h2
  obtain ⟨h1lo, h1hi⟩ := abs_lt.mp h1
  obtain ⟨h2lo, h2hi⟩ := abs_lt.mp h2
  have hxlo : (σ - η) * (X : ℝ) < affinePrimePatternMass S 1 X :=
    (lt_div_iff₀ hx).mp (by linarith)
  have hxhi : affinePrimePatternMass S 1 X < (σ + η) * (X : ℝ) :=
    (div_lt_iff₀ hx).mp (by linarith)
  have hylo : (σ - η) * (Y : ℝ) < affinePrimePatternMass S 1 Y :=
    (lt_div_iff₀ hy).mp (by linarith)
  have hyhi : affinePrimePatternMass S 1 Y < (σ + η) * (Y : ℝ) :=
    (div_lt_iff₀ hy).mp (by linarith)
  have hs := primePatternMass_split S X Y hXY
  apply abs_le.mpr
  constructor <;> linarith

/-- Uniform relative error for every sufficiently late window of width
at least delta times its upper endpoint. Delta and epsilon are fixed. -/
theorem AFFINE_PROPORTIONAL_WINDOW_MASS_ASYMPTOTIC
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes) {σ : ℝ}
    (hCorr : Tendsto (fun X : ℕ => S.weightedCorrelation X / (X : ℝ))
      atTop (𝓝 σ)) (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ X Y : ℕ, K ≤ X → X ≤ Y →
      δ * (Y : ℝ) ≤ (Y : ℝ) - (X : ℝ) →
      |affinePrimePatternMass S (X + 1) Y -
        σ * ((Y : ℝ) - (X : ℝ))| ≤ ε * ((Y : ℝ) - (X : ℝ)) := by
  let η : ℝ := ε * δ / 2
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨K, hK⟩ := EVENTUAL_AFFINE_WINDOW_MASS_ERROR S hSlopes hCorr η hη
  refine ⟨K, ?_⟩
  intro X Y hX hXY hWidth
  have hxy : (X : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hXY
  calc
    _ ≤ η * ((X : ℝ) + (Y : ℝ)) := hK X Y hX hXY
    _ ≤ η * (2 * (Y : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hη.le
    _ = ε * (δ * (Y : ℝ)) := by dsimp [η]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hWidth hε.le

/-- Lower bound for every Mangoldt factor in a prime pattern above X. -/
theorem prime_factor_ge_log_start
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes)
    (X n : ℕ) (hX : 1 ≤ X) (hn : X < n)
    (hPrime : S.PrimePatternAt n) (L : AffineForm) (hL : L ∈ S.forms) :
    Real.log (X : ℝ) ≤ ArithmeticFunction.vonMangoldt (L.eval n) := by
  have hs : 1 ≤ L.slope := hSlopes L hL
  have hnL : n ≤ L.eval n := by
    unfold AffineForm.eval
    have hh := Nat.mul_le_mul_right n hs
    simp only [one_mul] at hh
    omega
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hval : (X : ℝ) ≤ (L.eval n : ℝ) := by
    exact_mod_cast ((le_of_lt hn).trans hnL)
  rw [ArithmeticFunction.vonMangoldt_apply_prime (hPrime L hL)]
  exact Real.log_le_log hx hval

/-- Reverse of the upper per-pattern bound: mass dominates count
times any common nonnegative lower bound to the k-th power. -/
theorem count_mul_pow_le_primePatternMass
    (S : FiniteAffineSystem) (R X : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hBound : ∀ n ∈ Finset.Icc R X, S.PrimePatternAt n →
      ∀ L ∈ S.forms, B ≤ ArithmeticFunction.vonMangoldt (L.eval n)) :
    (affineTailPrimePatternCount S R X : ℝ) * B ^ S.forms.card ≤
      affinePrimePatternMass S R X := by
  classical
  unfold affinePrimePatternMass affineTailPrimePatternCount
  rw [← Finset.sum_filter]
  calc
    _ = ∑ _n ∈ (Finset.Icc R X).filter (fun n => S.PrimePatternAt n),
        B ^ S.forms.card := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro n hn
      have h := Finset.mem_filter.mp hn
      unfold FiniteAffineSystem.mangoldtProduct
      calc
        B ^ S.forms.card = ∏ _L ∈ S.forms, B := by rw [Finset.prod_const]
        _ ≤ _ := Finset.prod_le_prod (fun _ _ => hB)
          (fun L hL => hBound n h.1 h.2 L hL)

/-- Explicit two-sided unweighted bounds, uniform in all proportional
windows after a fixed cutoff. No rate uniform in delta is inferred. -/
theorem AFFINE_PROPORTIONAL_WINDOW_COUNT_BOUNDS
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes) {σ : ℝ}
    (hσ : 0 < σ)
    (hCorr : Tendsto (fun X : ℕ => S.weightedCorrelation X / (X : ℝ))
      atTop (𝓝 σ)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ X Y : ℕ, K ≤ X → X < Y →
      δ * (Y : ℝ) ≤ (Y : ℝ) - (X : ℝ) →
      (σ / 2 * ((Y : ℝ) - (X : ℝ))) /
        ((2 * Real.log (Y : ℝ)) ^ S.forms.card) ≤
          (affineTailPrimePatternCount S (X + 1) Y : ℝ) ∧
      (affineTailPrimePatternCount S (X + 1) Y : ℝ) ≤
        (3 * σ / 2 * ((Y : ℝ) - (X : ℝ))) /
          ((Real.log (X : ℝ)) ^ S.forms.card) := by
  obtain ⟨K, hK⟩ := AFFINE_PROPORTIONAL_WINDOW_MASS_ASYMPTOTIC
    S hSlopes hCorr δ (σ / 2) hδ (by linarith)
  let M := max 2 (3 * affineEnvelopeCoefficient S)
  refine ⟨max K M, ?_⟩
  intro X Y hX hXY hw
  have hKX : K ≤ X := (le_max_left K M).trans hX
  have hMX : M ≤ X := (le_max_right K M).trans hX
  have hMY : M ≤ Y := hMX.trans hXY.le
  have hx2 : 2 ≤ X := (le_max_left 2 (3 * affineEnvelopeCoefficient S)).trans hMX
  have hy2 : 2 ≤ Y := hx2.trans hXY.le
  have hyA : 3 * affineEnvelopeCoefficient S ≤ Y :=
    (le_max_right 2 (3 * affineEnvelopeCoefficient S)).trans hMY
  have hxlog : 0 < Real.log (X : ℝ) := Real.log_pos (by
    exact_mod_cast (show 1 < X by omega))
  have hylog : 0 < Real.log (Y : ℝ) := Real.log_pos (by
    exact_mod_cast (show 1 < Y by omega))
  have hB : 0 < 2 * Real.log (Y : ℝ) := by positivity
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hK X Y hKX hXY.le hw)
  have hmasslo : σ / 2 * ((Y : ℝ) - (X : ℝ)) ≤
      affinePrimePatternMass S (X + 1) Y := by linarith
  have hmasshi : affinePrimePatternMass S (X + 1) Y ≤
      3 * σ / 2 * ((Y : ℝ) - (X : ℝ)) := by linarith
  have hCountUp := primePatternMass_le_count_mul_pow S (X + 1) Y
    (2 * Real.log (Y : ℝ)) hB.le (by
      intro n hn hp L hL
      exact dyadic_prime_factor_le_two_log S Y n hyA hy2
        ((Finset.mem_Icc.mp hn).2.trans (by omega)) hp L hL)
  have hCountLow := count_mul_pow_le_primePatternMass S (X + 1) Y
    (Real.log (X : ℝ)) hxlog.le (by
      intro n hn hp L hL
      exact prime_factor_ge_log_start S hSlopes X n (by omega)
        (lt_of_lt_of_le (Nat.lt_succ_self X) (Finset.mem_Icc.mp hn).1) hp L hL)
  exact ⟨(div_le_iff₀ (pow_pos hB _)).mpr (hmasslo.trans hCountUp),
    (le_div_iff₀ (pow_pos hxlog _)).mpr (hCountLow.trans hmasshi)⟩

/-- A positive proportional width forces an actual pattern in the window. -/
theorem AFFINE_PROPORTIONAL_WINDOW_HIT
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes) {σ : ℝ}
    (hσ : 0 < σ)
    (hCorr : Tendsto (fun X : ℕ => S.weightedCorrelation X / (X : ℝ))
      atTop (𝓝 σ)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ X Y : ℕ, K ≤ X → X < Y →
      δ * (Y : ℝ) ≤ (Y : ℝ) - (X : ℝ) →
      ∃ n : ℕ, X < n ∧ n ≤ Y ∧ S.PrimePatternAt n := by
  classical
  obtain ⟨K, hK⟩ := AFFINE_PROPORTIONAL_WINDOW_COUNT_BOUNDS S hSlopes hσ hCorr δ hδ
  refine ⟨max K 2, ?_⟩
  intro X Y hX hXY hWidth
  have hx2 : 2 ≤ X := (le_max_right K 2).trans hX
  have hylog : 0 < Real.log (Y : ℝ) := Real.log_pos (by
    exact_mod_cast (show 1 < Y by omega))
  have hdiff : 0 < (Y : ℝ) - (X : ℝ) :=
    sub_pos.mpr (by exact_mod_cast hXY)
  have hpos : 0 < (σ / 2 * ((Y : ℝ) - (X : ℝ))) /
      ((2 * Real.log (Y : ℝ)) ^ S.forms.card) := by positivity
  have hc : 0 < (affineTailPrimePatternCount S (X + 1) Y : ℝ) :=
    hpos.trans_le (hK X Y ((le_max_left K 2).trans hX) hXY hWidth).1
  have hcNat : 0 < affineTailPrimePatternCount S (X + 1) Y := by exact_mod_cast hc
  unfold affineTailPrimePatternCount at hcNat
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hcNat
  have hm := Finset.mem_filter.mp hn
  have hI := Finset.mem_Icc.mp hm.1
  exact ⟨n, by omega, hI.2, hm.2⟩

end MasterPackage.AffineProportionalWindows_uncompiled
