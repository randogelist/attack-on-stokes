import MasterPackage.AffineLocalContaminationEdges_uncompiled
import MasterPackage.RoundedPowerGapEdges_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.AffineLocalPowerAbsorption_uncompiled

open ChallengerDefinitions
open AffinePrimePowerStrippingV31
open AffinePrimePowerNativeBoundV32
open AffineFiniteWindowError_uncompiled
open AffinePowerRateWindows_uncompiled
open AffineLocalContaminationEdges_uncompiled
open LocalPrimePowerSpacing_uncompiled
open RelativePrimePatternGaps_uncompiled
open RoundedPowerGapEdges_uncompiled

/-! UNCOMPILED. Absorb the local prime-power loss into the window width.
The fixed-system local estimate, unlike prefix stripping, requires only
a positive correlation-error exponent. There is no uniformity over
moving systems and no asserted correlation estimate. -/

theorem quotientBlockCount_le_width (A B q : ℕ)
    (hAB : A ≤ B) (hq : 0 < q) :
    ((B / q + 1 - A / q : ℕ) : ℝ) ≤
      ((B : ℝ) - (A : ℝ)) / (q : ℝ) + 2 := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hB : q * (B / q) ≤ B := by
    have hh := Nat.mod_add_div B q
    omega
  have hA : A < q * (A / q + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have hh := Nat.mod_add_div A q
    have hr := Nat.mod_lt A hq
    omega
  have hb : (q : ℝ) * ((B / q : ℕ) : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast hB
  have ha : (A : ℝ) < (q : ℝ) * (((A / q : ℕ) : ℝ) + 1) := by
    exact_mod_cast hA
  have hb' : ((B / q : ℕ) : ℝ) ≤ (B : ℝ) / (q : ℝ) :=
    (le_div_iff₀ hqr).mpr (by simpa only [mul_comm] using hb)
  have ha' : (A : ℝ) / (q : ℝ) < ((A / q : ℕ) : ℝ) + 1 :=
    (div_lt_iff₀ hqr).mpr (by simpa only [mul_comm] using ha)
  have hqAB : A / q ≤ B / q := Nat.div_le_div_right hAB
  rw [Nat.cast_sub (show A / q ≤ B / q + 1 by omega),
    Nat.cast_add, Nat.cast_one, sub_div]
  linarith only [hb', ha']

theorem natLog_add_one_le_two_log_div (n : ℕ) (hn : 2 ≤ n) :
    (Nat.log 2 n : ℝ) + 1 ≤ 2 * Real.log (n : ℝ) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have hc : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlog := Real.log_le_log (show 0 < (2 : ℝ) ^ Nat.log 2 n by positivity) hc
  rw [Real.log_pow] at hlog
  have hlogn : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  apply (le_div_iff₀ hlog2).mpr
  linarith only [hlog, hlogn]

theorem affineSlope_le_envelope (S : FiniteAffineSystem)
    (L : AffineForm) (hL : L ∈ S.forms) :
    L.slope ≤ affineEnvelopeCoefficient S := by
  have h := Finset.single_le_sum
    (f := fun K : AffineForm => K.slope + K.intercept)
    (fun K _ => Nat.zero_le _) hL
  unfold affineEnvelopeCoefficient
  omega

theorem affineEnvelope_le_start_square (S : FiniteAffineSystem)
    (X Y : ℕ) (hX : 3 * affineEnvelopeCoefficient S ≤ X)
    (hX1 : 1 ≤ X) (hY : Y ≤ 2 * X) :
    affineEnvelope S Y ≤ X * X := by
  let A := affineEnvelopeCoefficient S
  change A * (Y + 1) ≤ X * X
  calc
    _ ≤ A * (3 * X) := Nat.mul_le_mul_left A (by omega)
    _ = (3 * A) * X := by ring
    _ ≤ _ := Nat.mul_le_mul_right X hX

def localLogExponent (S : FiniteAffineSystem) : ℕ :=
  S.forms.card - 1 + 2

def localLogCoefficient (S : FiniteAffineSystem) (X : ℕ) : ℝ :=
  (2 * (S.forms.card : ℝ) / Real.log 2) *
    (2 * Real.log (X : ℝ)) ^ localLogExponent S

/-- Uniform finite local estimate, with the quotient-block length q
still explicit. For q approximately sqrt X the width appears divided
by sqrt X, rather than as an additive sqrt X prefix loss. -/
theorem LOCAL_CONTAMINATION_WIDTH_BOUND
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes)
    (X Y q : ℕ) (hX2 : 2 ≤ X)
    (hXA : 3 * affineEnvelopeCoefficient S ≤ X)
    (hXY : X < Y) (hY : Y ≤ 2 * X)
    (hq : 0 < q) (hqSq : q ^ 2 ≤ X + 1) :
    affinePrimePowerContamination S (X + 1) Y ≤
      localLogCoefficient S X *
        (2 + (affineEnvelopeCoefficient S : ℝ) *
          ((Y : ℝ) - (X : ℝ)) / (q : ℝ)) := by
  classical
  let A : ℝ := (affineEnvelopeCoefficient S : ℝ)
  let H : ℝ := (Y : ℝ) - (X : ℝ)
  let b : ℝ := 2 * Real.log (X : ℝ)
  let V := affineEnvelope S Y
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hH : 0 ≤ H := by
    dsimp [H]
    exact sub_nonneg.mpr (by exact_mod_cast hXY.le)
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hx1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hb : 0 ≤ b := mul_nonneg (by norm_num) (Real.log_nonneg hx1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hV1 : 1 ≤ V := affineEnvelope_pos S Y
  have hlogV0 : 0 ≤ Real.log (V : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hV1)
  have hVle : V ≤ X * X :=
    affineEnvelope_le_start_square S X Y hXA (by omega) hY
  have hlogVle : Real.log (V : ℝ) ≤ b := by
    calc
      _ ≤ Real.log ((X : ℝ) * (X : ℝ)) :=
        Real.log_le_log (by exact_mod_cast (show 0 < V from hV1))
          (by exact_mod_cast hVle)
      _ = b := by
        dsimp [b]
        rw [Real.log_mul hx.ne' hx.ne']
        ring
  let R : ℝ := 2 + A * H / (q : ℝ)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let c : ℝ := (2 / Real.log 2) * b ^ (2 : ℕ) * R
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hCoord (L : AffineForm) (hL : L ∈ S.forms) :
      coordinateLocalPowerBound L X Y q ≤ c := by
    have hL2 : 2 ≤ L.eval Y :=
      (show 2 ≤ Y by omega).trans (self_le_affine_eval L (hSlopes L hL) Y)
    have hLL : L.eval (X + 1) ≤ L.eval Y :=
      affine_eval_monotone L (by omega)
    have hlogL0 : 0 ≤ Real.log (L.eval Y : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ L.eval Y by omega))
    have hlogL : Real.log (L.eval Y : ℝ) ≤ b := by
      apply le_trans _ hlogVle
      exact Real.log_le_log
        (by exact_mod_cast (show 0 < L.eval Y by omega))
        (by exact_mod_cast (affine_eval_le_envelope S L hL Y Y le_rfl))
    have hLC : (Nat.log 2 (L.eval Y) : ℝ) + 1 ≤
        2 * b / Real.log 2 := by
      exact (natLog_add_one_le_two_log_div (L.eval Y) hL2).trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlogL (by norm_num)) hlog2.le)
    have hSlope : (L.slope : ℝ) ≤ A := by
      exact_mod_cast (affineSlope_le_envelope S L hL)
    have hdiff : (L.eval Y : ℝ) - (L.eval (X + 1) : ℝ) ≤ A * H := by
      calc
        _ ≤ (L.slope : ℝ) * H := by
          unfold AffineForm.eval
          dsimp [H]
          push_cast
          nlinarith only [show (0 : ℝ) ≤ (L.slope : ℝ) by positivity]
        _ ≤ _ := mul_le_mul_of_nonneg_right hSlope hH
    have hBlock :
        ((L.eval Y / q + 1 - L.eval (X + 1) / q : ℕ) : ℝ) ≤ R := by
      calc
        _ ≤ ((L.eval Y : ℝ) - (L.eval (X + 1) : ℝ)) / (q : ℝ) + 2 :=
          quotientBlockCount_le_width _ _ q hLL hq
        _ ≤ R := by
          have hd := div_le_div_of_nonneg_right hdiff hqr.le
          dsimp [R]
          linarith only [hd]
    unfold coordinateLocalPowerBound
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (2 * b / Real.log 2) * R * b :=
        mul_le_mul
          (mul_le_mul hLC hBlock (by positivity) (by positivity))
          hlogL hlogL0 (by positivity)
      _ = c := by dsimp [c]; ring
  have hsum : (∑ L ∈ S.forms, coordinateLocalPowerBound L X Y q) ≤
      (S.forms.card : ℝ) * c := by
    calc
      _ ≤ ∑ _L ∈ S.forms, c := Finset.sum_le_sum hCoord
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hpow : Real.log (V : ℝ) ^ (S.forms.card - 1) ≤
      b ^ (S.forms.card - 1) :=
    pow_le_pow_left₀ hlogV0 hlogVle _
  calc
    _ ≤ localAffineContaminationEnvelope S X Y q :=
      LOCAL_AFFINE_CONTAMINATION_ENVELOPE S hSlopes X Y q hXY hq hqSq
    _ ≤ Real.log (V : ℝ) ^ (S.forms.card - 1) *
        ((S.forms.card : ℝ) * c) :=
      mul_le_mul_of_nonneg_left hsum (pow_nonneg hlogV0 _)
    _ ≤ b ^ (S.forms.card - 1) * ((S.forms.card : ℝ) * c) :=
      mul_le_mul_of_nonneg_right hpow (mul_nonneg (by positivity) hc)
    _ = _ := by
      unfold localLogCoefficient localLogExponent
      change b ^ (S.forms.card - 1) * ((S.forms.card : ℝ) * c) =
        (2 * (S.forms.card : ℝ) / Real.log 2) *
          b ^ (S.forms.card - 1 + 2) * R
      dsimp [c]
      rw [pow_add]
      ring

theorem sqrt_block_lower (X : ℕ) (hX : 1 ≤ X) :
    (X : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * (Nat.sqrt X : ℝ) := by
  let q := Nat.sqrt X
  have hq : 1 ≤ q := Nat.sqrt_pos.mpr (show 0 < X from hX)
  have hqr : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hx : 0 ≤ (X : ℝ) := by positivity
  have hs : (X : ℝ) < ((q : ℝ) + 1) ^ 2 := by
    have hn : X < (q + 1) ^ 2 := Nat.lt_succ_sqrt' X
    exact_mod_cast hn
  have hRoot : Real.sqrt (X : ℝ) ≤ (q : ℝ) + 1 := by
    by_contra hn
    have hlt : (q : ℝ) + 1 < Real.sqrt (X : ℝ) := lt_of_not_ge hn
    have hp := mul_pos
      (sub_pos.mpr hlt)
      (show 0 < Real.sqrt (X : ℝ) + ((q : ℝ) + 1) by positivity)
    nlinarith only [Real.sq_sqrt hx, hs, hp]
  rw [← Real.sqrt_eq_rpow]
  change Real.sqrt (X : ℝ) ≤ 2 * (q : ℝ)
  linarith only [hRoot, hqr]

/-- Every fixed logarithmic power is eventually smaller than any chosen
positive multiple of a positive real power. -/
theorem scaled_log_power_le_power
    (C : ℝ) (k : ℕ) (α η : ℝ) (hC : 0 ≤ C)
    (hα : 0 < α) (hη : 0 < η) :
    ∃ K : ℕ, ∀ X : ℕ, K ≤ X →
      C * (2 * Real.log (X : ℝ)) ^ k ≤ η * (X : ℝ) ^ α := by
  let E : ℝ := C * (2 : ℝ) ^ k
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let δ : ℝ := η / (E + 1)
  have hden : 0 < E + 1 := by linarith
  have hδ : 0 < δ := div_pos hη hden
  have hsmall : ∀ᶠ y : ℝ in atTop,
      ‖Real.log y ^ (k : ℝ)‖ ≤ δ * ‖y ^ α‖ :=
    (Real.isLittleO_log_rpow_rpow_atTop (s := α) (k : ℝ) hα).bound hδ
  have hNat : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨N, hN⟩ := exists_nat_ge b
    exact eventually_atTop.2 ⟨N, fun X hX => hN.trans (by exact_mod_cast hX)⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hNat.eventually hsmall)
  have hδeq : δ * (E + 1) = η := by
    dsimp [δ]
    field_simp [hden.ne'] <;> ring
  have hcoef : E * δ ≤ η := by nlinarith only [hδeq, hδ.le]
  refine ⟨max K 1, ?_⟩
  intro X hX
  have hx1 : (1 : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast ((le_max_right K 1).trans hX)
  have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hx1
  have hpow : 0 ≤ (X : ℝ) ^ α := Real.rpow_nonneg (by positivity) _
  have h := hK X ((le_max_left K 1).trans hX)
  change ‖Real.log (X : ℝ) ^ (k : ℝ)‖ ≤ δ * ‖(X : ℝ) ^ α‖ at h
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hlog _), abs_of_nonneg hpow] at h
  calc
    _ = E * (Real.log (X : ℝ)) ^ k := by dsimp [E]; rw [mul_pow]; ring
    _ ≤ E * (δ * (X : ℝ) ^ α) := mul_le_mul_of_nonneg_left h hE
    _ = (E * δ) * (X : ℝ) ^ α := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hpow

/-- For any positive rate theta and any positive absorption coefficient eta,
the local contamination has bound 2 X^theta + eta (Y-X), uniformly over
X<Y<=2X for sufficiently late X. No correlation input is needed. -/
theorem LOCAL_CONTAMINATION_ABSORPTION
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes)
    (θ η : ℝ) (hθ : 0 < θ) (hη : 0 < η) :
    ∃ K : ℕ, ∀ X Y : ℕ, K ≤ X → X < Y → Y ≤ 2 * X →
      affinePrimePowerContamination S (X + 1) Y ≤
        2 * (X : ℝ) ^ θ + η * ((Y : ℝ) - (X : ℝ)) := by
  let A : ℝ := (affineEnvelopeCoefficient S : ℝ)
  let C : ℝ := 2 * (S.forms.card : ℝ) / Real.log 2
  let k := localLogExponent S
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨K1, hK1⟩ := scaled_log_power_le_power C k θ 1 hC hθ zero_lt_one
  obtain ⟨K2, hK2⟩ := scaled_log_power_le_power (A * C) k
    (1 / 2) (η / 2) (mul_nonneg hA hC) (by norm_num) (by positivity)
  refine ⟨max K1 (max K2 (max 2 (3 * affineEnvelopeCoefficient S))), ?_⟩
  intro X Y hX hXY hY
  have hK1X : K1 ≤ X := by omega
  have hK2X : K2 ≤ X := by omega
  have hX2 : 2 ≤ X := by omega
  have hXA : 3 * affineEnvelopeCoefficient S ≤ X := by omega
  let q := Nat.sqrt X
  have hq : 0 < q := Nat.sqrt_pos.mpr (by omega)
  have hqSq : q ^ 2 ≤ X + 1 := (Nat.sqrt_le' X).trans (Nat.le_succ X)
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  let H : ℝ := (Y : ℝ) - (X : ℝ)
  have hH : 0 ≤ H := by
    dsimp [H]
    exact sub_nonneg.mpr (by exact_mod_cast hXY.le)
  have hbase : localLogCoefficient S X ≤ (X : ℝ) ^ θ := by
    simpa [localLogCoefficient, C, k] using hK1 X hK1X
  have hprod : localLogCoefficient S X * A ≤
      η / 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      _ = (A * C) * (2 * Real.log (X : ℝ)) ^ k := by
        dsimp [localLogCoefficient, C, k]
        ring
      _ ≤ _ := hK2 X hK2X
  have hqLower := sqrt_block_lower X (by omega)
  have hqLower' : (X : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * (q : ℝ) := hqLower
  have hcoef : localLogCoefficient S X * A ≤ η * (q : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hqLower' (show 0 ≤ η / 2 by positivity)
    linarith only [hprod, h]
  have hcoefDiv : localLogCoefficient S X * A / (q : ℝ) ≤ η :=
    (div_le_iff₀ hqr).mpr hcoef
  calc
    _ ≤ localLogCoefficient S X * (2 + A * H / (q : ℝ)) :=
      LOCAL_CONTAMINATION_WIDTH_BOUND S hSlopes X Y q hX2 hXA hXY hY hq hqSq
    _ = 2 * localLogCoefficient S X +
        (localLogCoefficient S X * A / (q : ℝ)) * H := by ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right hcoefDiv hH
      change 2 * localLogCoefficient S X +
        (localLogCoefficient S X * A / (q : ℝ)) * H ≤
          2 * (X : ℝ) ^ θ + η * H
      linarith only [hbase, hh]

/-- The arithmetic receiver no longer imposes theta > 1/2.
Only the supplied prefix correlation rate has to be positive. -/
theorem AFFINE_POWER_RATE_TO_LOCAL_WINDOW_HIT
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes)
    (σ θ : ℝ) (hσ : 0 < σ) (hθ : 0 < θ)
    (hRate : AffinePrefixPowerRate S σ θ) :
    PowerWindowHits S.PrimePatternAt θ := by
  obtain ⟨E, hE, K, hK⟩ := hRate
  obtain ⟨J, hJ⟩ := LOCAL_CONTAMINATION_ABSORPTION S hSlopes θ
    (σ / 2) hθ (by positivity)
  let B : ℝ := E + E * (2 : ℝ) ^ θ + 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let D : ℝ := B / (σ / 2)
  have hD : 0 ≤ D := div_nonneg hB (by positivity)
  refine ⟨D, hD, max K J, ?_⟩
  intro X Y hX hXY hY hWidth
  have hKX := (le_max_left K J).trans hX
  have hJX := (le_max_right K J).trans hX
  have hErrX := hK X hKX
  have hErrY := hK Y (hKX.trans hXY.le)
  have hCont := hJ X Y hJX hXY hY
  have hYr : (Y : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hY
  have hpow : (Y : ℝ) ^ θ ≤ (2 : ℝ) ^ θ * (X : ℝ) ^ θ := by
    calc
      _ ≤ (2 * (X : ℝ)) ^ θ :=
        Real.rpow_le_rpow (by positivity) hYr hθ.le
      _ = _ := Real.mul_rpow (by norm_num) (by positivity)
  have hErrY' := hErrY.trans (mul_le_mul_of_nonneg_left hpow hE)
  have hDσ : σ / 2 * D = B := by
    dsimp [D]
    field_simp [hσ.ne'] <;> ring
  have hWidth' := mul_lt_mul_of_pos_left hWidth (show 0 < σ / 2 by positivity)
  rw [← mul_assoc, hDσ] at hWidth'
  apply FINITE_WINDOW_HIT_OF_LOCAL_ERROR_BUDGET S σ X Y hXY.le
  dsimp [B] at hWidth'
  nlinarith only [hErrX, hErrY', hCont, hWidth']

theorem AFFINE_POWER_RATE_TO_LOCAL_LEAST_GAP_BOUND
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes)
    (σ θ : ℝ) (hσ : 0 < σ) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hRate : AffinePrefixPowerRate S σ θ) :
    ∃ hC : CofinalHits S.PrimePatternAt, ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ,
      ∀ X : ℕ, K ≤ X →
        (nextHit S.PrimePatternAt hC X : ℝ) - (X : ℝ) ≤ C * (X : ℝ) ^ θ :=
  POWER_WINDOW_HITS_TO_LEAST_GAP_BOUND S.PrimePatternAt θ hθ.le hθ1
    (AFFINE_POWER_RATE_TO_LOCAL_WINDOW_HIT S hSlopes σ θ hσ hθ hRate)

end MasterPackage.AffineLocalPowerAbsorption_uncompiled
