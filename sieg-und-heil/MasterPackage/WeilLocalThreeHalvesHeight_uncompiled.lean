import MasterPackage.WeilUniformCertificateHeightV41_uncompiled
import MasterPackage.WeilWindowScalarCertificate_uncompiled
import Mathlib.Data.Nat.Sqrt

set_option autoImplicit false
noncomputable section

namespace MasterPackage.WeilLocalThreeHalvesHeight_uncompiled

open WeilCertifiedTailV40
open WeilQuantitativeHeightV41
open WeilUniformCertificateHeightV41
open AttackOnTPC.WeilKernel
open AttackOnTPC.UniversalShiftedEdge
open AttackOnTPC.TraceReceiver

/-! UNCOMPILED. Local dyadic windows allow the logarithmic denominator
of the ratio factor to be retained. At height a*N*(sqrt(N)+1), where
N=Y+3 and a is a positive natural constant, the total tail error is
at most 288*C/a after the explicit elementary cutoff. Unlike the
quadratic receiver, this estimates only coordinates above X. -/

def localThreeHalvesHeight (a Y : ℕ) : ℕ :=
  a * (Y + 3) * (Nat.sqrt (Y + 3) + 1)

theorem sqrt_nat_enclosure (N : ℕ) :
    (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) ∧
      Real.sqrt (N : ℝ) ≤ (Nat.sqrt N : ℝ) + 1 := by
  have hN : 0 ≤ (N : ℝ) := by positivity
  have hlo : (Nat.sqrt N : ℝ) ^ 2 ≤ (N : ℝ) := by
    exact_mod_cast (Nat.sqrt_le' N)
  have hhi : (N : ℝ) < ((Nat.sqrt N : ℝ) + 1) ^ 2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' N)
  have hs := Real.sq_sqrt hN
  have hs0 := Real.sqrt_nonneg (N : ℝ)
  constructor
  · by_contra hn
    have hh := lt_of_not_ge hn
    have hmul := mul_pos (sub_pos.mpr hh)
      (show 0 < (Nat.sqrt N : ℝ) + Real.sqrt (N : ℝ) by
        have hq : 0 ≤ (Nat.sqrt N : ℝ) := by positivity
        linarith only [hh, hq, hs0])
    nlinarith only [hmul, hs, hlo]
  · by_contra hn
    have hh := lt_of_not_ge hn
    have hmul := mul_pos (sub_pos.mpr hh)
      (show 0 < Real.sqrt (N : ℝ) + ((Nat.sqrt N : ℝ) + 1) by positivity)
    nlinarith only [hmul, hs, hhi]

theorem localThreeHalvesHeight_bounds
    (a Y : ℕ) (ha : 0 < a) :
    0 < localThreeHalvesHeight a Y ∧
    (a : ℝ) * ((Y : ℝ) + 3) * Real.sqrt ((Y : ℝ) + 3) ≤
      (localThreeHalvesHeight a Y : ℝ) ∧
    (localThreeHalvesHeight a Y : ℝ) ≤
      2 * (a : ℝ) * ((Y : ℝ) + 3) * Real.sqrt ((Y : ℝ) + 3) := by
  let N := Y + 3
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hRoot : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    simpa using Real.sqrt_le_sqrt hNr
  obtain ⟨hl, hu⟩ := sqrt_nat_enclosure N
  have hq : (Nat.sqrt N : ℝ) + 1 ≤ 2 * Real.sqrt (N : ℝ) := by linarith
  have hcoef : 0 ≤ (a : ℝ) * (N : ℝ) := by positivity
  have hcast : (localThreeHalvesHeight a Y : ℝ) =
      (a : ℝ) * (N : ℝ) * ((Nat.sqrt N : ℝ) + 1) := by
    unfold localThreeHalvesHeight
    push_cast <;> rfl
  have hNcast : (N : ℝ) = (Y : ℝ) + 3 := by simp [N]
  refine ⟨by unfold localThreeHalvesHeight; positivity, ?_, ?_⟩
  · rw [← hNcast, hcast]
    exact mul_le_mul_of_nonneg_left hu hcoef
  · rw [← hNcast, hcast]
    calc
      _ ≤ (a : ℝ) * (N : ℝ) * (2 * Real.sqrt (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hq hcoef
      _ = _ := by ring

/-- Only indices in the actual late window are considered; a global
bound with log 2 in the denominator would lose the cancellation. -/
theorem LOCAL_RATIO_FACTOR_BOUND
    (X Y n : ℕ) (hX : 5 ≤ X) (hnX : X < n) (hnY : n ≤ Y + 2) :
    ratioTailFactor n ≤
      9 * ((Y : ℝ) + 3) * Real.sqrt ((Y : ℝ) + 3) / Real.log (X : ℝ) := by
  have hn : 2 ≤ n := by omega
  have hX0 : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by
    exact_mod_cast (show 1 < X by omega))
  have hlog := Real.log_le_log hX0
    (show (X : ℝ) ≤ (n : ℝ) by exact_mod_cast hnX.le)
  have hnY' : (n : ℝ) + 1 ≤ (Y : ℝ) + 3 := by
    have h := (show (n : ℝ) ≤ (Y : ℝ) + 2 by exact_mod_cast hnY)
    linarith only [h]
  have hnum : 9 * ((n : ℝ) + 1) * Real.sqrt (n : ℝ) ≤
      9 * ((Y : ℝ) + 3) * Real.sqrt ((Y : ℝ) + 3) := by
    exact mul_le_mul (by linarith only [hnY'])
      (Real.sqrt_le_sqrt (by linarith only [hnY']))
      (Real.sqrt_nonneg _) (by positivity)
  calc
    _ ≤ 9 * ((n : ℝ) + 1) * Real.sqrt (n : ℝ) / Real.log (n : ℝ) :=
      RATIO_TAIL_FACTOR_EXPLICIT_BOUND n hn
    _ ≤ 9 * ((Y : ℝ) + 3) * Real.sqrt ((Y : ℝ) + 3) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right hnum (hlogX.le.trans hlog)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hlogX hlog

/-- A natural constant suffices for a prescribed fixed precision.
The finite height is explicit once a and the zero-count constant are given. -/
theorem LOCAL_THREE_HALVES_TAIL_ERROR_BOUND
    (hS : ZeroKernelSummable) (C : ℝ) (hC : 0 ≤ C)
    (hCount : ExplicitZeroCountBound C)
    (a X Y n : ℕ) (ha : 0 < a) (haX : a ≤ X)
    (hX : 5 ≤ X) (hXY : X < Y) (hY : Y ≤ 2 * X)
    (hnX : X < n) (hnY : n ≤ Y + 2) :
    ratioTailFactor n * logarithmicTailBudget C (localThreeHalvesHeight a Y) ≤
      288 * C / (a : ℝ) := by
  let N := Y + 3
  let M := localThreeHalvesHeight a Y
  have hN8 : 8 ≤ N := by dsimp [N]; omega
  have hN2 : 1 < N := by omega
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast ha
  have hX0 : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hroot : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hN0
  have hNcast : (N : ℝ) = (Y : ℝ) + 3 := by simp [N]
  obtain ⟨hM, hMlo, _⟩ := localThreeHalvesHeight_bounds a Y ha
  have hMlo' : (a : ℝ) * (N : ℝ) * Real.sqrt (N : ℝ) ≤ (M : ℝ) := by
    simpa only [hNcast, M] using hMlo
  have hM0 : 0 < (M : ℝ) := by exact_mod_cast hM
  have hsmallRoot : Nat.sqrt N + 1 ≤ N := by
    have hh := Nat.sqrt_lt_self hN2
    omega
  have haN : a ≤ N := by dsimp [N]; omega
  have hMhi : M ≤ N ^ 3 := by
    change a * N * (Nat.sqrt N + 1) ≤ N ^ 3
    calc
      _ ≤ N * N * N :=
        Nat.mul_le_mul (Nat.mul_le_mul haN le_rfl) hsmallRoot
      _ = _ := by ring
  have h8M : 8 * M ≤ N ^ 4 := by
    calc
      _ ≤ N * N ^ 3 := Nat.mul_le_mul hN8 hMhi
      _ = _ := by ring
  have hlogM : Real.log (8 * (M : ℝ)) ≤ 4 * Real.log (N : ℝ) := by
    have hh : 8 * (M : ℝ) ≤ (N : ℝ) ^ 4 := by exact_mod_cast h8M
    calc
      _ ≤ Real.log ((N : ℝ) ^ 4) := Real.log_le_log (by positivity) hh
      _ = _ := by rw [Real.log_pow]; norm_num
  have hNX : N ≤ X * X := by
    have hN3 : N ≤ 3 * X := by dsimp [N]; omega
    exact hN3.trans (Nat.mul_le_mul_right X (by omega))
  have hlogN : Real.log (N : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    calc
      _ ≤ Real.log ((X : ℝ) ^ 2) :=
        Real.log_le_log hN0 (by exact_mod_cast hNX)
      _ = _ := by rw [Real.log_pow]; norm_num
  have hlogTotal : Real.log (8 * (M : ℝ)) ≤ 8 * Real.log (X : ℝ) := by
    linarith only [hlogM, hlogN]
  have hden : 0 < (a : ℝ) * (N : ℝ) * Real.sqrt (N : ℝ) := by positivity
  have hB0 : 0 ≤ logarithmicTailBudget C M :=
    LOG_BUDGET_NONNEG_AT_HEIGHT hS C hCount M
  have hB : logarithmicTailBudget C M ≤
      (32 * C * Real.log (X : ℝ)) /
        ((a : ℝ) * (N : ℝ) * Real.sqrt (N : ℝ)) := by
    unfold logarithmicTailBudget
    rw [if_neg hM.ne']
    calc
      _ ≤ (32 * C * Real.log (X : ℝ)) / (M : ℝ) := by
        apply div_le_div_of_nonneg_right _ hM0.le
        have hh := mul_le_mul_of_nonneg_left hlogTotal (show 0 ≤ 4 * C by positivity)
        nlinarith only [hh]
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hden hMlo'
  have hf : ratioTailFactor n ≤
      9 * (N : ℝ) * Real.sqrt (N : ℝ) / Real.log (X : ℝ) := by
    simpa only [hNcast] using LOCAL_RATIO_FACTOR_BOUND X Y n hX hnX hnY
  change ratioTailFactor n * logarithmicTailBudget C M ≤ _
  calc
    _ ≤ (9 * (N : ℝ) * Real.sqrt (N : ℝ) / Real.log (X : ℝ)) *
        logarithmicTailBudget C M := mul_le_mul_of_nonneg_right hf hB0
    _ ≤ (9 * (N : ℝ) * Real.sqrt (N : ℝ) / Real.log (X : ℝ)) *
        ((32 * C * Real.log (X : ℝ)) /
          ((a : ℝ) * (N : ℝ) * Real.sqrt (N : ℝ))) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := by
      field_simp [ha0.ne', hN0.ne', hroot.ne', hlogX.ne'] <;> ring

theorem LOCAL_THREE_HALVES_TAIL_ERROR_LE_THIRTY_SECOND
    (hS : ZeroKernelSummable) (C : ℝ) (hC : 0 ≤ C)
    (hCount : ExplicitZeroCountBound C)
    (a X Y n : ℕ) (ha : 0 < a) (hScale : 9216 * C ≤ (a : ℝ))
    (haX : a ≤ X) (hX : 5 ≤ X) (hXY : X < Y) (hY : Y ≤ 2 * X)
    (hnX : X < n) (hnY : n ≤ Y + 2) :
    ratioTailFactor n * logarithmicTailBudget C (localThreeHalvesHeight a Y) ≤ 1 / 32 := by
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast ha
  exact (LOCAL_THREE_HALVES_TAIL_ERROR_BOUND hS C hC hCount
    a X Y n ha haX hX hXY hY hnX hnY).trans
    ((div_le_iff₀ ha0).mpr (by linarith only [hScale]))

theorem exists_threeHalves_scale (C : ℝ) :
    ∃ a : ℕ, 0 < a ∧ 9216 * C ≤ (a : ℝ) := by
  obtain ⟨a, ha⟩ := exists_nat_ge (9216 * C)
  exact ⟨a + 1, Nat.succ_pos a,
    ha.trans (by exact_mod_cast (Nat.le_succ a))⟩

end MasterPackage.WeilLocalThreeHalvesHeight_uncompiled
