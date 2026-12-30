import BUGEAUD_DURAND.PrefixScaling
import BUGEAUD_DURAND.FirstMomentSchedule
import BUGEAUD_DURAND.LowerMergePrelean

/-! Explicit cofinal prefix-discrepancy arithmetic target for the
lower dimension branch. The geometric zero mode is supplied by the
native prefix operators; all unknown quantities are the actual
finite prefix profiles and their terminal abundance. -/
namespace BugeaudDurand.RelativeProfileSchedule

open OMA.S_bugeaud_durand_cantor_irrationality_exponents
open BugeaudDurand.Prefix BugeaudDurand.Cover BugeaudDurand.WeightedFlow
open BugeaudDurand.FirstMomentSchedule BugeaudDurand.PrefixProfile
open BugeaudDurand.PrefixScaling BugeaudDurand.EarlyEnvelope
open BugeaudDurand.ArithmeticSchedule BugeaudDurand.LowerMerge
open BugeaudDurand.IntrinsicMeasure

noncomputable section

structure RelativeProfileStage
    (t u L U K₀ : ℝ) (h Qmin r : ℕ) where
  q : ℕ
  m : ℕ
  b : ℕ
  hq : 1 < q
  shellMin : Qmin ≤ q
  strictDepth : h < m
  depthMin : h+r ≤ m
  earlyDepth : h ≤ b
  fineDepth : b ≤ m
  scale : (3:ℝ)*cylinderRadius m < (2*(q:ℝ))^(-t)
  separated : 8*(2+1)*q^2 < 3^b
  traceScale : 2*2*(2*q) < 3^m
  parentLower : ∀ w : Word h,
    L*prefixExpected (Q := q) (c := 2) (earlyDepth.trans fineDepth) w ≤
      prefixExpected (Q := q) (c := 2) (earlyDepth.trans fineDepth) w +
        prefixDiscrepancy (Q := q) (c := 2) (earlyDepth.trans fineDepth) w
  terminalZeroOccupancy : ∀ w : Word h,
    weight h m u ≤ K₀*(L*prefixExpected (Q := q) (c := 2)
      (earlyDepth.trans fineDepth) w)
  descendantUpper : ∀ (k : ℕ) (h1 : h ≤ k) (h2 : k < b),
    ∀ a : Word k,
      prefixExpected (Q := q) (c := 2) (h2.le.trans fineDepth) a +
        prefixDiscrepancy (Q := q) (c := 2) (h2.le.trans fineDepth) a ≤
          U*prefixExpected (Q := q) (c := 2) (h2.le.trans fineDepth) a

def CofinalRelativeProfile (t u L U K₀ : ℝ) : Prop :=
  ∀ h Qmin r : ℕ, Nonempty (RelativeProfileStage t u L U K₀ h Qmin r)

theorem RelativeProfileStage.parentLower_count {t u L U K₀ : ℝ}
    {h Qmin r : ℕ} (S : RelativeProfileStage t u L U K₀ h Qmin r)
    (w : Word h) :
    L*prefixExpected (Q := S.q) (c := 2) (S.earlyDepth.trans S.fineDepth) w ≤
      (prefixMass (S.earlyDepth.trans S.fineDepth) (hitMultiplicity S.q 2) w:ℝ) := by
  rw [BD_prefix_profile (S.earlyDepth.trans S.fineDepth) w S.hq S.traceScale]
  exact S.parentLower w

theorem RelativeProfileStage.terminalCount {t u L U K₀ : ℝ}
    {h Qmin r : ℕ} (S : RelativeProfileStage t u L U K₀ h Qmin r)
    (hK : 0 ≤ K₀) (w : Word h) :
    weight h S.m u ≤ K₀*
      (prefixMass (S.earlyDepth.trans S.fineDepth) (hitMultiplicity S.q 2) w:ℝ) :=
  (S.terminalZeroOccupancy w).trans
    (mul_le_mul_of_nonneg_left (S.parentLower_count w) hK)

def RelativeProfileStage.toFirstMoment {t u L U K₀ : ℝ} {h Qmin r : ℕ}
    (S : RelativeProfileStage t u L U K₀ h Qmin r)
    (hL : 0 < L) (hU : 0 ≤ U) (hK : 0 ≤ K₀) :
    FirstMomentStage t u δ K₀ (U/L) h Qmin r where
  q := S.q
  m := S.m
  b := S.b
  hq := (by have he := S.hq; omega)
  shellMin := S.shellMin
  strictDepth := S.strictDepth
  depthMin := S.depthMin
  earlyDepth := S.earlyDepth
  fineDepth := S.fineDepth
  scale := S.scale
  separated := S.separated
  parentPositive := by
    intro w
    have he := S.terminalCount hK w
    have hp : 0 < weight h S.m u := Real.rpow_pos_of_pos (by norm_num) _
    by_contra hn
    have hz : prefixMass (S.earlyDepth.trans S.fineDepth) (hitMultiplicity S.q 2) w = 0 := by omega
    rw [hz,Nat.cast_zero,mul_zero] at he
    exact (not_lt_of_ge he) hp
  terminalOccupancy := S.terminalCount hK
  firstMomentCap := by
    intro w k hl hu a ha
    exact BD_prefix_envelope_of_relative_zero_mode hl (hu.le.trans S.fineDepth)
      w a S.hq S.traceScale L U hL hU (S.parentLower w)
      (S.descendantUpper k hl hu a)

theorem BD_cofinal_first_moment_of_relative_profiles {t u L U K₀ : ℝ}
    (A : CofinalRelativeProfile t u L U K₀)
    (hL : 0 < L) (hU : 0 ≤ U) (hK : 0 ≤ K₀) :
    CofinalFirstMoment t u δ K₀ (U/L) := by
  intro h Qmin r
  obtain ⟨S⟩ := A h Qmin r
  exact ⟨S.toFirstMoment hL hU hK⟩

/-- This is the new explicit OPEN sufficient B-side arithmetic property. -/
def RelativeProfileArithmetic : Prop :=
  ∀ t u : ℝ, 2 < t → δ/t < δ+2/t-1 → 0 < u → u < δ+2/t-1 →
    ∃ L U K₀ : ℝ, 0 < L ∧ 0 ≤ U ∧ 0 ≤ K₀ ∧ CofinalRelativeProfile t u L U K₀

theorem BD_external_occupancy_of_relative_profiles
    (A : RelativeProfileArithmetic) : ExternalOccupancyArithmetic := by
  intro t u ht hdom hu hu'
  obtain ⟨L,U,K₀,hL,hU,hK,hprof⟩ := A t u ht hdom hu hu'
  have huδ : u < δ := by
    have he : (2:ℝ)/t < 1 := (div_lt_iff₀ (by linarith : 0<t)).mpr (by linarith)
    linarith
  have hc : 0 ≤ U/L := div_nonneg hU hL.le
  let K := firstMomentConstant u δ K₀ (U/L)
  have he1 : (3:ℝ)^(u-δ) < 1 := by
    rw [← Real.rpow_zero (3:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have he2 : (3:ℝ)^(-u) < 1 := by
    rw [← Real.rpow_zero (3:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  refine ⟨K,?_,?_⟩
  · dsimp [K, firstMomentConstant]
    exact add_nonneg (div_nonneg hc (by linarith))
      (div_nonneg (by positivity) (by linarith))
  · exact BD_cofinal_occupancy_of_first_moment
      (BD_cofinal_first_moment_of_relative_profiles hprof hL hU hK) hu huδ hc

#print axioms RelativeProfileStage.toFirstMoment
#print axioms BD_cofinal_first_moment_of_relative_profiles
#print axioms BD_external_occupancy_of_relative_profiles

end
end BugeaudDurand.RelativeProfileSchedule
