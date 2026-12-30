import BUGEAUD_DURAND.PrimeCollision
import BUGEAUD_DURAND.PrimeArithmeticSchedule

/-! Exact single-window arithmetic receiver for the prime-only lower
bound. Every unknown count is expressed by the same frozen prime
trace, with radius 2Q for lower occupancy and 4Q for upper profiles.
The cofinal quantitative property is OPEN. -/
namespace BugeaudDurand.PrimeWindowStage

open scoped ENNReal BigOperators
open BugeaudDurand.Prefix BugeaudDurand.Cover BugeaudDurand.PrimeHitSandwich
open BugeaudDurand.PrimeFrozenTrace BugeaudDurand.PrimeCollision
open BugeaudDurand.WeightedFlow BugeaudDurand.EarlyEnvelope
open BugeaudDurand.PrimeArithmeticSchedule

noncomputable section

def lowerWindowMass {h m : ℕ} (hh : h ≤ m) (Q : ℕ) (w : Word h) : ℕ := by
  classical
  exact ∑ a ∈ (extensions hh w).filter
    (fun a => 2 < ternaryNumerator a ∧ ternaryNumerator a+2 < 3^m),
      (frozenPrimeHits (3^m) Q (2*Q) (ternaryNumerator a)).card

def upperWindowMass {h m : ℕ} (hh : h ≤ m) (Q : ℕ) (w : Word h) : ℕ :=
  ∑ a ∈ extensions hh w, (frozenPrimeHits (3^m) Q (4*Q) (ternaryNumerator a)).card

theorem BD_lowerWindow_le_primeMass {h m Q : ℕ} (hh : h ≤ m) (w : Word h)
    (hQ : 0 < Q) (hs : 2*2*(2*Q) < 3^m) (hsep : 8*2*Q^2 < 3^m) :
    lowerWindowMass hh Q w ≤ prefixMass hh (primeHitMultiplicity Q 2) w := by
  classical
  unfold lowerWindowMass prefixMass
  calc
    _ ≤ ∑ a ∈ (extensions hh w).filter
        (fun a => 2 < ternaryNumerator a ∧ ternaryNumerator a+2 < 3^m),
        primeHitMultiplicity Q 2 a := by
      apply Finset.sum_le_sum
      intro a ha
      have h := (Finset.mem_filter.mp ha).2
      exact (BD_primeHit_sandwich a hQ hs hsep h.1 h.2).1
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

theorem BD_primeMass_le_upperWindow {h m Q : ℕ} (hh : h ≤ m) (w : Word h)
    (hQ : 0 < Q) (hs : 2*2*(2*Q) < 3^m) (hsep : 8*2*Q^2 < 3^m) :
    prefixMass hh (primeHitMultiplicity Q 2) w ≤ upperWindowMass hh Q w := by
  classical
  unfold prefixMass upperWindowMass
  apply Finset.sum_le_sum
  intro a ha
  rw [← BD_primeHit_card_eq_denominators a hQ hsep]
  exact Finset.card_le_card (BD_primeHit_upper_subset a hs)

def windowEnergyConstant (u v K₀ C : ℝ) : ℝ :=
  C/(1-(3:ℝ)^(u-v)) + ((2*2+2:ℕ):ℝ)*K₀/(1-(3:ℝ)^(-u))

/-- The arithmetic target uses only frozen prime-window masses. All
parents share a shell and depth, with arbitrarily large cutoffs. -/
structure FrozenPrimeStage (t u v K₀ C : ℝ) (h Qmin r : ℕ) where
  q : ℕ
  m : ℕ
  b : ℕ
  hq : 0 < q
  shellMin : Qmin ≤ q
  strictDepth : h < m
  depthMin : h+r ≤ m
  earlyDepth : h ≤ b
  fineDepth : b ≤ m
  scale : (3:ℝ)*cylinderRadius m < (2*(q:ℝ))^(-t)
  separated : 8*(2+1)*q^2 < 3^b
  traceScale : 2*2*(2*q) < 3^m
  terminalLower : ∀ w : Word h,
    weight h m u ≤ K₀*(lowerWindowMass (earlyDepth.trans fineDepth) q w:ℝ)
  descendantUpper : ∀ (w : Word h) (k : ℕ) (h1 : h ≤ k) (h2 : k < b),
    ∀ a ∈ extensions h1 w,
      (upperWindowMass (h2.le.trans fineDepth) q a:ℝ) ≤
        exponentialEnvelope h C v k *
          (lowerWindowMass (earlyDepth.trans fineDepth) q w:ℝ)

def CofinalFrozenPrime (t u v K₀ C : ℝ) : Prop :=
  ∀ h Qmin r : ℕ, Nonempty (FrozenPrimeStage t u v K₀ C h Qmin r)

theorem FrozenPrimeStage.fullSeparation {t u v K₀ C : ℝ} {h Qmin r : ℕ}
    (S : FrozenPrimeStage t u v K₀ C h Qmin r) :
    8*2*S.q^2 < 3^S.m := by
  calc
    _ ≤ 8*(2+1)*S.q^2 := by gcongr; omega
    _ < 3^S.b := S.separated
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) S.fineDepth

def FrozenPrimeStage.toArithmeticStage {t u v K₀ C : ℝ} {h Qmin r : ℕ}
    (S : FrozenPrimeStage t u v K₀ C h Qmin r)
    (hu : 0 < u) (hv : u < v) (hK : 0 ≤ K₀) (hC : 0 ≤ C) :
    ArithmeticStage t u (windowEnergyConstant u v K₀ C) h Qmin r where
  q := S.q
  m := S.m
  strictDepth := S.strictDepth
  shellMin := S.shellMin
  depthMin := S.depthMin
  scale := S.scale
  localBound := by
    intro w
    have hL : (lowerWindowMass (S.earlyDepth.trans S.fineDepth) S.q w:ℝ) ≤
        (prefixMass (S.earlyDepth.trans S.fineDepth) (primeHitMultiplicity S.q 2) w:ℝ) := by
      exact_mod_cast BD_lowerWindow_le_primeMass (S.earlyDepth.trans S.fineDepth)
        w S.hq S.traceScale S.fullSeparation
    have hOcc := (S.terminalLower w).trans (mul_le_mul_of_nonneg_left hL hK)
    have hPos : 0 < prefixMass (S.earlyDepth.trans S.fineDepth)
        (primeHitMultiplicity S.q 2) w := by
      have hp : 0 < weight h S.m u := Real.rpow_pos_of_pos (by norm_num) _
      by_contra hn
      have hz : prefixMass (S.earlyDepth.trans S.fineDepth) (primeHitMultiplicity S.q 2) w = 0 := by omega
      rw [hz,Nat.cast_zero,mul_zero] at hOcc
      exact (not_lt_of_ge hOcc) hp
    apply BD_prime_local_of_envelope S.earlyDepth S.fineDepth w u v K₀ C
      hu hv hC S.hq S.separated hPos hOcc
    intro k hl hk a ha
    have hU : (prefixMass (hk.le.trans S.fineDepth) (primeHitMultiplicity S.q 2) a:ℝ) ≤
        (upperWindowMass (hk.le.trans S.fineDepth) S.q a:ℝ) := by
      exact_mod_cast BD_primeMass_le_upperWindow (hk.le.trans S.fineDepth)
        a S.hq S.traceScale S.fullSeparation
    have he : 0 ≤ exponentialEnvelope h C v k :=
      mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)
    exact (hU.trans (S.descendantUpper w k hl hk a ha)).trans
      (mul_le_mul_of_nonneg_left hL he)

theorem BD_cofinal_occupancy_from_frozen_prime {t u v K₀ C : ℝ}
    (A : CofinalFrozenPrime t u v K₀ C)
    (hu : 0 < u) (hv : u < v) (hK : 0 ≤ K₀) (hC : 0 ≤ C) :
    CofinalOccupancy t u (windowEnergyConstant u v K₀ C) := by
  intro h Qmin r
  obtain ⟨S⟩ := A h Qmin r
  exact ⟨S.toArithmeticStage hu hv hK hC⟩

#print axioms BD_lowerWindow_le_primeMass
#print axioms BD_primeMass_le_upperWindow
#print axioms FrozenPrimeStage.toArithmeticStage
#print axioms BD_cofinal_occupancy_from_frozen_prime

end
end BugeaudDurand.PrimeWindowStage
