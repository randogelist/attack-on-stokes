import MasterPackage.WeilNormalizedPacketV44_uncompiled
import MasterPackage.WeilFiniteZeroCountingV43_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.WeilLocalPacketBudgetV44

open LanglandsAssembly.AHVRPNTSharpCutoff
open AttackOnTPC.FixedAnchor
open AttackOnTPC.WeilKernel
open AttackOnTPC.TraceReceiver
open AttackOnTPC.UniversalShiftedEdge
open WeilCertifiedTailV40
open WeilQuantitativeHeightV41
open WeilFiniteKernelStabilityV42
open WeilNormalizedKernelErrorV43
open WeilFiniteZeroCountingV43
open WeilNormalizedPacketV44
open WeilLocalThreeHalvesHeight_uncompiled
open WeilLocalNumericalMargin_uncompiled
open WeilNumericalCountingV43

/-! UNCOMPILED. A fixed precision allocation for the normalized packet
at the three-halves height. A supplied explicit zero-count constant
also provides a uniform ordinate tolerance independent of the actual
number of zeros. The packet and its certified enclosures are inputs. -/

/-- Count bound for all entries of a complete list inside its support.
No assertion of completeness is inferred from this upper bound. -/
theorem retainedMultiplicity_le_zeroCount
    (hS : ZeroKernelSummable) (M : ℕ) (P : NormalizedPacket M) :
    retainedZeroMultiplicity P.zeros ≤ boundedZeroCount (M+1) := by
  have he : retainedZeroMultiplicity P.zeros =
      ∑ t ∈ P.zeros, boundedZeroWeight (M+1) t := by
    unfold retainedZeroMultiplicity
    apply Finset.sum_congr rfl
    intro t ht
    have hi : |t| ≤ ((M+1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using P.inside t ht
    simp [boundedZeroWeight, hi]
  rw [he]
  exact (boundedZeroWeight_summable hS _).sum_le_tsum _
    (fun t _ => boundedZeroWeight_nonneg _ t)

def zeroMassEnvelope (C : ℝ) (M : ℕ) : ℝ :=
  C * ((M+1 : ℕ) : ℝ) * Real.log (2 * ((M+1 : ℕ) : ℝ))

theorem ZERO_MASS_ENVELOPE_SOUND
    (hS : ZeroKernelSummable) (C : ℝ) (hCount : ExplicitZeroCountBound C)
    (M : ℕ) (P : NormalizedPacket M) :
    retainedZeroMultiplicity P.zeros ≤ zeroMassEnvelope C M :=
  (retainedMultiplicity_le_zeroCount hS M P).trans
    (hCount (M+1) (by omega))

def ordinateTolerance (C : ℝ) (M X : ℕ) : ℝ :=
  Real.sqrt (X : ℝ) / (768 * (zeroMassEnvelope C M + 1))

theorem ORDINATE_TOLERANCE_SOUND
    (hS : ZeroKernelSummable) (C : ℝ) (hCount : ExplicitZeroCountBound C)
    (M X : ℕ) (P : NormalizedPacket M)
    (hLoc : ∀ t ∈ P.zeros, |t-P.center t| ≤ ordinateTolerance C M X) :
    P.locationError ≤ Real.sqrt (X : ℝ) / 768 := by
  have hW := retainedZeroMultiplicity_nonneg P.zeros
  have hU := ZERO_MASS_ENVELOPE_SOUND hS C hCount M P
  have hU0 : 0 ≤ zeroMassEnvelope C M := hW.trans hU
  have hd : 0 < 768 * (zeroMassEnvelope C M+1) := by linarith
  have hs := Real.sqrt_nonneg (X : ℝ)
  have ht : 0 ≤ ordinateTolerance C M X := by
    unfold ordinateTolerance
    exact div_nonneg hs hd.le
  change zeroLocationBudget P.zeros P.center ≤ _
  calc
    _ ≤ retainedZeroMultiplicity P.zeros * ordinateTolerance C M X :=
      zeroLocationBudget_le_uniform _ _ _ hLoc
    _ ≤ zeroMassEnvelope C M * ordinateTolerance C M X :=
      mul_le_mul_of_nonneg_right hU ht
    _ ≤ _ := by
      unfold ordinateTolerance
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hd).mpr
      have hh := mul_le_mul_of_nonneg_right
        (show zeroMassEnvelope C M ≤ zeroMassEnvelope C M + 1 by linarith) hs
      calc
        _ ≤ (zeroMassEnvelope C M + 1) * Real.sqrt (X : ℝ) := hh
        _ = _ := by ring

/-- Four independent allocations: location and weight share one slot,
and normalized kernel, correction, and rounding each use one slot. -/
structure LocalBudget {M : ℕ} (P : NormalizedPacket M) (X Y : ℕ) : Prop where
  location : P.locationError ≤ Real.sqrt (X : ℝ) / 768
  weight : P.weightError ≤ Real.sqrt (X : ℝ) / 256
  kernel : ∀ n : ℕ, X < n → n ≤ Y+2 → P.kernelError n ≤ 1/128
  correction : ∀ n : ℕ, X < n → n ≤ Y+2 → P.correctionError n ≤ 1/128
  rounding : ∀ n : ℕ, X < n → n ≤ Y+2 → P.roundingError n ≤ 1/128

theorem LOCAL_PACKET_BUDGET_TO_NUMERICAL_ACCURACY
    (a X Y : ℕ) (hX : 1 ≤ X)
    (P : NormalizedPacket (localThreeHalvesHeight a Y))
    (h : LocalBudget P X Y) :
    LocalNumericalAccuracy a X Y P.output := by
  intro n hnX hnY
  have hn : 2 ≤ n := by omega
  have hs : 0 < Real.sqrt (n : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
  have hsle := Real.sqrt_le_sqrt (show (X : ℝ) ≤ (n : ℝ) by
    exact_mod_cast hnX.le)
  have hLoc : (3 / Real.sqrt (n : ℝ)) * P.locationError ≤ 1/256 := by
    calc
      _ ≤ (3 / Real.sqrt (n : ℝ)) * (Real.sqrt (X : ℝ) / 768) :=
        mul_le_mul_of_nonneg_left h.location (by positivity)
      _ ≤ (3 / Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) / 768) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsle (by norm_num))
          (by positivity)
      _ = _ := by field_simp [hs.ne'] <;> ring
  have hWeight : (1 / Real.sqrt (n : ℝ)) * P.weightError ≤ 1/256 := by
    calc
      _ ≤ (1 / Real.sqrt (n : ℝ)) * (Real.sqrt (X : ℝ) / 256) :=
        mul_le_mul_of_nonneg_left h.weight (by positivity)
      _ ≤ (1 / Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) / 256) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsle (by norm_num))
          (by positivity)
      _ = _ := by field_simp [hs.ne'] <;> ring
  have he := P.NORMALIZED_PACKET_OUTPUT_ERROR n hn
  exact he.trans (by linarith only [hLoc, hWeight, h.kernel n hnX hnY,
    h.correction n hnX hnY, h.rounding n hnX hnY])

theorem LOCAL_PACKET_TO_EXACT_WINDOW_SETS
    (hS : ZeroKernelSummable) (hW : WeilBandFormula)
    (hRH : PrincipalStripRH) (C : ℝ) (hC : 0 ≤ C)
    (hCount : ExplicitZeroCountBound C)
    (a X Y : ℕ) (ha : 0 < a) (hScale : 9216 * C ≤ (a : ℝ))
    (haX : a ≤ X) (hX : 5 ≤ X) (hXY : X < Y) (hY : Y ≤ 2 * X)
    (P : NormalizedPacket (localThreeHalvesHeight a Y))
    (h : LocalBudget P X Y) :
    numericalPrimeSet P.output X Y = literalPrimeSet X Y ∧
      numericalTwinSet P.output X Y = literalTwinSet X Y :=
  THREE_HALVES_NUMERICAL_SETS_EXACT hS hW hRH C hC hCount
    a X Y ha hScale haX hX hXY hY P.output
    (LOCAL_PACKET_BUDGET_TO_NUMERICAL_ACCURACY a X Y (by omega) P h)

end MasterPackage.WeilLocalPacketBudgetV44
