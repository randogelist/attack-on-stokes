import MasterPackage.WeilFiniteKernelStabilityV42_uncompiled

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped BigOperators Topology

namespace MasterPackage.WeilFiniteNumericalPacketV42

open LanglandsAssembly.AHVRPNTSharpCutoff
open AttackOnTPC.FixedAnchor
open AttackOnTPC.WeilKernel
open AttackOnTPC.UniversalShiftedEdge
open WeilCertifiedTailV40
open WeilQuantitativeHeightV41
open WeilUniformCertificateHeightV41
open WeilNumericalEnclosureV41
open WeilFiniteKernelStabilityV42

/-! SOURCE ONLY — UNCOMPILED.
Independent enclosures for the finite complete zero list, ordinates,
multiplicities, compact kernel values, pole, archimedean integral,
and normalization. No numerical zero completeness or TPC is asserted. -/

def archimedeanPole (n : ℕ) : ℝ :=
  2*isolationRadius n/Real.pi *
    (Real.sinh (isolationRadius n/4)/(isolationRadius n/4))^2 *
    Real.cosh (frequency n/2)

def archimedeanIntegrand (n : ℕ) (t : ℝ) : ℝ :=
  realTest n t*(Complex.digamma (point 0 t/2)).re

theorem correction_eq_pole_and_integral (n : ℕ) :
    correction n = archimedeanPole n+
      (1/(2*Real.pi))*(∫ t : ℝ, archimedeanIntegrand n t) := rfl

structure FiniteNumericalPacket (X : ℕ) where
  zeros : Finset ℝ
  complete : CompleteZeroWindow (commonHeight X) zeros
  inside : ∀ t ∈ zeros, |t| ≤ (commonHeight X : ℝ)+1
  center : ℝ → ℝ
  ordinateRadius : ℝ → ℝ
  ordinate_error : ∀ t ∈ zeros, |center t-t| ≤ ordinateRadius t
  weight : ℝ → ℝ
  weightRadius : ℝ → ℝ
  weight_error : ∀ t ∈ zeros,
    |weight t-(multiplicity principal t : ℝ)| ≤ weightRadius t
  kernelValue : ℕ → ℝ → ℝ
  kernelRadius : ℕ → ℝ → ℝ
  kernel_error : ∀ n : ℕ, 2 ≤ n → n ≤ X+2 → ∀ t ∈ zeros,
    |kernelValue n t-compactWeilKernel (commonHeight X) n (center t)| ≤
      kernelRadius n t
  poleValue : ℕ → ℝ
  poleRadius : ℕ → ℝ
  pole_error : ∀ n : ℕ, 2 ≤ n → n ≤ X+2 →
    |poleValue n-archimedeanPole n| ≤ poleRadius n
  integralValue : ℕ → ℝ
  integralRadius : ℕ → ℝ
  integral_error : ∀ n : ℕ, 2 ≤ n → n ≤ X+2 →
    |integralValue n-(∫ t : ℝ, archimedeanIntegrand n t)| ≤ integralRadius n
  scaleValue : ℕ → ℝ
  scaleRadius : ℕ → ℝ
  scale_error : ∀ n : ℕ, 2 ≤ n → n ≤ X+2 →
    |scaleValue n-readoutScale n| ≤ scaleRadius n

namespace FiniteNumericalPacket

variable {X : ℕ} (P : FiniteNumericalPacket X)

def approximateZeroSum (n : ℕ) : ℝ :=
  ∑ t ∈ P.zeros, P.weight t*P.kernelValue n t

def kernelTotalRadius (n : ℕ) (t : ℝ) : ℝ :=
  P.kernelRadius n t+kernelLipschitzBound n*P.ordinateRadius t

def zeroTermRadius (n : ℕ) (t : ℝ) : ℝ :=
  (|P.weight t|+P.weightRadius t)*P.kernelTotalRadius n t+
    P.weightRadius t*|P.kernelValue n t|

def zeroSumRadius (n : ℕ) : ℝ := ∑ t ∈ P.zeros, P.zeroTermRadius n t

def approximateCorrection (n : ℕ) : ℝ :=
  P.poleValue n+(1/(2*Real.pi))*P.integralValue n

def correctionRadius (n : ℕ) : ℝ :=
  P.poleRadius n+(1/(2*Real.pi))*P.integralRadius n

def approximateInput (n : ℕ) : ℝ :=
  P.approximateCorrection n-P.approximateZeroSum n

def inputRadius (n : ℕ) : ℝ := P.correctionRadius n+P.zeroSumRadius n

def numericalReadout (n : ℕ) : ℝ := P.scaleValue n*P.approximateInput n

def numericalRadius (n : ℕ) : ℝ :=
  (|P.scaleValue n|+P.scaleRadius n)*P.inputRadius n+
    P.scaleRadius n*|P.approximateInput n|

theorem interval_product_bound (a b u v e f : ℝ)
    (ha : |u-a| ≤ e) (hb : |v-b| ≤ f) :
    |u*v-a*b| ≤ (|u|+e)*f+e*|v| := by
  have he : 0 ≤ e := (abs_nonneg _).trans ha
  have haa : |a| ≤ |u|+e := by
    calc
      _ = |u+(a-u)| := by congr 1; ring
      _ ≤ |u|+|a-u| := abs_add_le _ _
      _ ≤ _ := by rw [abs_sub_comm a u]; exact add_le_add_left ha _
  rw [abs_sub_comm (u*v) (a*b)]
  calc
    _ ≤ |a|*|b-v|+|a-u|*|v| := abs_product_difference_le _ _ _ _
    _ ≤ _ := by
      rw [abs_sub_comm b v,abs_sub_comm a u]
      exact add_le_add (mul_le_mul haa hb (abs_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_right ha (abs_nonneg _))

theorem kernelTotalRadius_sound (n : ℕ) (hn : 2 ≤ n) (hnX : n ≤ X+2)
    (t : ℝ) (ht : t ∈ P.zeros) :
    |P.kernelValue n t-compactWeilKernel (commonHeight X) n t| ≤
      P.kernelTotalRadius n t := by
  have h := COMPACT_WEIL_KERNEL_ABS_DIFFERENCE_LE
    (commonHeight X) n hn (P.center t) t
  have h' := mul_le_mul_of_nonneg_left (P.ordinate_error t ht)
    (kernelLipschitzBound_nonneg n hn)
  unfold kernelTotalRadius
  calc
    _ = |(P.kernelValue n t-compactWeilKernel (commonHeight X) n (P.center t))+
      (compactWeilKernel (commonHeight X) n (P.center t)-
        compactWeilKernel (commonHeight X) n t)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans
      (add_le_add (P.kernel_error n hn hnX t ht) (h.trans h'))

theorem zeroTermRadius_sound (n : ℕ) (hn : 2 ≤ n) (hnX : n ≤ X+2)
    (t : ℝ) (ht : t ∈ P.zeros) :
    |P.weight t*P.kernelValue n t-
      (multiplicity principal t : ℝ)*compactWeilKernel (commonHeight X) n t| ≤
      P.zeroTermRadius n t :=
  interval_product_bound _ _ _ _ _ _
    (P.weight_error t ht) (P.kernelTotalRadius_sound n hn hnX t ht)

theorem ZERO_SUM_RADIUS_SOUND (n : ℕ) (hn : 2 ≤ n) (hnX : n ≤ X+2) :
    |P.approximateZeroSum n-zeroStatistic principal (cutoffTest (commonHeight X) n)| ≤
      P.zeroSumRadius n := by
  rw [ZERO_STATISTIC_EQ_COMPLETE_FINITE_SUM _ _ P.zeros P.complete]
  unfold approximateZeroSum zeroSumRadius
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun t ht => P.zeroTermRadius_sound n hn hnX t ht))

theorem CORRECTION_RADIUS_SOUND (n : ℕ) (hn : 2 ≤ n) (hnX : n ≤ X+2) :
    |P.approximateCorrection n-correction n| ≤ P.correctionRadius n := by
  rw [correction_eq_pole_and_integral]
  unfold approximateCorrection correctionRadius
  rw [show P.poleValue n+1/(2*Real.pi)*P.integralValue n-
      (archimedeanPole n+1/(2*Real.pi)*(∫ t : ℝ, archimedeanIntegrand n t)) =
      (P.poleValue n-archimedeanPole n)+
      (1/(2*Real.pi))*(P.integralValue n-(∫ t : ℝ, archimedeanIntegrand n t)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1/(2*Real.pi) : ℝ))]
  exact add_le_add (P.pole_error n hn hnX)
    (mul_le_mul_of_nonneg_left (P.integral_error n hn hnX) (by positivity))

theorem inputRadius_sound (n : ℕ) (hn : 2 ≤ n) (hnX : n ≤ X+2) :
    |P.approximateInput n-(correction n-
      zeroStatistic principal (cutoffTest (commonHeight X) n))| ≤ P.inputRadius n := by
  unfold approximateInput inputRadius
  rw [show P.approximateCorrection n-P.approximateZeroSum n-
      (correction n-zeroStatistic principal (cutoffTest (commonHeight X) n)) =
      (P.approximateCorrection n-correction n)-
      (P.approximateZeroSum n-zeroStatistic principal (cutoffTest (commonHeight X) n))
      by ring]
  exact (abs_sub_le _ _).trans
    (add_le_add (P.CORRECTION_RADIUS_SOUND n hn hnX) (P.ZERO_SUM_RADIUS_SOUND n hn hnX))

theorem NUMERICAL_RADIUS_SOUND (n : ℕ) (hn : 2 ≤ n) (hnX : n ≤ X+2) :
    |P.numericalReadout n-middleReadout (commonHeight X) n| ≤
      P.numericalRadius n := by
  unfold middleReadout numericalReadout numericalRadius
  rw [if_pos hn]
  exact interval_product_bound _ _ _ _ _ _
    (P.scale_error n hn hnX) (P.inputRadius_sound n hn hnX)

theorem ZERO_WINDOW_MASS_BOUND (hS : ZeroKernelSummable) :
    (∑ t ∈ P.zeros, (multiplicity principal t : ℝ)) ≤
      boundedZeroCount (commonHeight X+1) := by
  have hs : (∑ t ∈ P.zeros, (multiplicity principal t : ℝ)) =
      ∑ t ∈ P.zeros, boundedZeroWeight (commonHeight X+1) t := by
    apply Finset.sum_congr rfl
    intro t ht
    have hh : |t| ≤ ((commonHeight X+1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add,Nat.cast_one] using P.inside t ht
    simp [boundedZeroWeight,hh]
  rw [hs]
  exact (boundedZeroWeight_summable hS _).sum_le_tsum _
    (fun t _ => boundedZeroWeight_nonneg _ t)

def AdmissibleBudget : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ X+2 → P.numericalRadius n ≤ 1/16

theorem PACKET_SUPPLIES_WINDOW_NUMERICAL_ERROR (h : P.AdmissibleBudget) :
    WindowNumericalError X P.numericalReadout (1/16) :=
  fun n hn hnX => (P.NUMERICAL_RADIUS_SOUND n hn hnX).trans (h n hn hnX)

end FiniteNumericalPacket

theorem TPC_IFF_COFINAL_FINITE_PACKET_TWINS
    (hS : ZeroKernelSummable) (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (C : ℝ) (hC : 0 ≤ C) (hCount : ExplicitZeroCountBound C)
    (P : ∀ X : ℕ, FiniteNumericalPacket X)
    (hP : ∀ X : ℕ, (P X).AdmissibleBudget) :
    AttackOnTPC.TwinPrimeConjecture ↔
      CofinalNumericalTwins C (fun X => (P X).numericalReadout) :=
  TPC_IFF_COFINAL_NUMERICAL_TWINS hS hW hRH C hC hCount
    (fun X => (P X).numericalReadout)
    (fun X => (P X).PACKET_SUPPLIES_WINDOW_NUMERICAL_ERROR (hP X))

end MasterPackage.WeilFiniteNumericalPacketV42

#print axioms MasterPackage.WeilFiniteNumericalPacketV42.FiniteNumericalPacket.ZERO_SUM_RADIUS_SOUND
#print axioms MasterPackage.WeilFiniteNumericalPacketV42.FiniteNumericalPacket.CORRECTION_RADIUS_SOUND
#print axioms MasterPackage.WeilFiniteNumericalPacketV42.FiniteNumericalPacket.NUMERICAL_RADIUS_SOUND
#print axioms MasterPackage.WeilFiniteNumericalPacketV42.FiniteNumericalPacket.PACKET_SUPPLIES_WINDOW_NUMERICAL_ERROR
#print axioms MasterPackage.WeilFiniteNumericalPacketV42.TPC_IFF_COFINAL_FINITE_PACKET_TWINS
