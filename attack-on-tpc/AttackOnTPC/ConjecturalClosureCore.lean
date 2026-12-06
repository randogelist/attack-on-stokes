import AttackOnTPC.UnifiedTraceCore
import AttackOnTPC.HXYCore
import AttackOnTPC.ShiftedHausdorffCore

set_option autoImplicit false
noncomputable section

open AttackOnTPC.TraceReceiver
open AttackOnTPC.UnifiedTrace
open AttackOnTPC.HXY
open AttackOnTPC.ShiftedHausdorff

namespace AttackOnTPC.ConjecturalClosure

/-!
Consecutive equivalences for one fixed arithmetic readout. An exact readout
supplies the shared background for the entire chain. The canonical readout
discharges that background by definition.

The chain records equivalences, not a proof of any closure node. In particular,
it does not assert TPC or derive shifted prime correlation from AHVRPNT.
The GGH and GP endpoints below are the existing arithmetic diagonal predicates.
-/

def canonicalReadout : ℕ → ℝ := QuarterGap.ratio

theorem canonicalReadout_exact : ExactRatioReadout canonicalReadout :=
  fun _ _ => rfl

theorem TPC_IFF_TRACE (A : ℕ → ℝ) (hA : ExactRatioReadout A) :
    TwinPrimeConjecture ↔ TraceUnbounded A :=
  TPC_IFF_UNBOUNDED_TRACE A hA

theorem TRACE_IFF_UNIFIED (A : ℕ → ℝ) (hA : ExactRatioReadout A) :
    TraceUnbounded A ↔ UnifiedTraceCertificate A :=
  ⟨unified_of_two_inputs A hA, traceUnbounded_of_unified A⟩

theorem UNIFIED_IFF_GRAM (A : ℕ → ℝ) :
    UnifiedTraceCertificate A ↔ UnifiedGramCertificate A :=
  (UNIFIED_GRAM_IFF_TRACE A).symm

theorem GRAM_IFF_HXY (A : ℕ → ℝ) :
    UnifiedGramCertificate A ↔ HXYClosure A :=
  (UNIFIED_GRAM_IFF_TRACE A).trans
    ((UNIFIED_CERTIFICATE_IFF_TWO_INPUTS A).trans
      (HXY_IFF_TWO_INPUTS A).symm)

theorem HXY_IFF_EDGE (A : ℕ → ℝ) (hA : ExactRatioReadout A) :
    HXYClosure A ↔ EdgeSaturation A :=
  HXY_IFF_SHIFTED_EDGE_OF_READOUT A hA

theorem EDGE_IFF_ARITHMETIC_GGH (A : ℕ → ℝ)
    (hA : ExactRatioReadout A) :
    EdgeSaturation A ↔ GGHTailSaturation :=
  (TPC_IFF_SHIFTED_EDGE_SATURATION A hA).symm.trans
    TPC_IFF_GGH_TAIL_SATURATION

theorem ARITHMETIC_GGH_IFF_GP : GGHTailSaturation ↔ GPTailFloor :=
  TPC_IFF_GGH_TAIL_SATURATION.symm.trans TPC_IFF_GP_TAIL_FLOOR

/-- Each field is one adjacent equivalence. No field asserts a closure node. -/
structure ClosureChain (A : ℕ → ℝ) : Prop where
  tpc_trace : TwinPrimeConjecture ↔ TraceUnbounded A
  trace_unified : TraceUnbounded A ↔ UnifiedTraceCertificate A
  unified_gram : UnifiedTraceCertificate A ↔ UnifiedGramCertificate A
  gram_hxy : UnifiedGramCertificate A ↔ HXYClosure A
  hxy_edge : HXYClosure A ↔ EdgeSaturation A
  edge_arithmetic_ggh : EdgeSaturation A ↔ GGHTailSaturation
  arithmetic_ggh_gp : GGHTailSaturation ↔ GPTailFloor

theorem EXACT_READOUT_CLOSURE_CHAIN (A : ℕ → ℝ)
    (hA : ExactRatioReadout A) : ClosureChain A where
  tpc_trace := TPC_IFF_TRACE A hA
  trace_unified := TRACE_IFF_UNIFIED A hA
  unified_gram := UNIFIED_IFF_GRAM A
  gram_hxy := GRAM_IFF_HXY A
  hxy_edge := HXY_IFF_EDGE A hA
  edge_arithmetic_ggh := EDGE_IFF_ARITHMETIC_GGH A hA
  arithmetic_ggh_gp := ARITHMETIC_GGH_IFF_GP

theorem CANONICAL_CLOSURE_CHAIN : ClosureChain canonicalReadout :=
  EXACT_READOUT_CLOSURE_CHAIN canonicalReadout canonicalReadout_exact

end AttackOnTPC.ConjecturalClosure
