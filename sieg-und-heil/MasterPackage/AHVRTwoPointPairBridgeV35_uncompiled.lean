import MasterPackage.LiteralPairGramV35_uncompiled
import AttackOnHardyLittlewood.PairFrontier
import AttackOnHardyLittlewood.ChebyshevShell

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.AHVRTwoPointPairBridgeV35

open AttackOnHardyLittlewood
open LiteralPairGramV35

attribute [local instance] Classical.propDecidable

/-!
# Literal real Mangoldt curvature and the existing AHVR two-point interface

The core-only Hardy--Littlewood package already proves the natural-valued
triangular overlap and orientation identities. Lift the kernel to real
Mangoldt weights and align the square cutoff to X+d exactly.

For a fixed positive gap d the finite identity is

    E_{X+d}(d+1) + E_{X+d}(d-1) - 2 E_{X+d}(d)
      = 2 sum_{1<=n<=X} Lambda(n) Lambda(n+d).

Thus dividing by 2X gives the literal start-cutoff pair law exactly.
No continuous Chebyshev-energy representation or logarithmic-derivative
estimate is assumed to follow from this finite identity.

The existing PairStatements/AHVRPairInterface are used with actual RH,
weighted pair and finite-curvature propositions. Other fields remain
unchanged and are not needed for the minimal TPC exit. No identification
of the abstract two-point spectral proposition with an actual zeta estimate
is asserted. The corresponding receiving implication remains explicit WX.
-/

def realPairWeight (i j : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt i * ArithmeticFunction.vonMangoldt j

def realChebyshevTerm (d i j : ℕ) : ℝ :=
  (triangularKernel d (natDistance i j) : ℝ) * realPairWeight i j

def realChebyshevEnergy (N d : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, realChebyshevTerm d i j

def realForwardTerm (d i j : ℕ) : ℝ :=
  if j = i+d then realPairWeight i j else 0

def realForwardShell (N d : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, realForwardTerm d i j

theorem realPairWeight_symm (i j : ℕ) :
    realPairWeight i j = realPairWeight j i := by
  unfold realPairWeight
  ring

/-- The core kernel identity is independent of the coefficient field. -/
theorem realChebyshevTerm_curvature (d i j : ℕ) (hd : 0 < d) :
    realChebyshevTerm (d+1) i j + realChebyshevTerm (d-1) i j =
      2 * realChebyshevTerm d i j +
        (realForwardTerm d i j + realForwardTerm d j i) := by
  have hn := triangularKernel_curvature d (natDistance i j) hd
  rw [distanceShellSelector_eq_forward_add_backward d i j hd] at hn
  have hr :
      (triangularKernel (d+1) (natDistance i j) : ℝ) +
        (triangularKernel (d-1) (natDistance i j) : ℝ) =
      2 * (triangularKernel d (natDistance i j) : ℝ) +
        ((forwardGapSelector d i j : ℝ) + (forwardGapSelector d j i : ℝ)) := by
    exact_mod_cast hn
  have hf : (forwardGapSelector d i j : ℝ) * realPairWeight i j =
      realForwardTerm d i j := by
    by_cases h : j = i+d <;> simp [forwardGapSelector, realForwardTerm, h]
  have hb : (forwardGapSelector d j i : ℝ) * realPairWeight i j =
      realForwardTerm d j i := by
    rw [realPairWeight_symm i j]
    by_cases h : i = j+d <;> simp [forwardGapSelector, realForwardTerm, h]
  unfold realChebyshevTerm
  calc
    _ = ((triangularKernel (d+1) (natDistance i j) : ℝ) +
          (triangularKernel (d-1) (natDistance i j) : ℝ)) *
          realPairWeight i j := by ring
    _ = _ := by
      rw [hr, add_mul, add_mul, hf, hb]
      ring

/-- Finite Fubini: the backwards shell equals the forward shell. -/
theorem reverseShell_eq_forward (N d : ℕ) :
    (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N,
      realForwardTerm d j i) = realForwardShell N d := by
  unfold realForwardShell
  rw [Finset.sum_comm]

/-- Curvature of the actual real-valued finite Mangoldt energy. -/
theorem realChebyshevEnergy_curvature (N d : ℕ) (hd : 0 < d) :
    realChebyshevEnergy N (d+1) + realChebyshevEnergy N (d-1) =
      2 * realChebyshevEnergy N d + 2 * realForwardShell N d := by
  have hsum :
      (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N,
        (realChebyshevTerm (d+1) i j + realChebyshevTerm (d-1) i j)) =
      (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N,
        (2 * realChebyshevTerm d i j +
          (realForwardTerm d i j + realForwardTerm d j i))) := by
    apply Finset.sum_congr rfl
    intro i _hi
    apply Finset.sum_congr rfl
    intro j _hj
    exact realChebyshevTerm_curvature d i j hd
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [reverseShell_eq_forward N d] at hsum
  change realChebyshevEnergy N (d+1) + realChebyshevEnergy N (d-1) =
    2 * realChebyshevEnergy N d + 2 * realForwardShell N d
  change realChebyshevEnergy N (d+1) + realChebyshevEnergy N (d-1) =
    2 * realChebyshevEnergy N d +
      (realForwardShell N d + realForwardShell N d) at hsum
  linarith only [hsum]

theorem realForwardInner_eq (N d i : ℕ) :
    (∑ j ∈ Finset.Icc 1 N, realForwardTerm d i j) =
      if i+d ∈ Finset.Icc 1 N then realPairWeight i (i+d) else 0 := by
  classical
  by_cases h : i+d ∈ Finset.Icc 1 N
  · rw [if_pos h, Finset.sum_eq_single (i+d)]
    · simp [realForwardTerm]
    · intro j _hj hne
      simp [realForwardTerm, hne]
    · intro hn
      exact (hn h).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : j ≠ i+d := by
      intro he
      exact h (he ▸ hj)
    simp [realForwardTerm, hne]

/-- Exact cutoff alignment: square cutoff X+d gives the start cutoff X. -/
theorem REAL_FORWARD_SHELL_EQ_LITERAL_PAIR_MASS (X d : ℕ) :
    realForwardShell (X+d) d = pairWeightedMass d X := by
  classical
  unfold realForwardShell pairWeightedMass
  simp_rw [realForwardInner_eq]
  have hsub : Finset.Icc 1 X ⊆ Finset.Icc 1 (X+d) :=
    Finset.Icc_subset_Icc le_rfl (by omega)
  calc
    _ = ∑ i ∈ Finset.Icc 1 X,
        (if i+d ∈ Finset.Icc 1 (X+d)
          then realPairWeight i (i+d) else 0) := by
      symm
      apply Finset.sum_subset hsub
      intro i hi hnot
      have hi' := Finset.mem_Icc.mp hi
      have hno : i+d ∉ Finset.Icc 1 (X+d) := by
        intro hm
        have hm' := Finset.mem_Icc.mp hm
        apply hnot
        exact Finset.mem_Icc.mpr ⟨hi'.1, by omega⟩
      simp [hno]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_Icc.mp hi
      have hm : i+d ∈ Finset.Icc 1 (X+d) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp [hm, realPairWeight, pairWeight]

def normalizedRealCurvature (d X : ℕ) : ℝ :=
  (realChebyshevEnergy (X+d) (d+1) +
    realChebyshevEnergy (X+d) (d-1) -
      2 * realChebyshevEnergy (X+d) d) / (2 * (X : ℝ))

theorem NORMALIZED_REAL_CURVATURE_EQ_LITERAL_PAIR (d X : ℕ) (hd : 0 < d) :
    normalizedRealCurvature d X = pairWeightedMass d X / (X : ℝ) := by
  have h := realChebyshevEnergy_curvature (X+d) d hd
  rw [REAL_FORWARD_SHELL_EQ_LITERAL_PAIR_MASS X d] at h
  unfold normalizedRealCurvature
  rw [show realChebyshevEnergy (X+d) (d+1) +
    realChebyshevEnergy (X+d) (d-1) -
      2 * realChebyshevEnergy (X+d) d = 2 * pairWeightedMass d X by linarith]
  by_cases hx : (X : ℝ) = 0
  · simp [hx]
  · field_simp [hx] <;> ring

def LiteralCurvatureLaw (d : ℕ) : Prop :=
  Tendsto (normalizedRealCurvature d) atTop (𝓝 (pairSingularConstant d))

theorem LITERAL_CURVATURE_IFF_PAIR_LAW (d : ℕ) (hd : 0 < d) :
    LiteralCurvatureLaw d ↔ LiteralPairLaw d := by
  have he : normalizedRealCurvature d =
      (fun X : ℕ => pairWeightedMass d X / (X : ℝ)) :=
    funext (fun X => NORMALIZED_REAL_CURVATURE_EQ_LITERAL_PAIR d X hd)
  unfold LiteralCurvatureLaw LiteralPairLaw
  rw [he]

theorem TWIN_CURVATURE_TO_TPC (h : LiteralCurvatureLaw 2) :
    AttackOnTPC.TwinPrimeConjecture :=
  LITERAL_TWIN_PAIR_LAW_TO_TPC
    ((LITERAL_CURVATURE_IFF_PAIR_LAW 2 (by decide)).mp h)

/-- Instantiate the existing package's RH, weighted pair and curvature fields.
    Its other (unused) propositions are preserved, not certified. -/
def literalPairStatements (base : PairStatements) : PairStatements :=
  { base with
    riemannHypothesis := RiemannHypothesis
    weightedHardyLittlewood := fun g => LiteralPairLaw g.value
    chebyshevCurvature := fun g => LiteralCurvatureLaw g.value }

theorem fixedEvenGap_pos (g : FixedEvenGap) : 0 < g.value := by
  unfold FixedEvenGap.value
  have := g.half_pos
  omega

theorem fixedEvenGap_even (g : FixedEvenGap) : 2 ∣ g.value :=
  ⟨g.half, rfl⟩

theorem ALL_LITERAL_WEIGHTED_IFF_PAIR_GP (base : PairStatements) :
    PairStatements.AllWeighted (literalPairStatements base) ↔ EvenPairGP := by
  rw [LITERAL_PAIR_GP_IFF_ALL_EVEN_PAIR_LAWS]
  constructor
  · intro h d hd he
    obtain ⟨q, hq⟩ := he
    have hqpos : 0 < q := by omega
    let g : FixedEvenGap := ⟨q, hqpos⟩
    have hg : LiteralPairLaw g.value := h g
    change LiteralPairLaw (2*q) at hg
    simpa only [hq] using hg
  · intro h g
    exact h g.value (fixedEvenGap_pos g) (fixedEvenGap_even g)

theorem ALL_LITERAL_WEIGHTED_IFF_CURVATURE (base : PairStatements) :
    PairStatements.AllWeighted (literalPairStatements base) ↔
      PairStatements.AllCurvature (literalPairStatements base) := by
  constructor
  · intro h g
    exact (LITERAL_CURVATURE_IFF_PAIR_LAW g.value (fixedEvenGap_pos g)).mpr (h g)
  · intro h g
    exact (LITERAL_CURVATURE_IFF_PAIR_LAW g.value (fixedEvenGap_pos g)).mp (h g)

/-- Only the receiving implication is needed; no unrelated equivalence rib. -/
def WX_LOGDERIV_TO_LITERAL_PAIR_GP (base : PairStatements) : Prop :=
  RiemannHypothesis → base.uniformLogDerivativeGram → EvenPairGP

def WX_LOGDERIV_TO_LITERAL_TWIN_CURVATURE (base : PairStatements) : Prop :=
  RiemannHypothesis → base.uniformLogDerivativeGram → LiteralCurvatureLaw 2

/-- Existing all-weighted receiver and the literal GP receiver are equivalent. -/
theorem WX_LOGDERIV_TO_LITERAL_GP_IFF_WEIGHTED_RECEIVER (base : PairStatements) :
    WX_LOGDERIV_TO_LITERAL_PAIR_GP base ↔
      (RiemannHypothesis → base.uniformLogDerivativeGram →
        PairStatements.AllWeighted (literalPairStatements base)) := by
  constructor
  · intro h hr hg
    exact (ALL_LITERAL_WEIGHTED_IFF_PAIR_GP base).mpr (h hr hg)
  · intro h hr hg
    exact (ALL_LITERAL_WEIGHTED_IFF_PAIR_GP base).mp (h hr hg)

/-- The existing AHVR pair interface with literal receiving hypotheses. -/
theorem AHVRPNT_WX_TWO_POINT_TO_LITERAL_PAIR_GP
    (base : PairStatements)
    (I : AHVRPairInterface (literalPairStatements base))
    (hAX : I.AX_AHVRPNT) (hWX : I.WX_TWO_POINT_INPUT)
    (receive : WX_LOGDERIV_TO_LITERAL_PAIR_GP base) :
    EvenPairGP :=
  receive (I.rhClosure hAX) (I.gramClosure hAX hWX)

/-- All positive even gaps suffice, but only a gap-two receiver is necessary. -/
theorem AHVRPNT_WX_TWO_POINT_AND_LITERAL_GP_TO_TPC
    (base : PairStatements)
    (I : AHVRPairInterface (literalPairStatements base))
    (hAX : I.AX_AHVRPNT) (hWX : I.WX_TWO_POINT_INPUT)
    (receive : WX_LOGDERIV_TO_LITERAL_PAIR_GP base) :
    AttackOnTPC.TwinPrimeConjecture :=
  LITERAL_PAIR_GP_TO_TPC
    (AHVRPNT_WX_TWO_POINT_TO_LITERAL_PAIR_GP base I hAX hWX receive)

/-- The minimal AHVR two-point exit uses only literal gap-two curvature. -/
theorem AHVRPNT_WX_TWO_POINT_AND_TWIN_CURVATURE_TO_TPC
    (base : PairStatements)
    (I : AHVRPairInterface (literalPairStatements base))
    (hAX : I.AX_AHVRPNT) (hWX : I.WX_TWO_POINT_INPUT)
    (receive : WX_LOGDERIV_TO_LITERAL_TWIN_CURVATURE base) :
    AttackOnTPC.TwinPrimeConjecture :=
  TWIN_CURVATURE_TO_TPC (receive (I.rhClosure hAX) (I.gramClosure hAX hWX))

end MasterPackage.AHVRTwoPointPairBridgeV35

#print axioms MasterPackage.AHVRTwoPointPairBridgeV35.realChebyshevTerm_curvature
#print axioms MasterPackage.AHVRTwoPointPairBridgeV35.REAL_FORWARD_SHELL_EQ_LITERAL_PAIR_MASS
#print axioms MasterPackage.AHVRTwoPointPairBridgeV35.NORMALIZED_REAL_CURVATURE_EQ_LITERAL_PAIR
#print axioms MasterPackage.AHVRTwoPointPairBridgeV35.LITERAL_CURVATURE_IFF_PAIR_LAW
#print axioms MasterPackage.AHVRTwoPointPairBridgeV35.ALL_LITERAL_WEIGHTED_IFF_CURVATURE
#print axioms MasterPackage.AHVRTwoPointPairBridgeV35.AHVRPNT_WX_TWO_POINT_AND_LITERAL_GP_TO_TPC
#print axioms MasterPackage.AHVRTwoPointPairBridgeV35.AHVRPNT_WX_TWO_POINT_AND_TWIN_CURVATURE_TO_TPC
