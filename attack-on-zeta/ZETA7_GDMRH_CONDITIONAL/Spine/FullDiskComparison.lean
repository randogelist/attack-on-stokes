import ZETA7_GDMRH_CONDITIONAL.Spine.AHVRPoisson
import ZETA7_GDMRH_CONDITIONAL.Spine.ComplexPrimeCorrection
import ZETA7_GDMRH_CONDITIONAL.Spine.PrimitiveParityCore

/-!
BX-05/BX-07: literal complex primitive response, compact gamma bound,
and the exact full-disk comparison function. All characterwise
nonvanishing and divisor readouts come from the full AHVR witness.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped BigOperators Topology

namespace Zeta7GDMRH
open LanglandsAssembly.AHVRPNTSharpCutoff

def cpDisk : Set ℂ := closedBall (1 : ℂ) (1 / 4)

theorem cpDisk_re_lower {s : ℂ} (hs : s ∈ cpDisk) :
    (3 / 4 : ℝ) ≤ s.re := by
  have hn : ‖s - 1‖ ≤ (1 / 4 : ℝ) := by
    simpa only [cpDisk, mem_closedBall, dist_eq_norm] using hs
  have hre := (abs_le.mp ((Complex.abs_re_le_norm (s - 1)).trans hn)).1
  simp only [Complex.sub_re, Complex.one_re] at hre
  linarith

theorem cpDisk_subset_rightDomain : cpDisk ⊆ rightDomain := by
  intro s hs
  change (1 / 2 : ℝ) < s.re
  linarith [cpDisk_re_lower hs]

private theorem cpDigamma_differentiableOn :
    DifferentiableOn ℂ Complex.digamma {z : ℂ | 0 < z.re} := by
  have hG : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
    intro z hz
    apply (Complex.differentiableAt_Gamma z ?_).differentiableWithinAt
    intro n hn
    have he := congrArg Complex.re hn
    simp only [Complex.neg_re, Complex.natCast_re] at he
    change 0 < z.re at hz
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ho : IsOpen {z : ℂ | 0 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have he : Complex.digamma =
      (deriv Complex.Gamma / Complex.Gamma : ℂ → ℂ) := by
    funext z
    change Complex.digamma z = deriv Complex.Gamma z / Complex.Gamma z
    rw [Complex.digamma_def, logDeriv_apply]
  rw [he]
  exact (hG.deriv ho).div hG
    (fun z hz => Complex.Gamma_ne_zero_of_re_pos hz)

theorem cpCenteredGamma_differentiableOn (ε : ℂ) (hε : 0 ≤ ε.re) :
    DifferentiableOn ℂ (centeredGamma ε) rightDomain := by
  intro s hs
  have hs' : (1 / 2 : ℝ) < s.re := hs
  have hpos : 0 < ((s + ε) / 2).re := by
    rw [Complex.div_ofNat_re, Complex.add_re]
    linarith
  have ho : IsOpen {z : ℂ | 0 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have harg : DifferentiableAt ℂ (fun z : ℂ => (z + ε) / 2) s :=
    (differentiableAt_id.add_const ε).div_const _
  have hd := (cpDigamma_differentiableOn.differentiableAt
    (ho.mem_nhds hpos)).comp s harg
  unfold centeredGamma
  exact ((hd.sub (differentiableAt_const
    (Complex.digamma (((2 : ℂ) + ε) / 2)))).div_const _).differentiableWithinAt

theorem cpWeightedGamma_differentiableOn {L q : ℕ} [NeZero L] [NeZero q]
    (a : ZMod q) :
    DifferentiableOn ℂ (weightedCenteredGamma (L := L) a) rightDomain := by
  have he : weightedCenteredGamma (L := L) a =
      fun s => primitiveGaussAggregate (L := L) a 1 *
        ((centeredGamma 0 s + centeredGamma 1 s) / 2) +
        primitiveGaussAggregate (L := L) a (L * q - 1) *
        ((centeredGamma 0 s - centeredGamma 1 s) / 2) := by
    funext s
    exact weightedCenteredGamma_eq_twoMoments a s
  rw [he]
  have h0 := cpCenteredGamma_differentiableOn 0 (by norm_num)
  have h1 := cpCenteredGamma_differentiableOn 1 (by norm_num)
  exact (((h0.add h1).div_const _).const_mul _).add
    (((h0.sub h1).div_const _).const_mul _)

theorem cpWeightedGamma_uniform_disk (L : ℕ) [NeZero L] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {q : ℕ} [NeZero q] [Fact q.Prime],
      L.Coprime q → ∀ (a : ZMod q) (s : ℂ), s ∈ cpDisk →
        ‖weightedCenteredGamma (L := L) a s‖ ≤ B := by
  have hk : IsCompact cpDisk := isCompact_closedBall _ _
  have hc : (1 : ℂ) ∈ cpDisk := by norm_num [cpDisk]
  obtain ⟨B0, h0⟩ := hk.exists_bound_of_continuousOn
    ((cpCenteredGamma_differentiableOn 0 (by norm_num)).continuousOn.mono
      cpDisk_subset_rightDomain)
  obtain ⟨B1, h1⟩ := hk.exists_bound_of_continuousOn
    ((cpCenteredGamma_differentiableOn 1 (by norm_num)).continuousOn.mono
      cpDisk_subset_rightDomain)
  have h0pos : 0 ≤ B0 := (norm_nonneg _).trans (h0 1 hc)
  have h1pos : 0 ≤ B1 := (norm_nonneg _).trans (h1 1 hc)
  refine ⟨(L.totient : ℝ) * (B0 + B1),
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg h0pos h1pos), ?_⟩
  intro q _ _ hcop a s hs
  let U := (centeredGamma 0 s + centeredGamma 1 s) / 2
  let V := (centeredGamma 0 s - centeredGamma 1 s) / 2
  have hU : ‖U‖ ≤ (B0 + B1) / 2 := by
    dsimp [U]
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact div_le_div_of_nonneg_right
      ((norm_add_le _ _).trans (add_le_add (h0 s hs) (h1 s hs))) (by norm_num)
  have hV : ‖V‖ ≤ (B0 + B1) / 2 := by
    dsimp [V]
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact div_le_div_of_nonneg_right
      ((norm_sub_le _ _).trans (add_le_add (h0 s hs) (h1 s hs))) (by norm_num)
  rw [weightedCenteredGamma_eq_twoMoments]
  change ‖primitiveGaussAggregate (L := L) a 1 * U +
    primitiveGaussAggregate (L := L) a (L * q - 1) * V‖ ≤ _
  calc
    _ ≤ ‖primitiveGaussAggregate (L := L) a 1 * U‖ +
        ‖primitiveGaussAggregate (L := L) a (L * q - 1) * V‖ := norm_add_le _ _
    _ ≤ (L.totient : ℝ) * ((B0 + B1) / 2) +
        (L.totient : ℝ) * ((B0 + B1) / 2) := by
      simp only [norm_mul]
      exact add_le_add
        (mul_le_mul (primitiveGaussAggregate_norm_le_totient hcop a 1)
          hU (norm_nonneg _) (Nat.cast_nonneg _))
        (mul_le_mul (primitiveGaussAggregate_norm_le_totient hcop a _)
          hV (norm_nonneg _) (Nat.cast_nonneg _))
    _ = _ := by ring

def cpCharacterZeroSum {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (s : ℂ) : ℂ :=
  ∑' t : ℝ, centeredPrimitiveZeroTerm χ s t

theorem cpCharacterZeroSum_hasSum
    (hA : AHVR.ArithmeticHilbertVectorResolvent)
    {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (s : ℂ)
    (hs : s ∈ rightDomain) :
    HasSum (centeredPrimitiveZeroTerm χ s)
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       actualCompletedResponse χ.primitiveCharacter s -
         actualCompletedResponse χ.primitiveCharacter 2) := by
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  exact completedResponse_centered_of_fullAHVR hA χ.primitiveCharacter
    χ.primitiveCharacter_isPrimitive s hs

theorem cpCharacterZeroSum_eq_response
    (hA : AHVR.ArithmeticHilbertVectorResolvent)
    {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (s : ℂ)
    (hs : s ∈ rightDomain) :
    cpCharacterZeroSum χ s =
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       actualCompletedResponse χ.primitiveCharacter s -
         actualCompletedResponse χ.primitiveCharacter 2) :=
  (cpCharacterZeroSum_hasSum hA χ s hs).tsum_eq

theorem cpCharacterZeroSum_differentiableOn
    (hA : AHVR.ArithmeticHilbertVectorResolvent)
    {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    DifferentiableOn ℂ (cpCharacterZeroSum χ) rightDomain := by
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hF := completion_differentiable χ.primitiveCharacter
  have hn := completion_nonzero_of_fullAHVR hA χ.primitiveCharacter
    χ.primitiveCharacter_isPrimitive
  have hD : DifferentiableOn ℂ (actualCompletedResponse χ.primitiveCharacter)
      rightDomain := by
    unfold actualCompletedResponse
    exact hF.deriv.differentiableOn.div hF.differentiableOn hn
  exact (hD.sub_const _).congr
    (fun s hs => cpCharacterZeroSum_eq_response hA χ s hs)

def cpResolvent {L q : ℕ} [NeZero L] [NeZero q]
    (a : ZMod q) (s : ℂ) : ℂ := by
  letI : NeZero (L * q) := ⟨Nat.mul_ne_zero (NeZero.ne L) (NeZero.ne q)⟩
  exact ∑ η : DirichletCharacter ℂ L, ∑ ψ : DirichletCharacter ℂ q,
    kingsGaussCoefficient a ψ * cpCharacterZeroSum (kingsJoinedCharacter η ψ) s

/-- The comparison helper is the literal r7 directional resolvent,
not a new analytic representative. NeZero instances are proof data. -/
theorem cpResolvent_eq_directionalResolvent {L : ℕ} [NeZero L]
    (A : KINGSApproximantsSeven L) (hL : 2 ≤ L) (j : ℕ) (s : ℂ) :
    (letI : NeZero (A.q j) := ⟨(A.prime j).ne_zero⟩
     cpResolvent (L := L) (A.numerator j : ZMod (A.q j)) s) =
      A.directionalResolvent hL j s := by
  rfl

theorem cpResolvent_differentiableOn (hA : AHVR.ArithmeticHilbertVectorResolvent)
    {L q : ℕ} [NeZero L] [NeZero q] (a : ZMod q) :
    DifferentiableOn ℂ (cpResolvent (L := L) a) rightDomain := by
  letI : NeZero (L * q) := ⟨Nat.mul_ne_zero (NeZero.ne L) (NeZero.ne q)⟩
  change DifferentiableOn ℂ (fun s =>
    ∑ η : DirichletCharacter ℂ L, ∑ ψ : DirichletCharacter ℂ q,
      kingsGaussCoefficient a ψ * cpCharacterZeroSum (kingsJoinedCharacter η ψ) s) _
  apply DifferentiableOn.fun_sum
  intro η _
  apply DifferentiableOn.fun_sum
  intro ψ _
  exact (cpCharacterZeroSum_differentiableOn hA (kingsJoinedCharacter η ψ)).const_mul _

/-- Literal centered primitive response, retaining both principal pole terms. -/
theorem cpCharacterZeroSum_euler (hA : AHVR.ArithmeticHilbertVectorResolvent)
    {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (s : ℂ) (hs : 1 < s.re) :
    cpCharacterZeroSum χ s =
      LSeries (twistCoeff χ.primitiveCharacter) 2 -
      LSeries (twistCoeff χ.primitiveCharacter) s +
      characterCenteredGamma χ.primitiveCharacter s +
      (if χ.conductor = 1 then
        s⁻¹ - (2 : ℂ)⁻¹ + 1 / (s - 1) - 1 else 0) := by
  classical
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hr : s ∈ rightDomain := by change (1 / 2 : ℝ) < s.re; linarith
  have hcenter :
      cpCharacterZeroSum χ s =
        actualCompletedResponse χ.primitiveCharacter s -
          actualCompletedResponse χ.primitiveCharacter 2 :=
    cpCharacterZeroSum_eq_response hA χ s hr
  rw [hcenter]
  unfold actualCompletedResponse
  rw [primitiveEulerResponse_eq_negMangoldt χ.primitiveCharacter
        χ.primitiveCharacter_isPrimitive hs,
      primitiveEulerResponse_eq_negMangoldt χ.primitiveCharacter
        χ.primitiveCharacter_isPrimitive (s := (2 : ℂ)) (by norm_num)]
  by_cases he : χ.primitiveCharacter.Even <;>
    by_cases hc : χ.conductor = 1 <;>
      simp only [completionCorrection, characterCenteredGamma, centeredGamma,
        he, hc, if_true, if_false] <;> norm_num <;> ring

/-- Exact aggregation of the principal indicator with an arbitrary scalar. -/
private theorem cpWeightedPrincipal_mul {L q : ℕ} [NeZero L] [NeZero q]
    (hc : L.Coprime q) (a : ZMod q) (z : ℂ) :
    (∑ η : DirichletCharacter ℂ L, ∑ ψ : DirichletCharacter ℂ q,
      kingsGaussCoefficient a ψ *
        (if (kingsJoinedCharacter η ψ).conductor = 1 then z else 0)) =
      kingsGaussCoefficient a 1 * z := by
  classical
  calc
    _ = (∑ η : DirichletCharacter ℂ L, ∑ ψ : DirichletCharacter ℂ q,
        kingsGaussCoefficient a ψ *
          (if (kingsJoinedCharacter η ψ).conductor = 1 then (1 : ℂ) else 0)) * z := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro η _
      apply Finset.sum_congr rfl
      intro ψ _
      split_ifs <;> ring
    _ = _ := by rw [weightedPrincipalCoefficient hc a]

theorem cpResolvent_euler (hA : AHVR.ArithmeticHilbertVectorResolvent)
    {L q : ℕ} [NeZero L] [NeZero q] (hc : L.Coprime q) (a : ZMod q)
    (s : ℂ) (hs : 1 < s.re) :
    cpResolvent (L := L) a s =
      cpPrimitiveSeries (L := L) a 2 - cpPrimitiveSeries (L := L) a s +
      weightedCenteredGamma (L := L) a s +
      kingsGaussCoefficient a 1 * (s⁻¹ - (2 : ℂ)⁻¹ + 1 / (s - 1) - 1) := by
  classical
  letI : NeZero (L * q) := ⟨Nat.mul_ne_zero (NeZero.ne L) (NeZero.ne q)⟩
  let v : ℂ := s⁻¹ - (2 : ℂ)⁻¹ + 1 / (s - 1) - 1
  calc
    _ = (∑ η : DirichletCharacter ℂ L, ∑ ψ : DirichletCharacter ℂ q,
        kingsGaussCoefficient a ψ *
          LSeries (twistCoeff (kingsJoinedCharacter η ψ).primitiveCharacter) 2) -
        (∑ η : DirichletCharacter ℂ L, ∑ ψ : DirichletCharacter ℂ q,
        kingsGaussCoefficient a ψ *
          LSeries (twistCoeff (kingsJoinedCharacter η ψ).primitiveCharacter) s) +
        weightedCenteredGamma (L := L) a s +
        (∑ η : DirichletCharacter ℂ L, ∑ ψ : DirichletCharacter ℂ q,
          kingsGaussCoefficient a ψ *
            (if (kingsJoinedCharacter η ψ).conductor = 1 then v else 0)) := by
      unfold cpResolvent weightedCenteredGamma
      simp_rw [cpCharacterZeroSum_euler hA _ s hs, mul_add, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib] <;> simp only [v]
    _ = _ := by
      rw [← cpPrimitiveSeries_eq_characterSum (L := L) a
          (s := (2 : ℂ)) (by norm_num),
        ← cpPrimitiveSeries_eq_characterSum (L := L) a hs,
        cpWeightedPrincipal_mul hc a v]

/-- The explicit analytic comparison function of BX-07, written using
the actual primitive aggregate and prime-only coefficient correction. -/
def cpH (L q : ℕ) [NeZero L] [NeZero q] (a : ℤ) (s : ℂ) : ℂ :=
  cpPrimitiveSeries (L := L) (a : ZMod q) 2 - kingsGaussCoefficient (a : ZMod q) 1 +
    weightedCenteredGamma (L := L) (a : ZMod q) s +
    kingsGaussCoefficient (a : ZMod q) 1 * (s⁻¹ - (2 : ℂ)⁻¹) -
    cpResolvent (L := L) (a : ZMod q) s - cpCorrection L q a s

theorem cpH_differentiableOn (hA : AHVR.ArithmeticHilbertVectorResolvent)
    {L q : ℕ} [NeZero L] [NeZero q] [Fact q.Prime]
    (hc : L.Coprime q) (a : ℤ) :
    DifferentiableOn ℂ (cpH L q a) rightDomain := by
  have hi : DifferentiableOn ℂ (fun s : ℂ => s⁻¹) rightDomain := by
    apply differentiable_id.differentiableOn.inv
    intro s hs hz
    subst s
    norm_num [rightDomain] at hs
  have hg := cpWeightedGamma_differentiableOn (L := L) (a : ZMod q)
  have hr := cpResolvent_differentiableOn hA (L := L) (a : ZMod q)
  have he := cpCorrection_differentiableOn hc a
  have hb : DifferentiableOn ℂ (fun _ : ℂ =>
      cpPrimitiveSeries (L := L) (a : ZMod q) 2 -
      kingsGaussCoefficient (a : ZMod q) 1) rightDomain :=
    (differentiable_const _).differentiableOn
  exact (((hb.add hg).add ((hi.sub_const _).const_mul _)).sub hr).sub he

theorem cpH_eq_centered_prime (hA : AHVR.ArithmeticHilbertVectorResolvent)
    {L q : ℕ} [NeZero L] [NeZero q] [Fact q.Prime]
    (hc : L.Coprime q) (a : ℤ) (s : ℂ) (hs : 1 < s.re) :
    cpH L q a s = cpPrimeSeries L q a s -
      kingsGaussCoefficient (a : ZMod q) 1 / (s - 1) := by
  rw [cpH, cpResolvent_euler hA hc (a : ZMod q) s hs,
    cpCorrection_eq_sub hc a hs]
  simp only [div_eq_mul_inv, one_mul] <;> ring

def cpAnchorBound (L : ℕ) : ℝ :=
  (L.totient : ℝ) * ∑' n, cpMangoldtWeight n 2

def cpFullBound (L : ℕ) (C : ℝ) : ℝ :=
  cpAnchorBound L + C + cpCorrectionBound L (3 / 4) + 17 / 6

theorem cpFullBound_nonneg (L : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    0 ≤ cpFullBound L C := by
  have hA : 0 ≤ cpAnchorBound L :=
    mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg (fun n => cpMangoldtWeight_nonneg n 2))
  unfold cpFullBound
  linarith [cpCorrectionBound_nonneg L (3 / 4) (by norm_num)]

theorem cpH_add_resolvent_norm_le {L q : ℕ} [NeZero L] [NeZero q]
    [Fact q.Prime] (hc : L.Coprime q) (a : ℤ) (s : ℂ)
    (hs : s ∈ cpDisk) (C : ℝ)
    (hC : ‖weightedCenteredGamma (L := L) (a : ZMod q) s‖ ≤ C) :
    ‖cpH L q a s + cpResolvent (L := L) (a : ZMod q) s‖ ≤ cpFullBound L C := by
  let A := cpPrimitiveSeries (L := L) (a : ZMod q) 2
  let r := kingsGaussCoefficient (a : ZMod q) 1
  let G := weightedCenteredGamma (L := L) (a : ZMod q) s
  let E := cpCorrection L q a s
  let U := r * (s⁻¹ - (2 : ℂ)⁻¹)
  have hA : ‖A‖ ≤ cpAnchorBound L := by
    exact (cpPrimitiveSeries_summable_bound hc (a : ZMod q)
      (s := (2 : ℂ)) (by norm_num)).2
  have hr : ‖r‖ ≤ 1 := kingsGaussCoefficient_norm_le_one (a : ZMod q) 1
  have hE : ‖E‖ ≤ cpCorrectionBound L (3 / 4) :=
    cpCorrection_norm_le hc a (3 / 4) (by norm_num) s (cpDisk_re_lower hs)
  have hsN : (3 / 4 : ℝ) ≤ ‖s‖ := (cpDisk_re_lower hs).trans (Complex.re_le_norm s)
  have hsI : ‖s⁻¹‖ ≤ (4 / 3 : ℝ) := by
    calc
      _ = 1 / ‖s‖ := by rw [norm_inv, one_div]
      _ ≤ 1 / (3 / 4 : ℝ) := one_div_le_one_div_of_le (by norm_num) hsN
      _ = _ := by norm_num
  have hV : ‖s⁻¹ - (2 : ℂ)⁻¹‖ ≤ (11 / 6 : ℝ) := by
    apply (norm_sub_le _ _).trans
    have h2 : ‖(2 : ℂ)⁻¹‖ = (1 / 2 : ℝ) := by rw [norm_inv]; norm_num
    linarith
  have hU : ‖U‖ ≤ (11 / 6 : ℝ) := by
    dsimp [U]
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul hr hV (norm_nonneg _) zero_le_one
  have he : cpH L q a s + cpResolvent (L := L) (a : ZMod q) s =
      (A - r + G + U) - E := by
    dsimp [cpH, A, r, G, U, E]
    ring
  rw [he]
  have h1 := norm_sub_le A r
  have h2 := norm_add_le (A - r) G
  have h3 := norm_add_le (A - r + G) U
  have h4 := norm_sub_le (A - r + G + U) E
  change ‖G‖ ≤ C at hC
  unfold cpFullBound
  linarith

end Zeta7GDMRH
