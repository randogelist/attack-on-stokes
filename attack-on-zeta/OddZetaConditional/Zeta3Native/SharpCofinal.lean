import OddZetaConditional.Zeta3Native.MovingWeight
import OddZetaConditional.Zeta3Native.NativeReceiver
import OddZetaConditional.Zeta3Native.SharpCosine
import OddZetaConditional.Zeta3Native.SharpLocalL1
import OddZetaConditional.Zeta3Native.ShrinkingWindow
import OddZetaConditional.Zeta3Native.WeightedPrefix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp reconstruction gives cofinal denominator control

The input is the explicit sharp-reconstruction proposition for the actual
principal character modulo one. Its proved local `L1` consequence controls
the actual corrected prime sum on a shrinking height interval. The finite
cosine and weighted-prefix arguments then give arbitrarily large natural
indices with `psi n < c * n`, for every `c > 1`.

The native finite LCM identity and the source-attached Beukers receiver turn
one such cofinal budget into irrationality of the actual value of zeta at
three. No standing sharp axiom or raw-character bound is used in these
parameterized implications.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped BigOperators
open LanglandsAssembly.AHVRPNTSharpCutoff
open LanglandsAssembly.AHVRPNTMovingAbelUniformBase
open LanglandsAssembly.AHVRPNTFixedResponseL1

namespace Zeta3Native.SharpCofinal

open SharpLocalL1 SharpWeights

/-- At a natural cutoff the native sum is exactly the positive-index
Mangoldt prefix; the omitted zero coefficient is zero. -/
theorem psi_nat_eq_sum_Icc (n : ℕ) :
    FiniteArithmetic.psi (n : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k := by
  rw [FiniteArithmetic.psi, ← Finset.add_sum_Ioc_eq_sum_Icc] <;>
    simp [← Finset.Icc_add_one_left_eq_Ioc]

/-- Literal principal-character correction at the moving abscissa. -/
theorem principal_correctedReal_eq (X : ℕ) (t : ℝ) :
    correctedReal (1 : DirichletCharacter ℂ 1) X t =
      (primeSum (1 : DirichletCharacter ℂ 1) X
        (⟨movingExponent X, t⟩ : ℂ)).re -
      (∫ u in (1 : ℝ)..(X : ℝ),
        (u : ℂ) ^ (-(⟨movingExponent X, t⟩ : ℂ))).re := by
  simp only [correctedReal, correctedPrimeSum, responsePoint, point,
    movingExponent, if_pos rfl, Complex.sub_re]

private theorem principal_correctedReal_continuous (X : ℕ) (hX : 2 ≤ X) :
    Continuous (correctedReal (1 : DirichletCharacter ℂ 1) X) := by
  have hf : Continuous
      (fixedResponse (1 : DirichletCharacter ℂ 1) 1 (width X)) :=
    FIXED_RESPONSE_CONTINUOUS _ 1 (by omega) (width X)
      (WIDTH_POS_OF_TWO_LE X hX)
  have hg : Continuous (approxResponse (1 : DirichletCharacter ℂ 1) X) :=
    AHVRPNT_APPROX_RESPONSE_CONTINUOUS _ X
  have hid : correctedReal (1 : DirichletCharacter ℂ 1) X =
      fun t ↦ fixedResponse (1 : DirichletCharacter ℂ 1) 1 (width X) t -
        approxResponse (1 : DirichletCharacter ℂ 1) X t :=
    funext (correctedReal_eq_base_sub_response _ X)
  rw [hid]
  exact hf.sub hg

/-- The literal local `L1` bound supplies a finite weighted upper
certificate. The same nonnegative `B` works for every displayed cutoff
and every positive window parameter at most one. -/
theorem weighted_upper_of_correctedLocalL1Bound
    (hL1 : CorrectedLocalL1Bound (1 : DirichletCharacter ℂ 1)) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ X : ℕ, 2 ≤ X → 16 ≤ Real.log (X : ℝ) →
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          (1 - δ) * primeWeightSum (movingExponent X) X ≤
            weightMass (movingExponent X) X + B * Real.log (X : ℝ) / (2 * δ) := by
  obtain ⟨B, hB, hbound⟩ := hL1 1 (by norm_num)
  refine ⟨B, hB, ?_⟩
  intro X hX hlog δ hδ hδone
  have hlogpos : 0 < Real.log (X : ℝ) := by linarith
  have hσ : 0 ≤ movingExponent X := by
    have h := (MovingWeight.movingExponent_bounds hlog).1
    linarith
  have ha : 0 < δ / Real.log (X : ℝ) := div_pos hδ hlogpos
  have haone : δ / Real.log (X : ℝ) ≤ 1 :=
    (div_le_iff₀ hlogpos).2 (by linarith)
  have hpoint : ∀ t ∈ Icc (-(δ / Real.log (X : ℝ))) (δ / Real.log (X : ℝ)),
      (1 - δ) * primeWeightSum (movingExponent X) X ≤
        weightMass (movingExponent X) X +
          correctedReal (1 : DirichletCharacter ℂ 1) X t := by
    intro t ht
    have htbound : |t| * Real.log (X : ℝ) ≤ δ :=
      (le_div_iff₀ hlogpos).1 (abs_le.mpr ht)
    have hphase : ∀ n ∈ Finset.Icc 1 X,
        |t * Real.log (n : ℝ)| ≤ δ := by
      intro n hn
      have hn' := Finset.mem_Icc.mp hn
      have hnreal : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'.1
      have hnXreal : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast hn'.2
      have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnreal
      have hlognX : Real.log (n : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_one hnreal) hnXreal
      calc
        |t * Real.log (n : ℝ)| = |t| * Real.log (n : ℝ) := by
          rw [abs_mul, abs_of_nonneg hlogn]
        _ ≤ |t| * Real.log (X : ℝ) :=
          mul_le_mul_of_nonneg_left hlognX (abs_nonneg t)
        _ ≤ δ := htbound
    have hcosine :
        (1 - δ) * primeWeightSum (movingExponent X) X ≤
          (primeSum (1 : DirichletCharacter ℂ 1) X
            (⟨movingExponent X, t⟩ : ℂ)).re := by
      rw [SharpCosine.principal_primeSum_re]
      exact ShrinkingWindow.weighted_cosine_sum_lower
        (Finset.Icc 1 X)
        (fun n ↦ ArithmeticFunction.vonMangoldt n * weight (movingExponent X) n)
        (fun n ↦ t * Real.log (n : ℝ))
        (fun n _ ↦ mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (MovingWeight.weight_nonneg _ n)) hphase
    have hmain := SharpCosine.principal_integral_re_le_weightMass
      X (by omega) (movingExponent X) t hσ
    rw [principal_correctedReal_eq]
    linarith only [hcosine, hmain]
  have havg := ShrinkingWindow.le_add_div_of_continuousOn_localL1
    (D := correctedReal (1 : DirichletCharacter ℂ 1) X)
    (a := δ / Real.log (X : ℝ)) (B := B)
    (A := (1 - δ) * primeWeightSum (movingExponent X) X)
    (W := weightMass (movingExponent X) X)
    ha haone (principal_correctedReal_continuous X hX).continuousOn
    (by simpa only [localL1] using hbound X hX) hpoint
  have herr : B / (2 * (δ / Real.log (X : ℝ))) =
      B * Real.log (X : ℝ) / (2 * δ) := by
    field_simp [hδ.ne', hlogpos.ne'] <;> ring
  simpa only [herr] using havg

/-- Local `L1` control of the actual corrected prime sum is sufficient
for a cofinal finite Mangoldt budget at every coefficient greater than one. -/
theorem cofinal_psi_lt_of_correctedLocalL1Bound
    (hL1 : CorrectedLocalL1Bound (1 : DirichletCharacter ℂ 1))
    (c : ℝ) (hc : 1 < c) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      FiniteArithmetic.psi (n : ℝ) < c * (n : ℝ) := by
  obtain ⟨B, hB, hweighted⟩ := weighted_upper_of_correctedLocalL1Bound hL1
  intro N
  let δ : ℝ := (c - 1) / (2 * c)
  let η : ℝ := 1 - δ
  let γ : ℝ := (c - 1) / 2
  let M : ℕ := max N 1
  let K : ℝ := B / (2 * δ)
  let J : ℝ := η * c * (M : ℝ)
  have hcpos : 0 < c := lt_trans zero_lt_one hc
  have hδ : 0 < δ := by
    exact div_pos (sub_pos.mpr hc) (mul_pos (by norm_num) hcpos)
  have hδhalf : δ < 1 / 2 := by
    apply (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hcpos)).2
    nlinarith
  have hδone : δ ≤ 1 := by linarith
  have hη : 0 < η := by dsimp [η]; linarith
  have hγ : 0 < γ := by
    exact div_pos (sub_pos.mpr hc) (by norm_num)
  have hγeq : η * c - 1 = γ := by
    dsimp [η, δ, γ]
    field_simp [hcpos.ne'] <;> ring
  have hK : 0 ≤ K := div_nonneg hB (mul_nonneg (by norm_num) hδ.le)
  have hJ : 0 ≤ J :=
    mul_nonneg (mul_nonneg hη.le hcpos.le) (Nat.cast_nonneg M)
  obtain ⟨X, hMX, hlog, hgap⟩ := MovingWeight.exists_cutoff_gap
    M (γ := γ) (K := K) (J := J) hγ hK hJ
  have hM : 1 ≤ M := le_max_right N 1
  have hMleX : M ≤ X := (le_max_left M 2).trans hMX
  have hX : 2 ≤ X := (le_max_right M 2).trans hMX
  have hσ : 0 ≤ movingExponent X := by
    have h := (MovingWeight.movingExponent_bounds hlog).1
    linarith
  have hupper : η * primeWeightSum (movingExponent X) X ≤
      weightMass (movingExponent X) X + B * Real.log (X : ℝ) / (2 * δ) :=
    hweighted X hX hlog δ hδ hδone
  have hgap' : B * Real.log (X : ℝ) / (2 * δ) + η * c * (M : ℝ) <
      (η * c - 1) * weightMass (movingExponent X) X := by
    calc
      _ = K * Real.log (X : ℝ) + J := by dsimp [K, J]; ring
      _ < γ * weightMass (movingExponent X) X := hgap
      _ = (η * c - 1) * weightMass (movingExponent X) X := by rw [hγeq]
  obtain ⟨n, hn, hnlt⟩ := WeightedPrefix.exists_prefix_lt_of_weighted_upper
    ArithmeticFunction.vonMangoldt (weight (movingExponent X))
    (N := M) (X := X) (c := c) (η := η)
    (E := B * Real.log (X : ℝ) / (2 * δ)) hM hMleX hcpos hη
    (fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
    (fun k _ ↦ MovingWeight.weight_nonneg _ k)
    (fun k hk _ ↦ MovingWeight.weight_antitone hσ hk (Nat.le_succ k))
    (MovingWeight.weight_one _).le
    (by simpa only [primeWeightSum, weightMass] using hupper)
    (by simpa only [weightMass] using hgap')
  refine ⟨n, (le_max_left N 1).trans (Finset.mem_Icc.mp hn).1, ?_⟩
  rw [psi_nat_eq_sum_Icc]
  exact hnlt

/-- The explicit historical-form sharp reconstruction input supplies
arbitrarily large good indices for the actual native Mangoldt sum. -/
theorem cofinal_psi_lt_of_sharpReconstruction
    (hSharp : SharpReconstruction (1 : DirichletCharacter ℂ 1))
    (c : ℝ) (hc : 1 < c) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      FiniteArithmetic.psi (n : ℝ) < c * (n : ℝ) :=
  cofinal_psi_lt_of_correctedLocalL1Bound
    (principal_correctedLocalL1Bound_of_sharpReconstruction hSharp) c hc

/-- The numerical interval between one and `log 21 / 3` supplies the
base-21 denominator budget required by the retained Beukers receiver. -/
theorem cofinal_twentyone_denominator_of_sharpReconstruction
    (hSharp : SharpReconstruction (1 : DirichletCharacter ℂ 1)) :
    NativeReceiver.CofinalDenominatorBound (21 : ℝ) := by
  let c : ℝ := (1 + Real.log (21 : ℝ) / 3) / 2
  have hnumeric := NativeReceiver.one_lt_log_twentyone_div_three
  have hc : 1 < c := by dsimp [c]; linarith
  have hbudget : 3 * c ≤ Real.log (21 : ℝ) := by dsimp [c]; linarith
  apply NativeReceiver.cofinalDenominatorBound_of_psi_budget
    (c := c) (by norm_num) hbudget
  intro N
  obtain ⟨n, hNn, hn⟩ := cofinal_psi_lt_of_sharpReconstruction hSharp c hc N
  exact ⟨n, hNn, hn.le⟩

/-- Actual zeta-three irrationality from the explicit principal sharp
reconstruction input and the proved native bridges. -/
theorem irrational_zetaThree_of_sharpReconstruction
    (hSharp : SharpReconstruction (1 : DirichletCharacter ℂ 1)) :
    Irrational zetaThree :=
  NativeReceiver.irrational_of_cofinal_twentyone_denominator
    (cofinal_twentyone_denominator_of_sharpReconstruction hSharp)

/-- The same endpoint stated for Mathlib's actual Riemann-zeta value. -/
theorem irrational_riemannZeta_three_re_of_sharpReconstruction
    (hSharp : SharpReconstruction (1 : DirichletCharacter ℂ 1)) :
    Irrational (riemannZeta (3 : ℂ)).re := by
  rw [riemannZeta_three_re_eq]
  exact irrational_zetaThree_of_sharpReconstruction hSharp

end Zeta3Native.SharpCofinal
