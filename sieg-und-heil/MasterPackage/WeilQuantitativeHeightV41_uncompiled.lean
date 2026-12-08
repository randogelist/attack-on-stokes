import MasterPackage.WeilCertifiedTailV40_uncompiled
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.WeilQuantitativeHeightV41

open LanglandsAssembly.AHVRPNTSharpCutoff
open AttackOnTPC.FixedAnchor
open AttackOnTPC.WeilKernel
open AttackOnTPC.UniversalShiftedEdge
open AttackOnTPC.TraceReceiver
open WeilCertifiedTailV40

attribute [local instance] Classical.propDecidable

/-!
# V41: literal zero-count-to-Weil-tail receiver

The explicit zero count includes both signs and multiplicity. The count
bound is a named classical premise with an explicit constant C, not a
claim that a verified numerical constant is already available.

The V40 zero-kernel summability premise justifies each bounded count.
Telescoping the tails at M*2^j and summing the geometric majorant
avoids an additional infinite-shell rearrangement assumption.

Prepared uncompiled source. No new axiom declarations.
-/

def boundedZeroWeight (H : ℕ) (t : ℝ) : ℝ :=
  if |t| ≤ (H : ℝ) then (multiplicity principal t : ℝ) else 0

def boundedZeroCount (H : ℕ) : ℝ :=
  ∑' t : ℝ, boundedZeroWeight H t

def ExplicitZeroCountBound (C : ℝ) : Prop :=
  ∀ H : ℕ, 1 ≤ H →
    boundedZeroCount H ≤ C*(H : ℝ)*Real.log (2*(H : ℝ))

theorem boundedZeroWeight_nonneg (H : ℕ) (t : ℝ) :
    0 ≤ boundedZeroWeight H t := by
  unfold boundedZeroWeight
  split_ifs <;> positivity

/-- Bounded counts are genuine summable real series, not default tsum values. -/
theorem boundedZeroWeight_summable
    (hS : ZeroKernelSummable) (H : ℕ) :
    Summable (boundedZeroWeight H) := by
  apply (hS.mul_left (1+(H : ℝ)^2)).of_norm_bounded
  intro t
  rw [Real.norm_eq_abs,abs_of_nonneg (boundedZeroWeight_nonneg H t)]
  unfold boundedZeroWeight
  by_cases ht : |t| ≤ (H : ℝ)
  · rw [if_pos ht]
    have hsq : t^2 ≤ (H : ℝ)^2 := by
      calc
        t^2 = |t|^2 := (sq_abs t).symm
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg t) ht _
    have hm : 0 ≤ (multiplicity principal t : ℝ) := Nat.cast_nonneg _
    have hd : 0 < 1+t^2 := by positivity
    unfold zeroKernelWeight
    calc
      _ = (multiplicity principal t : ℝ)*(1+t^2)/(1+t^2) := by
        field_simp [hd.ne']
      _ ≤ (multiplicity principal t : ℝ)*(1+(H : ℝ)^2)/(1+t^2) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [hsq]) hm) hd.le
      _ = _ := by ring
  · rw [if_neg ht]
    exact mul_nonneg (by positivity) (zeroKernelWeight_nonneg t)

/-- Quantitative difference between two actual tail heights. -/
theorem ZERO_TAIL_STEP_BOUND
    (hS : ZeroKernelSummable) (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    |zeroTail a-zeroTail b| ≤ boundedZeroCount b/(a : ℝ)^2 := by
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hpoint (t : ℝ) :
      |zeroTailWeight a t-zeroTailWeight b t| ≤
        boundedZeroWeight b t/(a : ℝ)^2 := by
    unfold zeroTailWeight boundedZeroWeight
    by_cases hbt : (b : ℝ) < |t|
    · have hat : (a : ℝ) < |t| := habR.trans_lt hbt
      simp [hbt,hat,not_le_of_gt hbt]
    · have htb : |t| ≤ (b : ℝ) := le_of_not_gt hbt
      by_cases hat : (a : ℝ) < |t|
      · rw [if_neg hbt,if_pos htb,if_pos hat,sub_zero,
          abs_of_nonneg (zeroKernelWeight_nonneg t)]
        have hsq : (a : ℝ)^2 ≤ t^2 := by
          calc
            _ ≤ |t|^2 := pow_le_pow_left₀ haR.le hat.le _
            _ = _ := sq_abs t
        have hm : 0 ≤ (multiplicity principal t : ℝ) := Nat.cast_nonneg _
        have hd : 0 < (a : ℝ)^2 := pow_pos haR _
        unfold zeroKernelWeight
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left hm hd (by linarith only [hsq])
      · simp [hat,hbt,htb]
        positivity
  unfold zeroTail
  rw [← (zeroTailWeight_summable hS a).tsum_sub
    (zeroTailWeight_summable hS b)]
  have hs : HasSum (fun t : ℝ => boundedZeroWeight b t/(a : ℝ)^2)
      (boundedZeroCount b/(a : ℝ)^2) := by
    exact (boundedZeroWeight_summable hS b).hasSum.div_const _
  simpa only [Real.norm_eq_abs] using
    (tsum_of_norm_bounded
      (f := fun t : ℝ => zeroTailWeight a t-zeroTailWeight b t)
      hs (fun t => by rw [Real.norm_eq_abs]; exact hpoint t))

def dyadicHeight (M j : ℕ) : ℕ := M*2^j

theorem dyadicHeight_pos (M j : ℕ) (hM : 0 < M) :
    0 < dyadicHeight M j := by
  unfold dyadicHeight
  positivity

theorem dyadicHeight_ge_index (M j : ℕ) (hM : 0 < M) :
    j ≤ dyadicHeight M j := by
  have hp : j ≤ 2^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      have hpos : 0 < (2 : ℕ)^j := by positivity
      omega
  have hM' : 1 ≤ M := hM
  have h := Nat.mul_le_mul_right (2^j) hM'
  simpa [dyadicHeight] using hp.trans (by simpa using h)

theorem dyadicHeight_tendsto_atTop (M : ℕ) (hM : 0 < M) :
    Tendsto (dyadicHeight M) atTop atTop := by
  apply tendsto_atTop.2
  intro R
  exact eventually_atTop.2 ⟨R,fun j hj => hj.trans (dyadicHeight_ge_index M j hM)⟩

/-- Geometric majorant for the difference between adjacent dyadic tails. -/
def dyadicTailMajorant (C : ℝ) (M j : ℕ) : ℝ :=
  (2*C/(M : ℝ)*Real.log (4*(M : ℝ)))*(1/2 : ℝ)^j +
    (2*C/(M : ℝ)*Real.log 2)*((j : ℝ)*(1/2 : ℝ)^j)

theorem DYADIC_TAIL_STEP_MAJORANT
    (hS : ZeroKernelSummable) (C : ℝ) (hCount : ExplicitZeroCountBound C)
    (M : ℕ) (hM : 0 < M) (j : ℕ) :
    dist (zeroTail (dyadicHeight M j)) (zeroTail (dyadicHeight M (j+1))) ≤
      dyadicTailMajorant C M j := by
  have ha := dyadicHeight_pos M j hM
  have hb := dyadicHeight_pos M (j+1) hM
  have hab : dyadicHeight M j ≤ dyadicHeight M (j+1) := by
    unfold dyadicHeight
    rw [pow_succ,← Nat.mul_assoc]
    omega
  have haR : 0 < (dyadicHeight M j : ℝ) := by exact_mod_cast ha
  have hmR : 0 < (M : ℝ) := by exact_mod_cast hM
  have hp : (2 : ℝ)^j ≠ 0 := by positivity
  rw [Real.dist_eq]
  calc
    _ ≤ boundedZeroCount (dyadicHeight M (j+1))/
        (dyadicHeight M j : ℝ)^2 :=
      ZERO_TAIL_STEP_BOUND hS _ _ ha hab
    _ ≤ (C*(dyadicHeight M (j+1) : ℝ)*
        Real.log (2*(dyadicHeight M (j+1) : ℝ)))/
        (dyadicHeight M j : ℝ)^2 :=
      div_le_div_of_nonneg_right (hCount _ hb) (sq_nonneg _)
    _ = _ := by
      unfold dyadicHeight dyadicTailMajorant
      push_cast
      rw [pow_succ,show (2 : ℝ)*((M : ℝ)*((2 : ℝ)^j*2)) =
        (4*(M : ℝ))*(2 : ℝ)^j by ring,
        Real.log_mul (by positivity) hp,Real.log_pow,div_pow,one_pow]
      field_simp [hmR.ne',hp] <;> ring

/-- Exact evaluation of both geometric moments in the dyadic bound. -/
theorem DYADIC_TAIL_MAJORANT_HAS_SUM (C : ℝ) (M : ℕ) (hM : 0 < M) :
    HasSum (dyadicTailMajorant C M) (4*C*Real.log (8*(M : ℝ))/(M : ℝ)) := by
  have hmR : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hg : HasSum (fun j : ℕ => (j : ℝ)*(1/2 : ℝ)^j) 2 := by
    convert (hasSum_coe_mul_geometric_of_norm_lt_one
      (r := (1/2 : ℝ)) (by norm_num)) using 1 <;> norm_num
  have h := (hasSum_geometric_two.mul_left
    (2*C/(M : ℝ)*Real.log (4*(M : ℝ)))).add
    (hg.mul_left (2*C/(M : ℝ)*Real.log 2))
  have he : 2*C/(M : ℝ)*Real.log (4*(M : ℝ))*2 +
      2*C/(M : ℝ)*Real.log 2*2 =
      4*C*Real.log (8*(M : ℝ))/(M : ℝ) := by
    rw [show (8 : ℝ)*(M : ℝ) = (4*(M : ℝ))*2 by ring,
      Real.log_mul (by positivity) (by norm_num)]
    field_simp [hmR] <;> ring
  simpa only [dyadicTailMajorant,he] using h

/-- Literal logarithmic zero-count bound gives the V40 dyadic tail estimate. -/
theorem ZERO_TAIL_LE_EXPLICIT_LOG_BUDGET
    (hS : ZeroKernelSummable) (C : ℝ) (hCount : ExplicitZeroCountBound C)
    (M : ℕ) (hM : 0 < M) :
    zeroTail M ≤ 4*C*Real.log (8*(M : ℝ))/(M : ℝ) := by
  have hs := DYADIC_TAIL_MAJORANT_HAS_SUM C M hM
  have hlim := (ZERO_TAIL_TENDS_ZERO hS).comp
    (dyadicHeight_tendsto_atTop M hM)
  have h := dist_le_tsum_of_dist_le_of_tendsto₀ (dyadicTailMajorant C M)
    (DYADIC_TAIL_STEP_MAJORANT hS C hCount M hM) hs.summable hlim
  rw [hs.tsum_eq] at h
  change dist (zeroTail (dyadicHeight M 0)) 0 ≤ _ at h
  simpa [dyadicHeight,Real.dist_eq,abs_of_nonneg (zeroTail_nonneg M)] using h

/-- Height zero is outside the logarithmic formula's domain and is
    explicitly assigned the exact tail. Positive heights use the formula. -/
def logarithmicTailBudget (C : ℝ) (M : ℕ) : ℝ :=
  if M=0 then zeroTail 0 else 4*C*Real.log (8*(M : ℝ))/(M : ℝ)

theorem LOGARITHMIC_TAIL_BUDGET_SOUND
    (hS : ZeroKernelSummable) (C : ℝ) (hCount : ExplicitZeroCountBound C) :
    TailBudgetSound (logarithmicTailBudget C) := by
  intro M
  by_cases h : M=0
  · subst M
    simp [logarithmicTailBudget]
  · rw [logarithmicTailBudget,if_neg h]
    exact ZERO_TAIL_LE_EXPLICIT_LOG_BUDGET hS C hCount M (Nat.pos_of_ne_zero h)

/-- The positive-height formula is asymptotically vanishing. -/
theorem LOGARITHMIC_TAIL_BUDGET_TENDS_ZERO (C : ℝ) :
    Tendsto (logarithmicTailBudget C) atTop (𝓝 0) := by
  have h0 : Tendsto (fun M : ℕ => Real.log (M : ℝ)/(M : ℝ))
      atTop (𝓝 0) := by
    have h := ((Real.isLittleO_log_rpow_atTop (r := 1) (by norm_num))
      .tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun M : ℕ => (M : ℝ)) atTop atTop)
    simpa [Function.comp_def,Real.rpow_one] using h
  have h1 := tendsto_const_div_atTop_nhds_zero_nat (Real.log 8)
  have h := (h1.add h0).const_mul (4*C)
  have he : (fun M : ℕ => 4*C*(Real.log 8/(M : ℝ) +
      Real.log (M : ℝ)/(M : ℝ))) =ᶠ[atTop] logarithmicTailBudget C := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with M hM
    have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [logarithmicTailBudget,if_neg hM.ne',Real.log_mul (by norm_num) hm]
    ring
  simpa only [add_zero,mul_zero] using h.congr' he

/-- The actual cofinal certificate with the explicit logarithmic tail budget. -/
theorem TPC_IFF_LOGARITHMIC_TAIL_CERTIFICATES
    (hS : ZeroKernelSummable) (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (C : ℝ) (hCount : ExplicitZeroCountBound C) :
    AttackOnTPC.TwinPrimeConjecture ↔
      CofinalCertifiedTwins (logarithmicTailBudget C) :=
  TPC_IFF_COFINAL_CERTIFIED_WEIL_TWINS hS hW hRH (logarithmicTailBudget C)
    (LOGARITHMIC_TAIL_BUDGET_SOUND hS C hCount)
    (LOGARITHMIC_TAIL_BUDGET_TENDS_ZERO C)

end MasterPackage.WeilQuantitativeHeightV41

#print axioms MasterPackage.WeilQuantitativeHeightV41.boundedZeroWeight_summable
#print axioms MasterPackage.WeilQuantitativeHeightV41.ZERO_TAIL_STEP_BOUND
#print axioms MasterPackage.WeilQuantitativeHeightV41.DYADIC_TAIL_MAJORANT_HAS_SUM
#print axioms MasterPackage.WeilQuantitativeHeightV41.ZERO_TAIL_LE_EXPLICIT_LOG_BUDGET
#print axioms MasterPackage.WeilQuantitativeHeightV41.TPC_IFF_LOGARITHMIC_TAIL_CERTIFICATES
