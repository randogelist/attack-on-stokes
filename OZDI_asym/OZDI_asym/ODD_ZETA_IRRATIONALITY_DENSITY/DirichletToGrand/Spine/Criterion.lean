import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.DirichletToGrand.Spine.Leading
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.DirichletToGrand.Spine.Cutoff
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.DirichletToGrand.Spine.Recurrence
import Mathlib.Analysis.SpecificLimits.Normed

/-! A one-sided test applied to square samples. The analytic input refers
only to the ordinary, untruncated Taylor coefficients at all integer indices.
It contains neither a square-index assertion nor a prime-sum bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Secondgen.Admission.OddURH.DirichletToGrand

open Filter LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHTaylorObstruction
open LanglandsAssembly.GrandRHTaylorEquivalence LanglandsAssembly.GrandRHPoleRegularization
open LanglandsAssembly.GrandRHNativeAnalyticClosure
open scoped Topology

/-- Every sample of one arbitrarily late, arbitrarily long block passes. -/
def BlocksAt (c : ℕ → ℂ) (w : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, ∃ J H : ℕ, N ≤ J ∧ N ≤ H ∧
    ∀ j : ℕ, J < j → j ≤ J + H → -w (j^2) ≤ (c (j^2-1)).re

def SquareBlocks (c : ℕ → ℂ) : Prop := BlocksAt c (fun n => (n : ℝ))

/-- This second version works without any boundary hypothesis. -/
def SquareRates (c : ℕ → ℂ) : Prop :=
  ∀ a : ℝ, 1 < a → BlocksAt c (fun n => a ^ n)

/-- A single countable version. The Nth test requests just N consecutive
samples and uses a threshold whose base tends to one. -/
def DiagonalBlocks (c : ℕ → ℂ) : Prop :=
  ∀ N : ℕ, ∃ J : ℕ, N ≤ J ∧ ∀ j : ℕ, J < j → j ≤ J + N →
    -(((1 : ℝ) + 1 / ((N : ℝ) + 1)) ^ (j^2)) ≤ (c (j^2-1)).re

theorem diagonal_iff_rates (c : ℕ → ℂ) : DiagonalBlocks c ↔ SquareRates c := by
  constructor
  · intro test a ha N
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (a - 1))
    let M := max k N
    have hm : (1 : ℝ) + 1 / ((M : ℝ) + 1) ≤ a := by
      have hkM : (k : ℝ) ≤ M := by exact_mod_cast (show k ≤ M from le_max_left _ _)
      have hh := (div_lt_iff₀ (by linarith : 0 < a-1)).mp hk
      have hh' : 1 / ((M : ℝ) + 1) ≤ a-1 := by
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith [mul_le_mul_of_nonneg_right hkM (by linarith : 0 ≤ a-1)]
      linarith
    obtain ⟨J, hJ, h⟩ := test M
    have hNM : N ≤ M := le_max_right _ _
    refine ⟨J, M, hNM.trans hJ, hNM, ?_⟩
    intro j hj hj'
    exact (neg_le_neg (pow_le_pow_left₀ (by positivity) hm (j^2))).trans (h j hj hj')
  · intro rates N
    have h : (1 : ℝ) < 1 + 1 / ((N : ℝ) + 1) := by
      exact lt_add_of_pos_right _ (by positivity)
    obtain ⟨J, H, hJ, hH, good⟩ := rates _ h N
    exact ⟨J, hJ, fun j hj hj' => good j hj (by omega)⟩

/-- Boundary regularity consequence used only for necessity.
Holomorphy in the open disk alone does not give this decay. -/
def BoundaryDecay (F : ℂ → ℂ) : Prop :=
  (∀ w ∈ Metric.ball (0 : ℂ) 1, F w ≠ 0) →
    Tendsto (fun n : ℕ => (logarithmicTaylor F (n-1)).re / (n : ℝ)) atTop (𝓝 0)

private theorem half_sum {m : ℕ} {u : Fin (m+1) → ℂ} {n : ℕ}
    (h : Phases.Near u n (1/2)) :
    (1 : ℝ)/2 ≤ ∑ i, (u i ^ n).re := by
  have hl (i : Fin (m+1)) : (1 : ℝ) / 2 ≤ (u i ^ n).re := by
    have hr := (abs_le.mp (Complex.abs_re_le_norm (u i ^ n - 1))).1
    rw [Complex.sub_re, Complex.one_re] at hr
    linarith [h i]
  exact (hl 0).trans (Finset.single_le_sum (f := fun i => (u i ^ n).re)
    (fun i _ => (by norm_num : (0 : ℝ) ≤ 1/2).trans (hl i)) (Finset.mem_univ _))

private theorem ratio_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Tendsto (fun n : ℕ => a^n / b^n) atTop (𝓝 0) := by
  have hb : 0 < b := ha.trans_lt hab
  simpa only [div_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha hb.le) ((div_lt_one₀ hb).mpr hab)

private theorem real_error {x c : ℕ → ℂ} {B : ℝ} (h : ∀ k, ‖x k - c k‖ ≤ B)
    (k : ℕ) : |(x k).re - (c k).re| ≤ B := by
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (h k)

/-- A disk pole expansion forces failures in every sufficiently long late
block. The arbitrary bounded perturbation includes truncation of the sum. -/
theorem LeadingTerms.obstructs {x c : ℕ → ℂ} (lead : LeadingTerms x)
    (err : BoundedDifference x c) :
    ∃ b : ℝ, 1 < b ∧ ∀ w : ℕ → ℝ,
      Tendsto (fun n : ℕ => w n / b^n) atTop (𝓝 0) → ¬ BlocksAt c w := by
  obtain ⟨m, u, b, hu, hb, ht⟩ := lead
  obtain ⟨B, _, hB⟩ := err
  obtain ⟨K, hK⟩ := Phases.square_returns u hu (1/2) (by norm_num)
  have he : ∀ᶠ n : ℕ in atTop,
      (x (n-1)).re / b ^ n + ∑ i, (u i ^ n).re < 1/4 :=
    (tendsto_order.1 ht).2 (1/4) (by norm_num)
  refine ⟨b, hb, ?_⟩
  intro w hw
  have hratio : Tendsto (fun n : ℕ => (w n + B) / b ^ n) atTop (𝓝 0) := by
    have t := hw.add ((ratio_zero zero_le_one hb).const_mul B)
    simpa only [add_div, one_pow, ← mul_div_assoc, mul_one, mul_zero, add_zero] using t
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (he.and ((tendsto_order.1 hratio).2 (1/4) (by norm_num)))
  intro blocks
  obtain ⟨J, H, hJ, hH, good⟩ := blocks (max K N)
  obtain ⟨j, hj, hj', near⟩ := hK J
  have hj2 : j ≤ j^2 := by
    simpa only [pow_two, one_mul] using Nat.mul_le_mul_right j (show 1 ≤ j by omega)
  have hpass := good j hj (by omega)
  obtain ⟨hmain, htail⟩ := hN (j^2) (by omega)
  have hneg : (x (j^2-1)).re / b ^ (j^2) < -(1/4) := by
    linarith [half_sum near]
  have hb0 : 0 < b ^ (j^2) := pow_pos (by linarith) _
  have hx := (div_lt_iff₀ hb0).mp hneg
  have hy := (div_lt_iff₀ hb0).mp htail
  linarith [(abs_le.mp (real_error hB (j^2-1))).1]

theorem LeadingTerms.no_blocks {x c : ℕ → ℂ} (lead : LeadingTerms x)
    (err : BoundedDifference x c) : ¬ SquareBlocks c := by
  obtain ⟨b, hb, bad⟩ := lead.obstructs err
  apply bad (fun n => (n : ℝ))
  simpa only [pow_one] using tendsto_pow_const_div_const_pow_of_one_lt 1 hb

theorem LeadingTerms.no_rates {x c : ℕ → ℂ} (lead : LeadingTerms x)
    (err : BoundedDifference x c) : ¬ SquareRates c := by
  obtain ⟨b, hb, bad⟩ := lead.obstructs err
  obtain ⟨a, ha, hab⟩ := exists_between hb
  intro h
  exact bad (fun n => a ^ n) (ratio_zero (by linarith) hab) (h a ha)

theorem rates_of_subexponential {c : ℕ → ℂ} (bound : Subexponential c) : SquareRates c := by
  intro b hb
  obtain ⟨a, ha, hab⟩ := exists_between hb
  obtain ⟨C, hC, hc⟩ := bound a ha
  have hlim : Tendsto (fun n : ℕ => C * a^n / b^n) atTop (𝓝 0) := by
    simpa only [← mul_div_assoc, mul_zero] using
      (ratio_zero (by linarith : 0 ≤ a) hab).const_mul C
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 1 zero_lt_one)
  intro L
  refine ⟨max L N, L, le_max_left _ _, le_rfl, ?_⟩
  intro j hj _
  have hj2 : j ≤ j^2 := by
    simpa only [pow_two, one_mul] using Nat.mul_le_mul_right j (show 1 ≤ j by omega)
  have he := (div_lt_one₀ (pow_pos (by linarith : 0 < b) (j^2))).mp (hN (j^2) (by omega))
  have hle : ‖c (j^2-1)‖ ≤ b^(j^2) :=
    (hc _).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ha.le (Nat.sub_le (j^2) 1)) hC).trans he.le)
  exact (abs_le.mp ((Complex.abs_re_le_norm _).trans hle)).1

theorem blocks_of_decay {x c : ℕ → ℂ}
    (decay : Tendsto (fun n : ℕ => (x (n-1)).re / (n : ℝ)) atTop (𝓝 0))
    (err : BoundedDifference x c) : SquareBlocks c := by
  obtain ⟨B, _, hB⟩ := err
  have h : ∀ᶠ n : ℕ in atTop, -(1/2 : ℝ) < (x (n-1)).re / (n : ℝ) :=
    (tendsto_order.1 decay).1 (-(1/2)) (by norm_num)
  have hbig : ∀ᶠ n : ℕ in atTop, 2 * B < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2 * B))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.and hbig)
  intro L
  refine ⟨max L N, L, le_max_left _ _, le_rfl, ?_⟩
  intro j hj _
  have hj2 : j ≤ j^2 := by
    simpa only [pow_two, one_mul] using Nat.mul_le_mul_right j (show 1 ≤ j by omega)
  obtain ⟨hsmall, hlarge⟩ := hN (j^2) (by omega)
  have hp : (0 : ℝ) < ((j^2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < j^2 by omega)
  have hlow := (lt_div_iff₀ hp).mp hsmall
  linarith [(abs_le.mp (real_error hB (j^2-1))).2]

variable {A : AutomorphicData}

/-- Both the original and the shorter finite sum have bounded error
relative to the same analytic germ. -/
theorem short_error (P : PrimeCayleyContinuationInputs A) (d : A.Datum) :
    BoundedDifference (logarithmicTaylor (P.continuation.regularized d))
      (shortLaguerre A d) := by
  rw [show logarithmicTaylor (P.continuation.regularized d) = taylorCoefficient A d from
    funext (continuation_taylor_eq A P.continuation d)]
  exact bounded_six A P.primeIdentity P.absoluteMoment d

theorem finite_iff_disk (P : PrimeCayleyContinuationInputs A) (d : A.Datum) :
    Subexponential (finitePrimeLaguerre A d) ↔
      ∀ w ∈ Metric.ball (0 : ℂ) 1, P.continuation.regularized d w ≠ 0 := by
  have h := logarithmicTaylor_subexponential_iff_zeroFree
    (P.continuation.regularized d) (P.continuation.analytic d) (P.continuation.centerNonzero d)
  rw [show logarithmicTaylor (P.continuation.regularized d) = taylorCoefficient A d from
    funext (continuation_taylor_eq A P.continuation d)] at h
  exact (subexponential_iff_of_boundedDifference
    (boundedDifference_of_exponentialTail A P.exponentialTail d)).symm.trans h

theorem rates_iff_finite (P : PrimeCayleyContinuationInputs A) (d : A.Datum)
    (pole : PoleExpansion (P.continuation.regularized d)) :
    SquareRates (shortLaguerre A d) ↔ Subexponential (finitePrimeLaguerre A d) := by
  rw [finite_iff_disk P d]
  constructor
  · intro test w hw hz
    exact (pole ⟨w, hw, hz⟩).no_rates (short_error P d) test
  · intro h
    exact rates_of_subexponential
      ((subexponential_iff_of_boundedDifference (short_error P d)).mp
        (logarithmicTaylor_subexponential_of_zeroFree _ (P.continuation.analytic d) h))

theorem finite_of_blocks (P : PrimeCayleyContinuationInputs A) (d : A.Datum)
    (pole : PoleExpansion (P.continuation.regularized d))
    (blocks : SquareBlocks (shortLaguerre A d)) :
    Subexponential (finitePrimeLaguerre A d) := by
  apply (finite_iff_disk P d).mpr
  intro w hw hz
  exact (pole ⟨w, hw, hz⟩).no_blocks (short_error P d) blocks

theorem blocks_of_finite (P : PrimeCayleyContinuationInputs A) (d : A.Datum)
    (bdry : BoundaryDecay (P.continuation.regularized d))
    (bound : Subexponential (finitePrimeLaguerre A d)) :
    SquareBlocks (shortLaguerre A d) :=
  blocks_of_decay (bdry ((finite_iff_disk P d).mp bound)) (short_error P d)

end Secondgen.Admission.OddURH.DirichletToGrand

end
