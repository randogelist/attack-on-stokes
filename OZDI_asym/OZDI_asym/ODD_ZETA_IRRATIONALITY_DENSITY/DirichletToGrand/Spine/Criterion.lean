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

/-- All indices of one arbitrarily late, arbitrarily long block must pass. -/
def SquareBlocks (c : ℕ → ℂ) : Prop :=
  ∀ N : ℕ, ∃ J H : ℕ, N ≤ J ∧ N ≤ H ∧
    ∀ j : ℕ, J < j → j ≤ J + H → -((j^2 : ℕ) : ℝ) ≤ (c (j^2-1)).re

/-- Real part of the expansion after subtracting the nearest simple poles
of F'/F. A zero of order m gives m copies of its phase. -/
def LeadingTerms (x : ℕ → ℂ) : Prop :=
  ∃ (m : ℕ) (u : Fin (m+1) → ℂ) (b : ℝ), (∀ i, ‖u i‖ = 1) ∧ 1 < b ∧
    Tendsto (fun n : ℕ => (x (n-1)).re / b ^ n + ∑ i, (u i ^ n).re) atTop (𝓝 0)

/-- Analytic input only in the case of a disk zero. -/
def PoleExpansion (F : ℂ → ℂ) : Prop :=
  (∃ w ∈ Metric.ball (0 : ℂ) 1, F w = 0) → LeadingTerms (logarithmicTaylor F)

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

private theorem small_ratio (b B : ℝ) (hb : 1 < b) :
    ∀ᶠ n : ℕ in atTop, ((n : ℝ) + B) / b ^ n < 1/4 := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ) + B) / b ^ n) atTop (𝓝 0) := by
    have t := (tendsto_pow_const_div_const_pow_of_one_lt 1 hb).add
      ((tendsto_pow_const_div_const_pow_of_one_lt 0 hb).const_mul B)
    simpa only [add_div, pow_one, pow_zero, mul_one, ← mul_div_assoc,
      mul_zero, add_zero] using t
  exact (tendsto_order.1 h).2 (1/4) (by norm_num)

private theorem real_error {x c : ℕ → ℂ} {B : ℝ} (h : ∀ k, ‖x k - c k‖ ≤ B)
    (k : ℕ) : |(x k).re - (c k).re| ≤ B := by
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (h k)

/-- A disk pole expansion forces failures in every sufficiently long late
block. The arbitrary bounded perturbation includes truncation of the sum. -/
theorem LeadingTerms.no_blocks {x c : ℕ → ℂ} (lead : LeadingTerms x)
    (err : BoundedDifference x c) : ¬ SquareBlocks c := by
  obtain ⟨m, u, b, hu, hb, ht⟩ := lead
  obtain ⟨B, _, hB⟩ := err
  obtain ⟨K, hK⟩ := Phases.square_returns u hu (1/2) (by norm_num)
  have he : ∀ᶠ n : ℕ in atTop,
      (x (n-1)).re / b ^ n + ∑ i, (u i ^ n).re < 1/4 :=
    (tendsto_order.1 ht).2 (1/4) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (he.and (small_ratio b B hb))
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
