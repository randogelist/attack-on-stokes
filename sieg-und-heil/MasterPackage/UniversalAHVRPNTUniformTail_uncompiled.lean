import LanglandsAssembly.AHVRPNTSharpCutoffClosure
import LanglandsAssembly.UniversalGrandRHBridge
import Mathlib.Analysis.Complex.LocallyUniformLimit

set_option autoImplicit false
noncomputable section

open Filter Set Metric
open scoped Topology

namespace MasterPackage.UniversalAHVRPNTUniformTail

open LanglandsAssembly
open LanglandsAssembly.AHVRPNTSharpCutoff

/-!
# Selected-family AHVRPNT cutoff transfer

Source-only candidate. A compact, asymptotic cutoff-tail estimate along a
selected sequence, together with fixed-cutoff matching, yields one shared
locally uniform limit of the source responses and the target cutoff sums.

The target logarithmic derivative is identified on the absolute-convergence
region. The existing analytic-order receiving theorem then excludes zeros.
No Montel extraction, all-conductor estimate, or RH premise is needed in
this receiving argument. The genuine arithmetic cutoff supply is OPEN.

Characterwise AHVRPNT bounds do not supply this moving-conductor estimate.
A pole-seed obstruction also prevents using this criterion indiscriminately
across a target pole, without pole subtraction or domain restriction.
-/

/-- Each fixed cutoff is matched locally uniformly along the selected family. -/
def FixedCutoffMatching
    (D : Set ℂ) (P : ℕ → ℕ → ℂ → ℂ) (Q : ℕ → ℂ → ℂ) : Prop :=
  ∀ X : ℕ, ∀ K ⊆ D, IsCompact K →
    TendstoUniformlyOn (fun n => P n X) (Q X) atTop K

/-- Only sufficiently late indices of the selected family are controlled.
The index threshold may depend on the compact, tolerance and cutoff. -/
def AsymptoticUniformCutoffTails
    (D : Set ℂ) (H : ℕ → ℂ → ℂ) (P : ℕ → ℕ → ℂ → ℂ) : Prop :=
  ∀ K ⊆ D, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ z ∈ K,
        dist (H n z) (P n X z) < ε

/-- One sufficiently accurate matched cutoff makes the source sequence
uniformly Cauchy on the compact. -/
theorem COMPACT_CAUCHY_OF_MATCHING_AND_TIGHT_TAILS
    (D : Set ℂ) (H : ℕ → ℂ → ℂ)
    (P : ℕ → ℕ → ℂ → ℂ) (Q : ℕ → ℂ → ℂ)
    (hm : FixedCutoffMatching D P Q)
    (ht : AsymptoticUniformCutoffTails D H P)
    (K : Set ℂ) (hKD : K ⊆ D) (hK : IsCompact K) :
    UniformCauchySeqOn H atTop K := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  obtain ⟨X₀, hX₀⟩ := ht K hKD hK (ε / 5) (by linarith)
  obtain ⟨N, hN⟩ := hX₀ X₀ le_rfl
  obtain ⟨M, hM⟩ := eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.mp
      (hm X₀ K hKD hK) (ε / 5) (by linarith))
  refine ⟨max N M, ?_⟩
  intro i hi j hj z hz
  have hiN := (le_max_left N M).trans hi
  have hjN := (le_max_left N M).trans hj
  have hiM := (le_max_right N M).trans hi
  have hjM := (le_max_right N M).trans hj
  have h₁ := hN i hiN z hz
  have h₂ : dist (P i X₀ z) (Q X₀ z) < ε / 5 := by
    first
    | exact hM i hiM z hz
    | simpa only [dist_comm] using hM i hiM z hz
  have h₃ : dist (Q X₀ z) (P j X₀ z) < ε / 5 := by
    first
    | exact hM j hjM z hz
    | simpa only [dist_comm] using hM j hjM z hz
  have h₄ : dist (P j X₀ z) (H j z) < ε / 5 := by
    simpa only [dist_comm] using hN j hjN z hz
  have t₁ := dist_triangle (H i z) (P i X₀ z) (H j z)
  have t₂ := dist_triangle (P i X₀ z) (Q X₀ z) (H j z)
  have t₃ := dist_triangle (Q X₀ z) (P j X₀ z) (H j z)
  linarith

/-- Complete-space convergence produces a common limit for both index
directions. The tail estimate is taken after fixed-cutoff matching; no
unjustified exchange of two infinite limits is used. -/
theorem MATCHED_TIGHT_CUTOFFS_HAVE_SHARED_LIMIT
    (D : Set ℂ) (hD : IsOpen D) (H : ℕ → ℂ → ℂ)
    (P : ℕ → ℕ → ℂ → ℂ) (Q : ℕ → ℂ → ℂ)
    (hm : FixedCutoffMatching D P Q)
    (ht : AsymptoticUniformCutoffTails D H P) :
    ∃ G : ℂ → ℂ,
      TendstoLocallyUniformlyOn H G atTop D ∧
      TendstoLocallyUniformlyOn Q G atTop D := by
  classical
  have hC : ∀ K ⊆ D, IsCompact K → UniformCauchySeqOn H atTop K :=
    COMPACT_CAUCHY_OF_MATCHING_AND_TIGHT_TAILS D H P Q hm ht
  have hp : ∀ z ∈ D, CauchySeq (fun n => H n z) := by
    intro z hz
    have hs : ({z} : Set ℂ) ⊆ D := singleton_subset_iff.mpr hz
    have hc := Metric.uniformCauchySeqOn_iff.mp
      (hC {z} hs isCompact_singleton)
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    exact ⟨N, fun i hi j hj => hN i hi j hj z (by simp)⟩
  let G : ℂ → ℂ := fun z =>
    if hz : z ∈ D then
      Classical.choose (cauchySeq_tendsto_of_complete (hp z hz))
    else 0
  have hpoint : ∀ z ∈ D, Tendsto (fun n => H n z) atTop (𝓝 (G z)) := by
    intro z hz
    simp only [G, dif_pos hz]
    exact Classical.choose_spec (cauchySeq_tendsto_of_complete (hp z hz))
  have hHL : TendstoLocallyUniformlyOn H G atTop D := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hD).mpr
    intro K hKD hK
    exact (hC K hKD hK).tendstoUniformlyOn_of_tendsto
      (fun z hz => hpoint z (hKD hz))
  refine ⟨G, hHL, ?_⟩
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hD).mpr
  intro K hKD hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨X₀, hX₀⟩ := ht K hKD hK (ε / 2) (by linarith)
  refine eventually_atTop.2 ⟨X₀, ?_⟩
  intro X hX z hz
  obtain ⟨N, hN⟩ := hX₀ X hX
  have hP := (hm X K hKD hK).tendstoLocallyUniformlyOn.tendsto_at hz
  have hdist : Tendsto (fun n => dist (H n z) (P n X z))
      atTop (𝓝 (dist (G z) (Q X z))) :=
    (hpoint z (hKD hz)).dist hP
  have hle : dist (G z) (Q X z) ≤ ε / 2 :=
    le_of_tendsto_of_tendsto hdist tendsto_const_nhds
      (eventually_atTop.2 ⟨N, fun n hn => (hN n hn z hz).le⟩)
  first
  | exact hle.trans_lt (by linarith)
  | simpa only [dist_comm] using hle.trans_lt (show ε / 2 < ε by linarith)

/-- Holomorphic finite target cutoffs yield a holomorphic common limit. -/
theorem MATCHED_TIGHT_CUTOFFS_HAVE_ANALYTIC_LIMIT
    (D : Set ℂ) (hD : IsOpen D) (H : ℕ → ℂ → ℂ)
    (P : ℕ → ℕ → ℂ → ℂ) (Q : ℕ → ℂ → ℂ)
    (hm : FixedCutoffMatching D P Q)
    (ht : AsymptoticUniformCutoffTails D H P)
    (hQ : ∀ X, AnalyticOnNhd ℂ (Q X) D) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G D ∧
      TendstoLocallyUniformlyOn H G atTop D ∧
      TendstoLocallyUniformlyOn Q G atTop D := by
  obtain ⟨G, hH, hL⟩ := MATCHED_TIGHT_CUTOFFS_HAVE_SHARED_LIMIT
    D hD H P Q hm ht
  have hdiff : DifferentiableOn ℂ G D :=
    hL.differentiableOn
      (Filter.Eventually.of_forall (fun X => (hQ X).differentiableOn)) hD
  exact ⟨G, hdiff.analyticOnNhd hD, hH, hL⟩

/-- Use the existing AHVRPNT analytic-order obstruction. The Euler identity
is only required at Re(s)>1; the holomorphic limit is constructed from
the selected-family tail condition rather than assumed. -/
theorem ENTIRE_ZERO_EXCLUSION_OF_MATCHED_UNIFORM_TAILS
    (F : ℂ → ℂ) (hF : Differentiable ℂ F) (h₂ : F 2 ≠ 0)
    (H : ℕ → ℂ → ℂ) (P : ℕ → ℕ → ℂ → ℂ) (Q : ℕ → ℂ → ℂ)
    (hm : FixedCutoffMatching rightDomain P Q)
    (ht : AsymptoticUniformCutoffTails rightDomain H P)
    (hQ : ∀ X, AnalyticOnNhd ℂ (Q X) rightDomain)
    (hEuler : ∀ s : ℂ, 1 < s.re →
      Tendsto (fun X => Q X s * F s) atTop (𝓝 (deriv F s))) :
    ∀ z : ℂ, (1 / 2 : ℝ) < z.re → F z ≠ 0 := by
  obtain ⟨G, hG, _hH, hL⟩ := MATCHED_TIGHT_CUTOFFS_HAVE_ANALYTIC_LIMIT
    rightDomain rightDomain_open H P Q hm ht hQ
  apply HARMONIC_EXTENSION_TO_ZERO_EXCLUSION F G hF h₂ hG
  intro s hs
  have hsD : s ∈ rightDomain := by
    change (1 / 2 : ℝ) < s.re
    linarith
  have hlim : Tendsto (fun X => Q X s * F s) atTop
      (𝓝 (G s * F s)) :=
    (hL.tendsto_at hsD).mul tendsto_const_nhds
  exact tendsto_nhds_unique hlim (hEuler s hs)

/-- Family-level supply, with the actual completed functions and exact
zero readout explicit. For an incomplete L-function response, the Q
cutoffs must include the correct analytic completion correction. -/
structure UniversalAHVRPNTTailSupply (U : UniversalCompletedLFamily) where
  completion : U.Object → ℂ → ℂ
  entire : ∀ L, Differentiable ℂ (completion L)
  anchor : ∀ L, completion L 2 ≠ 0
  zero_readout : ∀ L z, U.nontrivialZero L z → completion L z = 0
  sourceResponse : U.Object → ℕ → ℂ → ℂ
  sourceCutoff : U.Object → ℕ → ℕ → ℂ → ℂ
  targetCutoff : U.Object → ℕ → ℂ → ℂ
  matching : ∀ L, FixedCutoffMatching rightDomain
    (sourceCutoff L) (targetCutoff L)
  tails : ∀ L, AsymptoticUniformCutoffTails rightDomain
    (sourceResponse L) (sourceCutoff L)
  target_analytic : ∀ L X, AnalyticOnNhd ℂ (targetCutoff L X) rightDomain
  euler : ∀ L s, 1 < s.re →
    Tendsto (fun X => targetCutoff L X s * completion L s)
      atTop (𝓝 (deriv (completion L) s))
  reflection : ∀ L z, U.nontrivialZero L z →
    ∃ M : U.Object, ∃ w : ℂ, U.nontrivialZero M w ∧ w.re = 1 - z.re

theorem UNIVERSAL_RH_OF_AHVRPNT_SELECTED_FAMILY_TAILS
    (U : UniversalCompletedLFamily) (B : UniversalAHVRPNTTailSupply U) :
    UNIVERSAL_RH_PLUS U := by
  have hR : ∀ L z, U.nontrivialZero L z → z.re ≤ (1 : ℝ) / 2 := by
    intro L z hz
    by_contra hn
    exact (ENTIRE_ZERO_EXCLUSION_OF_MATCHED_UNIFORM_TAILS
      (B.completion L) (B.entire L) (B.anchor L)
      (B.sourceResponse L) (B.sourceCutoff L) (B.targetCutoff L)
      (B.matching L) (B.tails L) (B.target_analytic L) (B.euler L)
      z (lt_of_not_ge hn)) (B.zero_readout L z hz)
  intro L z hz
  have hle := hR L z hz
  obtain ⟨M, w, hw, he⟩ := B.reflection L z hz
  have hwle := hR M w hw
  linarith

/-- A pole germ cannot be the analytic limit of a matched tight-cutoff
family on a domain containing the pole. This is a separate obstruction
to conductor-uniformity without pole-aware normalization. -/
theorem POLE_SEED_EXCLUDES_MATCHED_UNIFORM_TAILS
    (D S : Set ℂ) (hD : IsOpen D) (hconn : IsPreconnected D)
    (hS : IsOpen S) (hSD : S ⊆ D)
    (a b : ℂ) (ha : a ∈ S) (hb : b ∈ D)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f D) (hfb : f b ≠ 0)
    (H : ℕ → ℂ → ℂ) (P : ℕ → ℕ → ℂ → ℂ) (Q : ℕ → ℂ → ℂ)
    (hm : FixedCutoffMatching D P Q)
    (hQ : ∀ X, AnalyticOnNhd ℂ (Q X) D)
    (hseed : ∀ z ∈ S, Tendsto (fun n => (z - b) * H n z)
      atTop (𝓝 (f z))) :
    ¬ AsymptoticUniformCutoffTails D H P := by
  intro ht
  obtain ⟨G, hG, hHL, _hL⟩ :=
    MATCHED_TIGHT_CUTOFFS_HAVE_ANALYTIC_LIMIT D hD H P Q hm ht hQ
  have hlinear : AnalyticOnNhd ℂ (fun z : ℂ => z - b) D :=
    fun z _ => analyticAt_id.sub analyticAt_const
  have hprod : AnalyticOnNhd ℂ (fun z => (z - b) * G z) D :=
    hlinear.mul hG
  have hEq : (fun z => (z - b) * G z) =ᶠ[𝓝 a] f := by
    filter_upwards [hS.mem_nhds ha] with z hz
    exact tendsto_nhds_unique
      (tendsto_const_nhds.mul (hHL.tendsto_at (hSD hz))) (hseed z hz)
  have hall := hprod.eqOn_of_preconnected_of_eventuallyEq
    hf hconn (hSD ha) hEq
  have hz : (0 : ℂ) = f b := by simpa using hall hb
  exact hfb hz.symm

end MasterPackage.UniversalAHVRPNTUniformTail

#print axioms MasterPackage.UniversalAHVRPNTUniformTail.MATCHED_TIGHT_CUTOFFS_HAVE_SHARED_LIMIT
#print axioms MasterPackage.UniversalAHVRPNTUniformTail.ENTIRE_ZERO_EXCLUSION_OF_MATCHED_UNIFORM_TAILS
#print axioms MasterPackage.UniversalAHVRPNTUniformTail.UNIVERSAL_RH_OF_AHVRPNT_SELECTED_FAMILY_TAILS
#print axioms MasterPackage.UniversalAHVRPNTUniformTail.POLE_SEED_EXCLUDES_MATCHED_UNIFORM_TAILS
