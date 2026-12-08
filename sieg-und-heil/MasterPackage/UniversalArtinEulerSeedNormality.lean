import MasterPackage.UniversalArtinAnalyticApproximation
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.Complex.LocallyUniformLimit

set_option autoImplicit false
noncomputable section

open Filter Set Metric
open scoped BigOperators Topology

namespace MasterPackage.UniversalArtinEulerSeedNormality

open LanglandsAssembly
open MasterPackage.UniversalCayleyArtinOrderBridge
open MasterPackage.UniversalArtinAnalyticApproximation

/-!
The finite Dirichlet Fourier cancellation is an arithmetic primitive for
finite-prime phase density. The analytic rib identifies a normal subsequence
from Euler-region convergence and proves zero exclusion. Actual phase density,
tempered Euler parameters, seed convergence, conductor-uniform local
boundedness and Montel extraction are not formalized by this module.
-/

theorem DIRICHLET_FINITE_FOURIER_CANCELLATION
    (q a b : ℕ) [NeZero q] [Fact q.Prime]
    (ha : 0 < a) (haq : a < q) (hbq : b < q) (hab : a ≠ b) :
    (∑ χ : DirichletCharacter ℂ q,
      χ ((a : ZMod q)⁻¹) * χ (b : ZMod q)) = 0 := by
  have ha0 : (a : ZMod q) ≠ 0 := by
    intro h
    have hv := congrArg (fun x : ZMod q => x.val) h
    have hz : a = 0 := by
      simpa only [ZMod.val_natCast_of_lt haq, ZMod.val_zero] using hv
    exact (Nat.ne_of_gt ha) hz
  have hau : IsUnit (a : ZMod q) := isUnit_iff_ne_zero.mpr ha0
  have hab' : (a : ZMod q) ≠ (b : ZMod q) := by
    intro h
    have hv := congrArg (fun x : ZMod q => x.val) h
    exact hab (by
      simpa only [ZMod.val_natCast_of_lt haq,
        ZMod.val_natCast_of_lt hbq] using hv)
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hau, if_neg hab']

/-- A seed limit and one cofinal normal subsequence identify its analytic
limit throughout the connected continuation domain. -/
theorem NORMAL_SUBSEQUENCE_IDENTIFIES_EULER_SEED
    (Ω S : Set ℂ) (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hS : IsOpen S) (hSΩ : S ⊆ Ω) (a : ℂ) (ha : a ∈ S)
    (f h : ℂ → ℂ) (G : ℕ → ℂ → ℂ) (φ : ℕ → ℕ)
    (hf : AnalyticOnNhd ℂ f Ω)
    (hG : ∀ n, AnalyticOnNhd ℂ (G n) Ω)
    (hφ : Tendsto φ atTop atTop)
    (hseed : ∀ z ∈ S, Tendsto (fun n => G n z) atTop (𝓝 (f z)))
    (hlim : TendstoLocallyUniformlyOn (fun n => G (φ n)) h atTop Ω) :
    EqOn h f Ω := by
  have hAnalytic : AnalyticOnNhd ℂ h Ω :=
    (hlim.differentiableOn
      (Filter.Eventually.of_forall (fun n => (hG (φ n)).differentiableOn))
      hΩ).analyticOnNhd hΩ
  have heq : h =ᶠ[𝓝 a] f := by
    filter_upwards [hS.mem_nhds ha] with z hz
    exact tendsto_nhds_unique
      (hlim.tendsto_at (hSΩ hz)) ((hseed z hz).comp hφ)
  exact hAnalytic.eqOn_of_preconnected_of_eventuallyEq hf hconn
    (hSΩ ha) heq

/-- Zero-free normal approximants cannot approach a nonzero analytic
target with an isolated interior zero. -/
theorem ZERO_FREE_TARGET_OF_EULER_SEED_NORMAL_SUBSEQUENCE
    (Ω S : Set ℂ) (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hS : IsOpen S) (hSΩ : S ⊆ Ω) (a : ℂ) (ha : a ∈ S)
    (f h : ℂ → ℂ) (G : ℕ → ℂ → ℂ) (φ : ℕ → ℕ)
    (hf : AnalyticOnNhd ℂ f Ω) (hfa : f a ≠ 0)
    (hG : ∀ n, AnalyticOnNhd ℂ (G n) Ω)
    (hGnz : ∀ n z, z ∈ Ω → G n z ≠ 0)
    (hφ : Tendsto φ atTop atTop)
    (hseed : ∀ z ∈ S, Tendsto (fun n => G n z) atTop (𝓝 (f z)))
    (hlim : TendstoLocallyUniformlyOn (fun n => G (φ n)) h atTop Ω) :
    ∀ c ∈ Ω, f c ≠ 0 := by
  have heq := NORMAL_SUBSEQUENCE_IDENTIFIES_EULER_SEED Ω S hΩ
    hconn hS hSΩ a ha f h G φ hf hG hφ hseed hlim
  intro c hc hzero
  have hgerm := NONZERO_GERM_OF_ANALYTIC_ANCHOR Ω hconn f hf
    c a hc (hSΩ ha) hfa
  obtain ⟨r, hr, hsub, δ, hδ, hmargin⟩ :=
    ISOLATED_ZERO_HAS_BOUNDARY_MARGIN Ω hΩ f hf c hc hgerm
  have huni : TendstoUniformlyOn (fun n => G (φ n)) h atTop
      (closedBall c r) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall c r)).mp (hlim.mono hsub)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp huni δ hδ).exists
  have hclose : ∀ w ∈ closedBall c r, ‖f w - G (φ n) w‖ < δ := by
    intro w hw
    have hd : dist (h w) (G (φ n) w) < δ := by
      first
      | exact hn w hw
      | simpa only [dist_comm] using hn w hw
    rw [heq (hsub hw), dist_eq_norm] at hd
    exact hd
  obtain ⟨w, hw, hwzero⟩ := ZERO_PERSISTS_UNDER_DISK_APPROXIMATION
    f (G (φ n)) c r δ hr hδ hzero
    ((hG (φ n)).mono hsub) hmargin hclose
  exact hGnz (φ n) w (hsub hw) hwzero

def RightHalfZeroExclusion (U : UniversalCompletedLFamily) : Prop :=
  ∀ L z, U.nontrivialZero L z → ¬ ((1 : ℝ) / 2 < z.re)

def ReflectedZeroFamily (U : UniversalCompletedLFamily) : Prop :=
  ∀ L z, U.nontrivialZero L z →
    ∃ (M : U.Object) (w : ℂ), U.nontrivialZero M w ∧ w.re = 1 - z.re

theorem UNIVERSAL_RH_OF_RIGHT_HALF_AND_REFLECTION
    (U : UniversalCompletedLFamily) (hR : RightHalfZeroExclusion U)
    (hF : ReflectedZeroFamily U) : UNIVERSAL_RH_PLUS U := by
  intro L z hz
  have hle : z.re ≤ (1 : ℝ) / 2 := le_of_not_gt (hR L z hz)
  obtain ⟨M, w, hw, heq⟩ := hF L z hz
  have hwle : w.re ≤ (1 : ℝ) / 2 := le_of_not_gt (hR M w hw)
  linarith

/-- Actual source product sequence, seed convergence, normal extraction
and exact zero readout remain explicit. -/
structure ArtinEulerSeedNormalSupply
    (A U : UniversalCompletedLFamily)
    (S : CompletedLValueReadout A)
    (T : CompletedLValueReadout U) where
  domain : Set ℂ
  domain_open : IsOpen domain
  domain_connected : IsPreconnected domain
  domain_right : ∀ z ∈ domain, (1 : ℝ) / 2 < z.re
  covers_right_strip : ∀ z : ℂ, (1 : ℝ) / 2 < z.re → z.re < 1 → z ∈ domain
  seed : Set ℂ
  seed_open : IsOpen seed
  seed_subset : seed ⊆ domain
  anchor : U.Object → ℂ
  anchor_mem : ∀ L, anchor L ∈ seed
  anchor_nonzero : ∀ L, T.value L (anchor L) ≠ 0
  target_analytic : ∀ L, AnalyticOnNhd ℂ (T.value L) domain
  length : U.Object → ℕ → ℕ
  index : ∀ (L : U.Object) (n : ℕ), Fin (length L n) → A.Object
  scalar : U.Object → ℕ → ℂ
  scalar_nonzero : ∀ L n, scalar L n ≠ 0
  product_analytic : ∀ L n,
    AnalyticOnNhd ℂ (artinProduct S (length L n) (index L n) (scalar L n)) domain
  seed_limit : ∀ L z, z ∈ seed →
    Tendsto (fun n => artinProduct S (length L n) (index L n) (scalar L n) z)
      atTop (𝓝 (T.value L z))
  normal_subsequence : ∀ L,
    ∃ (φ : ℕ → ℕ) (h : ℂ → ℂ), Tendsto φ atTop atTop ∧
      TendstoLocallyUniformlyOn
        (fun n => artinProduct S (length L (φ n)) (index L (φ n)) (scalar L (φ n)))
        h atTop domain
  source_nonzero_outside_strip : ∀ M z, z ∈ domain → 1 ≤ z.re →
    S.value M z ≠ 0

theorem ARTIN_RH_TO_RIGHT_HALF_OF_EULER_SEED_NORMAL_SUPPLY
    (A U : UniversalCompletedLFamily)
    (S : CompletedLValueReadout A) (T : CompletedLValueReadout U)
    (P : ArtinEulerSeedNormalSupply A U S T)
    (hA : UNIVERSAL_RH_PLUS A) : RightHalfZeroExclusion U := by
  intro L z hz hzright
  let G : ℕ → ℂ → ℂ := fun n =>
    artinProduct S (P.length L n) (P.index L n) (P.scalar L n)
  have hGnz : ∀ n w, w ∈ P.domain → G n w ≠ 0 := by
    intro n w hw
    have hright := P.domain_right w hw
    have hfac : ∀ i : Fin (P.length L n), S.value (P.index L n i) w ≠ 0 := by
      intro i
      by_cases hlt : w.re < 1
      · intro hzero
        have hmem := S.zero_of_value (P.index L n i) w
          (by linarith) hlt hzero
        have heq := hA (P.index L n i) w hmem
        linarith
      · exact P.source_nonzero_outside_strip (P.index L n i) w hw
          (le_of_not_gt hlt)
    exact mul_ne_zero (P.scalar_nonzero L n)
      (Finset.prod_ne_zero_iff.mpr (fun i _ => hfac i))
  obtain ⟨φ, h, hφ, hlim⟩ := P.normal_subsequence L
  have hfree := ZERO_FREE_TARGET_OF_EULER_SEED_NORMAL_SUBSEQUENCE
    P.domain P.seed P.domain_open P.domain_connected P.seed_open
    P.seed_subset (P.anchor L) (P.anchor_mem L) (T.value L) h G φ
    (P.target_analytic L) (P.anchor_nonzero L) (P.product_analytic L)
    hGnz hφ (P.seed_limit L) hlim
  exact hfree z (P.covers_right_strip z hzright (T.zero_in_strip L z hz).2)
    (T.value_of_zero L z hz)

theorem DEDEKIND_RH_TO_UNIVERSAL_RH_OF_EULER_SEED_NORMAL_SUPPLY
    (K : DedekindFamily) (A U : UniversalCompletedLFamily)
    (O : ArtinOrderRealization K A) (hStark : StarkOrderSupply K A O)
    (S : CompletedLValueReadout A) (T : CompletedLValueReadout U)
    (P : ArtinEulerSeedNormalSupply A U S T)
    (hF : ReflectedZeroFamily U) (hK : DEDEKIND_RH K) :
    UNIVERSAL_RH_PLUS U :=
  UNIVERSAL_RH_OF_RIGHT_HALF_AND_REFLECTION U
    (ARTIN_RH_TO_RIGHT_HALF_OF_EULER_SEED_NORMAL_SUPPLY A U S T P
      (DEDEKIND_RH_TO_ARTIN_RH_OF_STARK K A O hStark hK))
    hF

end MasterPackage.UniversalArtinEulerSeedNormality

#print axioms MasterPackage.UniversalArtinEulerSeedNormality.DIRICHLET_FINITE_FOURIER_CANCELLATION
#print axioms MasterPackage.UniversalArtinEulerSeedNormality.ZERO_FREE_TARGET_OF_EULER_SEED_NORMAL_SUBSEQUENCE
#print axioms MasterPackage.UniversalArtinEulerSeedNormality.DEDEKIND_RH_TO_UNIVERSAL_RH_OF_EULER_SEED_NORMAL_SUPPLY
