import MasterPackage.UniversalCayleyArtinOrderBridge
import MasterPackage.UniversalCayleyApproximateTransport
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.IsolatedZeros

set_option autoImplicit false
noncomputable section

open Filter Set Metric
open scoped BigOperators Topology

namespace MasterPackage.UniversalArtinAnalyticApproximation

open LanglandsAssembly
open MasterPackage.UniversalCayleyArtinOrderBridge
open MasterPackage.UniversalCayleyApproximateTransport

/-!
# Local analytic Artin approximation and universal zero transfer

The disk persistence proof uses the native maximum-modulus principle for
the reciprocal of a holomorphic zero-free approximant. Isolated zeros
supply a positive boundary margin. No Hurwitz theorem is assumed.

Actual completed-L evaluations, the Stark order supply, and approximation
by normalized finite products of actual Artin functions remain visible
inputs. The approximation is on off-critical disks, not merely in a
half-plane of absolute Euler-product convergence.
-/

/-- A holomorphic approximant sufficiently close to a function with a zero
at the disk center and a positive boundary margin must have a zero in
the closed disk. -/
theorem ZERO_PERSISTS_UNDER_DISK_APPROXIMATION
    (f g : ℂ → ℂ) (c : ℂ) (r δ : ℝ)
    (hr : 0 < r) (hδ : 0 < δ)
    (hf0 : f c = 0)
    (hg : AnalyticOnNhd ℂ g (closedBall c r))
    (hboundary : ∀ z ∈ sphere c r, 2 * δ ≤ ‖f z‖)
    (hclose : ∀ z ∈ closedBall c r, ‖f z - g z‖ < δ) :
    ∃ z ∈ closedBall c r, g z = 0 := by
  by_contra hn
  have hgnz : ∀ z ∈ closedBall c r, g z ≠ 0 :=
    fun z hz hzero => hn ⟨z, hz, hzero⟩
  have hinv : AnalyticOnNhd ℂ (fun z => (g z)⁻¹)
      (closedBall c r) := hg.inv hgnz
  have hcenter : c ∈ closedBall c r := mem_closedBall_self hr.le
  have hmax : ‖(g c)⁻¹‖ ≤ δ⁻¹ := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (U := closedBall c r) (f := fun z => (g z)⁻¹)
      isBounded_closedBall ?_ ?_ ?_
    · apply DifferentiableOn.diffContOnCl
      rw [closure_closedBall]
      exact hinv.differentiableOn
    · rw [frontier_closedBall']
      intro z hz
      have htri := norm_sub_norm_le (f z) (g z)
      have hlarge := hboundary z hz
      have hsmall := hclose z (sphere_subset_closedBall hz)
      have hnorm : δ ≤ ‖g z‖ := by linarith
      rw [norm_inv]
      simpa only [one_div] using one_div_le_one_div_of_le hδ hnorm
    · rw [closure_closedBall]
      exact hcenter
  have hsmall : ‖g c‖ < δ := by
    simpa [hf0] using hclose c hcenter
  have hpos : 0 < ‖g c‖ := norm_pos_iff.mpr (hgnz c hcenter)
  have hlt : δ⁻¹ < (‖g c‖)⁻¹ := by
    simpa only [one_div] using one_div_lt_one_div_of_lt hpos hsmall
  rw [norm_inv] at hmax
  exact (not_lt_of_ge hmax) hlt

/-- A nonzero analytic germ inside an open domain admits a small closed
disk with positive modulus on its boundary. -/
theorem ISOLATED_ZERO_HAS_BOUNDARY_MARGIN
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f Ω) (c : ℂ) (hc : c ∈ Ω)
    (hgerm : ¬ (∀ᶠ z in 𝓝 c, f z = 0)) :
    ∃ r : ℝ, 0 < r ∧ closedBall c r ⊆ Ω ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ sphere c r, 2 * δ ≤ ‖f z‖ := by
  have hp := (hf c hc).eventually_eq_zero_or_eventually_ne_zero.resolve_left hgerm
  rw [eventually_nhdsWithin_iff] at hp
  have hp' : ∀ᶠ z in 𝓝 c, z ≠ c → f z ≠ 0 := by
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hp
  have hinside : ∀ᶠ z in 𝓝 c, z ∈ Ω := hΩ.mem_nhds hc
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.mp
    (hinside.and hp')
  let r : ℝ := R / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have hsub : closedBall c r ⊆ Ω := by
    intro z hz
    exact (hball z ((mem_closedBall.mp hz).trans_lt hrR)).1
  have hbnz : ∀ z ∈ sphere c r, f z ≠ 0 := by
    intro z hz
    have hdist : dist z c = r := mem_sphere.mp hz
    exact (hball z (hdist.trans_lt hrR)).2
      (ne_of_mem_sphere hz hr.ne.symm)
  have hcont : ContinuousOn (fun z => ‖f z‖) (sphere c r) :=
    (hf.differentiableOn.continuousOn.mono
      (sphere_subset_closedBall.trans hsub)).norm
  have hs : (sphere c r).Nonempty :=
    NormedSpace.sphere_nonempty.mpr hr.le
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere c r).exists_isMinOn hs hcont
  have hwpos : 0 < ‖f w‖ := norm_pos_iff.mpr (hbnz w hw)
  refine ⟨r, hr, hsub, ‖f w‖ / 2, by linarith, ?_⟩
  intro z hz
  have hle : ‖f w‖ ≤ ‖f z‖ := hmin hz
  linarith

/-- A nonzero anchor on a preconnected analytic domain rules out the
identically-zero germ. This supplies the germ input independently of RH. -/
theorem NONZERO_GERM_OF_ANALYTIC_ANCHOR
    (Ω : Set ℂ) (hconn : IsPreconnected Ω)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f Ω)
    (c a : ℂ) (hc : c ∈ Ω) (ha : a ∈ Ω) (han : f a ≠ 0) :
    ¬ (∀ᶠ z in 𝓝 c, f z = 0) := by
  intro hz
  have he : f =ᶠ[𝓝 c] (0 : ℂ → ℂ) := by
    simpa only [Pi.zero_apply] using hz
  have hall := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hconn hc he
  exact han (by simpa only [Pi.zero_apply] using hall ha)

/-- Both components of the open critical strip away from the critical line. -/
def offCriticalStrip : Set ℂ :=
  {z | 0 < z.re ∧ z.re < 1 ∧ z.re ≠ (1 : ℝ) / 2}

theorem isOpen_offCriticalStrip : IsOpen offCriticalStrip := by
  have h₁ : IsOpen {z : ℂ | 0 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h₂ : IsOpen {z : ℂ | z.re < 1} :=
    isOpen_lt Complex.continuous_re continuous_const
  have h₃ : IsOpen {z : ℂ | z.re ≠ (1 : ℝ) / 2} :=
    (isClosed_eq Complex.continuous_re
      (continuous_const : Continuous (fun _ : ℂ => (1 : ℝ) / 2))).isOpen_compl
  exact h₁.inter (h₂.inter h₃)

/-- A readout of the actual completed functions and their exact strip zeros.
For a meromorphic source, evaluations in an approximating holomorphic
product must be identified on its disk by the arithmetic provider. -/
structure CompletedLValueReadout (U : UniversalCompletedLFamily) where
  value : U.Object → ℂ → ℂ
  zero_in_strip : ∀ L z, U.nontrivialZero L z → 0 < z.re ∧ z.re < 1
  zero_of_value : ∀ L z, 0 < z.re → z.re < 1 →
    value L z = 0 → U.nontrivialZero L z
  value_of_zero : ∀ L z, U.nontrivialZero L z → value L z = 0

/-- Only constant nonzero normalizations and finite products are used. -/
def artinProduct {A : UniversalCompletedLFamily}
    (S : CompletedLValueReadout A)
    (k : ℕ) (idx : Fin k → A.Object) (a : ℂ) (z : ℂ) : ℂ :=
  a * ∏ i : Fin k, S.value (idx i) z

/-- The arithmetic approximation supply. The target has a genuine nonzero
germ, and each required closed disk admits a holomorphic finite Artin
product as close as requested. This is not established by the module. -/
structure ArtinProductApproximation
    (A U : UniversalCompletedLFamily)
    (S : CompletedLValueReadout A)
    (T : CompletedLValueReadout U) : Prop where
  target_analytic : ∀ L, AnalyticOnNhd ℂ (T.value L) offCriticalStrip
  target_germ : ∀ L z, U.nontrivialZero L z → z ∈ offCriticalStrip →
    ¬ (∀ᶠ w in 𝓝 z, T.value L w = 0)
  approximates : ∀ (L : U.Object) (c : ℂ) (r : ℝ),
    0 < r → closedBall c r ⊆ offCriticalStrip →
    ∀ ε : ℝ, 0 < ε →
      ∃ (k : ℕ) (idx : Fin k → A.Object) (a : ℂ),
        a ≠ 0 ∧
        AnalyticOnNhd ℂ (artinProduct S k idx a) (closedBall c r) ∧
        ∀ w ∈ closedBall c r,
          ‖T.value L w - artinProduct S k idx a w‖ < ε

/-- A hypothetical universal off-line zero forces a genuine source off-line
zero by the native disk argument. -/
theorem ARTIN_OFF_LINE_ZERO_OF_LOCAL_APPROXIMATION
    (A U : UniversalCompletedLFamily)
    (S : CompletedLValueReadout A) (T : CompletedLValueReadout U)
    (P : ArtinProductApproximation A U S T)
    (L : U.Object) (z : ℂ) (hz : U.nontrivialZero L z)
    (hOff : z.re ≠ (1 : ℝ) / 2) :
    ∃ (M : A.Object) (w : ℂ),
      A.nontrivialZero M w ∧ w.re ≠ (1 : ℝ) / 2 := by
  obtain ⟨hleft, hright⟩ := T.zero_in_strip L z hz
  have hzΩ : z ∈ offCriticalStrip := ⟨hleft, hright, hOff⟩
  obtain ⟨r, hr, hsub, δ, hδ, hmargin⟩ :=
    ISOLATED_ZERO_HAS_BOUNDARY_MARGIN offCriticalStrip
      isOpen_offCriticalStrip (T.value L) (P.target_analytic L)
      z hzΩ (P.target_germ L z hz hzΩ)
  obtain ⟨k, idx, a, ha, han, hclose⟩ :=
    P.approximates L z r hr hsub δ hδ
  obtain ⟨w, hw, hzero⟩ :=
    ZERO_PERSISTS_UNDER_DISK_APPROXIMATION (T.value L)
      (artinProduct S k idx a) z r δ hr hδ (T.value_of_zero L z hz)
      han hmargin hclose
  have hwΩ : w ∈ offCriticalStrip := hsub hw
  change 0 < w.re ∧ w.re < 1 ∧ w.re ≠ (1 : ℝ) / 2 at hwΩ
  by_contra hn
  have hfac : ∀ i : Fin k, S.value (idx i) w ≠ 0 := by
    intro i hi
    exact hn ⟨idx i, w,
      S.zero_of_value (idx i) w hwΩ.1 hwΩ.2.1 hi, hwΩ.2.2⟩
  have hprod : (∏ i : Fin k, S.value (idx i) w) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hfac i)
  exact (mul_ne_zero ha hprod) hzero

/-- Exact conditional Artin-to-universal RH transfer, independent of the
other master sectors and the inconsistent global interpolation premise. -/
theorem ARTIN_RH_TO_UNIVERSAL_RH_OF_LOCAL_APPROXIMATION
    (A U : UniversalCompletedLFamily)
    (S : CompletedLValueReadout A) (T : CompletedLValueReadout U)
    (P : ArtinProductApproximation A U S T)
    (hA : UNIVERSAL_RH_PLUS A) : UNIVERSAL_RH_PLUS U := by
  intro L z hz
  by_contra hOff
  obtain ⟨M, w, hw, hwOff⟩ :=
    ARTIN_OFF_LINE_ZERO_OF_LOCAL_APPROXIMATION A U S T P L z hz hOff
  exact hwOff (hA M w hw)

/-- Combine the classical Artin-order receiving bridge with the analytic
approximation receiving theorem. Both actual supplies remain explicit. -/
theorem DEDEKIND_RH_TO_UNIVERSAL_RH_OF_STARK_AND_LOCAL_APPROXIMATION
    (K : DedekindFamily) (A U : UniversalCompletedLFamily)
    (O : ArtinOrderRealization K A) (hStark : StarkOrderSupply K A O)
    (S : CompletedLValueReadout A) (T : CompletedLValueReadout U)
    (P : ArtinProductApproximation A U S T)
    (hK : DEDEKIND_RH K) : UNIVERSAL_RH_PLUS U :=
  ARTIN_RH_TO_UNIVERSAL_RH_OF_LOCAL_APPROXIMATION A U S T P
    (DEDEKIND_RH_TO_ARTIN_RH_OF_STARK K A O hStark hK)

end MasterPackage.UniversalArtinAnalyticApproximation

#print axioms MasterPackage.UniversalArtinAnalyticApproximation.ZERO_PERSISTS_UNDER_DISK_APPROXIMATION
#print axioms MasterPackage.UniversalArtinAnalyticApproximation.ISOLATED_ZERO_HAS_BOUNDARY_MARGIN
#print axioms MasterPackage.UniversalArtinAnalyticApproximation.ARTIN_RH_TO_UNIVERSAL_RH_OF_LOCAL_APPROXIMATION
#print axioms MasterPackage.UniversalArtinAnalyticApproximation.DEDEKIND_RH_TO_UNIVERSAL_RH_OF_STARK_AND_LOCAL_APPROXIMATION
