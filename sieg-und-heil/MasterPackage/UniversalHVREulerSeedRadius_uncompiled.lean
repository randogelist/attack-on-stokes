import MasterPackage.UniversalHVRExactRadius_uncompiled
import LanglandsAssembly.GrandRHLaguerreEnvelope
import LanglandsAssembly.GrandRHPoleRegularization
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

set_option autoImplicit false
noncomputable section

open Set Filter Metric
open scoped Topology

namespace MasterPackage.UniversalHVREulerSeedRadius

open LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton
open LanglandsAssembly.GrandRHAxiomTransport
open LanglandsAssembly.GrandRHCayleyGeometry
open LanglandsAssembly.GrandRHTaylorObstruction
open LanglandsAssembly.GrandRHPrimeTail
open LanglandsAssembly.GrandRHLaguerreEnvelope
open MasterPackage.UniversalHVRExactRadius

/-!
# Initial HVR radius and bounded-height enlargement

The fixed Cayley map is s(w)=3+5w/(1-w). Its leftmost real
part on the radius-r disk is (3-2r)/(1+r). In particular the
absolute Euler-product half-plane contains the open radius-2/3
disk. The existing exact HVR radius receiver transfers this
seed, using the literal prime-Taylor remainder and matching.

Nonvanishing on the boundary line Re(s)=1 gives a strict
datumwise enlargement by compactness. A supplied positive
zero-free margin at bounded height yields an explicit larger
radius. Neither enlargement proves a radius tending to one.
No new axiom or universal analytic nonvanishing is asserted.
-/

def leftEdge (r : ℝ) : ℝ := (3 - 2 * r) / (1 + r)

theorem leftEdge_strictAnti_of_nonneg
    (r R : ℝ) (hr : 0 ≤ r) (h : r < R) :
    leftEdge R < leftEdge r := by
  unfold leftEdge
  apply (div_lt_div_iff₀ (by linarith : 0 < 1 + R)
    (by linarith : 0 < 1 + r)).2
  nlinarith only [h]

theorem leftEdge_two_thirds : leftEdge (2 / 3) = 1 := by
  norm_num [leftEdge]

/-- The inverse chart is exact throughout the unit disk. -/
theorem inverse_primeCayley_on_disk (w : ℂ) (hw : ‖w‖ < 1) :
    inversePrimeCayley (primeCayley w) = w := by
  have hw1 : 1 - w ≠ 0 := by
    intro h
    have he : w = 1 := (sub_eq_zero.mp h).symm
    rw [he, norm_one] at hw
    exact (lt_irrefl (1 : ℝ)) hw
  have hnum : primeCayley w - 3 = 5 * w / (1 - w) := by
    unfold primeCayley
    ring
  have hden : primeCayley w + 2 = 5 / (1 - w) := by
    unfold primeCayley
    field_simp [hw1] <;> ring
  rw [inversePrimeCayley, hnum, hden]
  field_simp [hw1] <;> ring

/-- At fixed real part between 1/2 and 3, the smallest inverse
Cayley modulus occurs at height zero. -/
theorem inverse_norm_ge_real_distance
    (s : ℂ) (hs : (1 : ℝ) / 2 < s.re) (h3 : s.re ≤ 3) :
    (3 - s.re) / (s.re + 2) ≤ ‖inversePrimeCayley s‖ := by
  have hnum : 0 ≤ 3 - s.re := by linarith
  have hden : 0 < s.re + 2 := by linarith
  have hsq : (3 - s.re) ^ 2 ≤ (s.re + 2) ^ 2 :=
    pow_le_pow_left₀ hnum (by linarith) 2
  have ht := mul_le_mul_of_nonneg_right hsq (sq_nonneg s.im)
  have hN : Complex.normSq (s - 3) = (3 - s.re) ^ 2 + s.im ^ 2 := by
    norm_num [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] <;> ring
  have hD : Complex.normSq (s + 2) = (s.re + 2) ^ 2 + s.im ^ 2 := by
    norm_num [Complex.normSq_apply, Complex.add_re, Complex.add_im] <;> ring
  have hcross : (3 - s.re) ^ 2 * Complex.normSq (s + 2) ≤
      Complex.normSq (s - 3) * (s.re + 2) ^ 2 := by
    rw [hN, hD]
    nlinarith only [ht]
  have hDpos : 0 < Complex.normSq (s + 2) :=
    Complex.normSq_pos.mpr (inversePrimeCayley_denominator_ne s hs)
  have hn : ‖inversePrimeCayley s‖ ^ 2 =
      Complex.normSq (s - 3) / Complex.normSq (s + 2) := by
    rw [← Complex.normSq_eq_norm_sq, inversePrimeCayley, Complex.normSq_div]
  have hratio : ((3 - s.re) / (s.re + 2)) ^ 2 ≤
      ‖inversePrimeCayley s‖ ^ 2 := by
    rw [hn, div_pow]
    exact (div_le_div_iff₀ (pow_pos hden 2) hDpos).2 hcross
  exact (sq_le_sq₀ (div_nonneg hnum hden.le) (norm_nonneg _)).mp hratio

/-- Sharp lower real-part bound on a closed disk strictly inside
the unit disk. -/
theorem primeCayley_re_ge_leftEdge
    (w : ℂ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hw : ‖w‖ ≤ r) :
    leftEdge r ≤ (primeCayley w).re := by
  have hw1 := hw.trans_lt hr1
  let s := primeCayley w
  have hs : (1 : ℝ) / 2 < s.re :=
    AHVRPNTCayleyTaylorGrowth.primeCayley_right_of_half hw1
  have hi : inversePrimeCayley s = w :=
    inverse_primeCayley_on_disk w hw1
  change leftEdge r ≤ s.re
  unfold leftEdge
  apply (div_le_iff₀ (by linarith : 0 < 1 + r)).2
  by_cases h3 : s.re ≤ 3
  · have h := inverse_norm_ge_real_distance s hs h3
    rw [hi] at h
    have hm := (div_le_iff₀ (by linarith : 0 < s.re + 2)).mp (h.trans hw)
    nlinarith only [hm]
  · have hge : 3 ≤ s.re := le_of_lt (lt_of_not_ge h3)
    have hm := mul_le_mul_of_nonneg_right hge hr
    nlinarith only [hge, hm, hr]

/-- Open-disk form of the same sharp bound. -/
theorem primeCayley_re_gt_leftEdge
    (w : ℂ) (r : ℝ) (hr1 : r < 1) (hw : ‖w‖ < r) :
    leftEdge r < (primeCayley w).re :=
  (leftEdge_strictAnti_of_nonneg ‖w‖ r (norm_nonneg _) hw).trans_le
    (primeCayley_re_ge_leftEdge w ‖w‖ (norm_nonneg _)
      (hw.trans hr1) le_rfl)

/-- The Euler seed reaches the entire open disk of radius 2/3. -/
theorem primeCayley_euler_seed
    (w : ℂ) (hw : ‖w‖ < (2 / 3 : ℝ)) :
    1 < (primeCayley w).re := by
  simpa only [leftEdge_two_thirds] using
    primeCayley_re_gt_leftEdge w (2 / 3) (by norm_num) hw

theorem primeCayley_closed_euler_seed
    (w : ℂ) (hw : ‖w‖ ≤ (2 / 3 : ℝ)) :
    1 ≤ (primeCayley w).re := by
  simpa only [leftEdge_two_thirds] using
    primeCayley_re_ge_leftEdge w (2 / 3) (by norm_num) (by norm_num) hw

/-- The seed radius is optimal for containment in the Euler
half-plane alone, because the negative real endpoint attains
the boundary. -/
theorem primeCayley_negative_two_thirds :
    primeCayley (-(2 / 3 : ℂ)) = 1 := by
  norm_num [primeCayley] <;> ring

/-- A simple bounded-height estimate. This is deliberately not the
optimal circle-height bound 5*r/(1-r^2). -/
theorem primeCayley_im_le_height
    (w : ℂ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hw : ‖w‖ ≤ r) :
    |(primeCayley w).im| ≤ 5 * r / (1 - r) := by
  have htri := norm_le_norm_sub_add (1 : ℂ) w
  rw [norm_one] at htri
  have hden : 1 - r ≤ ‖1 - w‖ := by linarith
  have hpos : 0 < 1 - r := by linarith
  have hpos' : 0 < ‖1 - w‖ := hpos.trans_le hden
  have hdiff : primeCayley w - 3 = 5 * w / (1 - w) := by
    unfold primeCayley
    ring
  have him := Complex.abs_im_le_norm (primeCayley w - 3)
  have him' : |(primeCayley w).im| ≤ ‖primeCayley w - 3‖ := by
    simpa [Complex.sub_im] using him
  calc
    _ ≤ ‖primeCayley w - 3‖ := him'
    _ = 5 * ‖w‖ / ‖1 - w‖ := by
      rw [hdiff, norm_div, norm_mul]
      norm_num
    _ ≤ 5 * r / ‖1 - w‖ :=
      div_le_div_of_nonneg_right (by linarith) hpos'.le
    _ ≤ 5 * r / (1 - r) :=
      div_le_div_of_nonneg_left (by positivity) hpos hden

/-- If a disk is zero-free, the previously identified exact HVR
radius is at least that radius. -/
theorem HVR_RADIUS_GE_ZERO_FREE_DISK
    (F : ℂ → ℂ) (c : ℕ → ℕ → ℂ) (d : ℕ → ℂ) (R : ℝ)
    (hR : R ≤ 1) (hF : AnalyticOnNhd ℂ F (ball 0 1)) (h0 : F 0 ≠ 0)
    (D : ℝ) (hD : 0 ≤ D)
    (htail : ∀ k, ‖logarithmicTaylor F k - d k‖ ≤ D)
    (hm : ∀ k, Tendsto (fun n => c n k) atTop (𝓝 (d k)))
    (hfree : ∀ z ∈ ball (0 : ℂ) R, F z ≠ 0) :
    R ≤ hvrRadius c := by
  rw [HVR_RADIUS_EQ_CLIPPED_CAYLEY_ZERO_RADIUS F c d hF h0 D hD htail hm]
  apply le_csInf (clippedZeroRadii_nonempty F)
  intro x hx
  change x = 1 ∨ ∃ z : ℂ, z ∈ ball (0 : ℂ) 1 ∧ F z = 0 ∧ x = ‖z‖ at hx
  rcases hx with rfl | ⟨z, _, hzero, rfl⟩
  · exact hR
  · by_contra hn
    have hz : z ∈ ball (0 : ℂ) R := by
      rw [mem_ball, dist_zero_right]
      exact lt_of_not_ge hn
    exact hfree z hz hzero

/-- A generic entire-in-the-disk family readout from a genuine
pole-regularized Euler nonvanishing region. -/
theorem HVR_EULER_SEED_RADIUS_GE_TWO_THIRDS
    (L F : ℂ → ℂ) (c : ℕ → ℕ → ℂ) (d : ℕ → ℂ)
    (hF : AnalyticOnNhd ℂ F (ball 0 1))
    (hread : ∀ w ∈ ball (0 : ℂ) 1, F w = L (primeCayley w))
    (hL : ∀ s : ℂ, 1 < s.re → L s ≠ 0)
    (D : ℝ) (hD : 0 ≤ D)
    (htail : ∀ k, ‖logarithmicTaylor F k - d k‖ ≤ D)
    (hm : ∀ k, Tendsto (fun n => c n k) atTop (𝓝 (d k))) :
    (2 / 3 : ℝ) ≤ hvrRadius c := by
  have hfree : ∀ z ∈ ball (0 : ℂ) (2 / 3 : ℝ), F z ≠ 0 := by
    intro z hz
    have hz' : ‖z‖ < (2 / 3 : ℝ) := by
      simpa only [mem_ball, dist_zero_right] using hz
    rw [hread z (ball_subset_ball (by norm_num : (2 / 3 : ℝ) ≤ 1) hz)]
    exact hL _ (primeCayley_euler_seed z hz')
  exact HVR_RADIUS_GE_ZERO_FREE_DISK F c d (2 / 3)
    (by norm_num) hF (hfree 0 (mem_ball_self (by norm_num)))
    D hD htail hm hfree

/-- The existing finite Laguerre-tail theorem supplies the arithmetic
remainder in the registered Euler seed receiver. -/
theorem REGISTERED_HVR_EULER_SEED_RADIUS
    (A : AutomorphicData) (a : A.Datum)
    (I : PrimeLaguerreIdentity A) (P : AbsolutePrimeMomentSummability A)
    (hF : AnalyticOnNhd ℂ (cayleyRegularized A a) (ball 0 1))
    (hL : ∀ s : ℂ, 1 < s.re → regularizedL A a s ≠ 0)
    (c : ℕ → ℕ → ℂ)
    (hm : ∀ k, Tendsto (fun n => c n k) atTop (𝓝 (finitePrimeLaguerre A a k))) :
    (2 / 3 : ℝ) ≤ hvrRadius c := by
  obtain ⟨D, hD, htail⟩ := boundedDifference_of_exponentialTail A
    (exponentialTail_of_primeIdentity_and_absoluteMoment A I P) a
  exact HVR_EULER_SEED_RADIUS_GE_TWO_THIRDS (regularizedL A a)
    (cayleyRegularized A a) c (finitePrimeLaguerre A a)
    hF (fun w _ => rfl) hL D hD
    (fun k => by simpa only [logarithmicTaylor_eq_registered] using htail k)
    hm

/-- A zero-free closed disk compactly contained in the analytic
domain has a strictly larger zero-free open disk. -/
theorem ZERO_FREE_CLOSED_DISK_EXTENDS
    (F : ℂ → ℂ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (hF : AnalyticOnNhd ℂ F (ball 0 1))
    (hfree : ∀ z ∈ closedBall (0 : ℂ) r, F z ≠ 0) :
    ∃ R : ℝ, r < R ∧ R < 1 ∧ ∀ z ∈ ball (0 : ℂ) R, F z ≠ 0 := by
  let V : Set ℂ := {z | z ∈ ball (0 : ℂ) 1 ∧ F z ≠ 0}
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    change z ∈ ball (0 : ℂ) 1 ∧ F z ≠ 0 at hz
    change ∀ᶠ w in 𝓝 z, w ∈ V
    have hn := (hF z hz.1).continuousAt.eventually_ne hz.2
    filter_upwards [isOpen_ball.mem_nhds hz.1, hn] with w hw hne
    exact ⟨hw, hne⟩
  have hK : closedBall (0 : ℂ) r ⊆ V := by
    intro z hz
    exact ⟨closedBall_subset_ball hr1 hz, hfree z hz⟩
  obtain ⟨ε, hε, hsub⟩ :=
    (isCompact_closedBall (0 : ℂ) r).exists_thickening_subset_open hV hK
  rw [thickening_closedBall hε hr] at hsub
  let R : ℝ := min ((r + 1) / 2) (r + ε / 2)
  have hR : r < R := by
    dsimp [R]
    exact lt_min (by linarith) (by linarith)
  have hR1 : R < 1 := by
    dsimp [R]
    exact (min_le_left _ _).trans_lt (by linarith)
  refine ⟨R, hR, hR1, ?_⟩
  intro z hz
  have hle : R ≤ ε + r := by
    dsimp [R]
    exact (min_le_right _ _).trans (by linarith)
  have hz' : z ∈ V := hsub (ball_subset_ball hle hz)
  exact hz'.2

/-- If the actual pole-regularized function is nonzero also on
Re(s)=1, the HVR seed is strictly enlarged, datumwise. -/
theorem HVR_RADIUS_GT_TWO_THIRDS_OF_CLOSED_EULER_REGION
    (L F : ℂ → ℂ) (c : ℕ → ℕ → ℂ) (d : ℕ → ℂ)
    (hF : AnalyticOnNhd ℂ F (ball 0 1))
    (hread : ∀ w ∈ ball (0 : ℂ) 1, F w = L (primeCayley w))
    (hL : ∀ s : ℂ, 1 ≤ s.re → L s ≠ 0)
    (D : ℝ) (hD : 0 ≤ D)
    (htail : ∀ k, ‖logarithmicTaylor F k - d k‖ ≤ D)
    (hm : ∀ k, Tendsto (fun n => c n k) atTop (𝓝 (d k))) :
    (2 / 3 : ℝ) < hvrRadius c := by
  have hfree : ∀ z ∈ closedBall (0 : ℂ) (2 / 3 : ℝ), F z ≠ 0 := by
    intro z hz
    have hz' : ‖z‖ ≤ (2 / 3 : ℝ) := by
      simpa only [mem_closedBall, dist_zero_right] using hz
    rw [hread z (closedBall_subset_ball (by norm_num : (2 / 3 : ℝ) < 1) hz)]
    exact hL _ (primeCayley_closed_euler_seed z hz')
  obtain ⟨R, hR, hR1, hRfree⟩ :=
    ZERO_FREE_CLOSED_DISK_EXTENDS F (2 / 3) (by norm_num) (by norm_num) hF hfree
  exact hR.trans_le (HVR_RADIUS_GE_ZERO_FREE_DISK F c d R
    hR1.le hF (hfree 0 (mem_closedBall_self (by norm_num)))
    D hD htail hm hRfree)

/-- Explicit next radius from a positive margin delta at bounded
height. The cap 3/4 lets the simple height bound use T=15. -/
def marginRadius (δ : ℝ) : ℝ := min (3 / 4) ((2 + δ) / (3 - δ))

theorem marginRadius_gt_seed (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (2 / 3 : ℝ) < marginRadius δ := by
  unfold marginRadius
  apply lt_min (by norm_num)
  apply (lt_div_iff₀ (by linarith : 0 < 3 - δ)).2
  linarith

theorem primeCayley_margin_readout
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (w : ℂ) (hw : ‖w‖ < marginRadius δ) :
    1 - δ < (primeCayley w).re ∧ |(primeCayley w).im| ≤ 15 := by
  let r := marginRadius δ
  have hr0 : 0 < r := (by norm_num : (0 : ℝ) < 2 / 3).trans
    (marginRadius_gt_seed δ hδ hδ1)
  have hr3 : r ≤ (3 / 4 : ℝ) := min_le_left _ _
  have hr1 : r < 1 := hr3.trans_lt (by norm_num)
  have hrδ : r ≤ (2 + δ) / (3 - δ) := min_le_right _ _
  have hm := (le_div_iff₀ (by linarith : 0 < 3 - δ)).mp hrδ
  have hedge : 1 - δ ≤ leftEdge r := by
    unfold leftEdge
    apply (le_div_iff₀ (by linarith : 0 < 1 + r)).2
    nlinarith only [hm]
  refine ⟨hedge.trans_lt (primeCayley_re_gt_leftEdge w r hr1 hw), ?_⟩
  have hh := primeCayley_im_le_height w (3 / 4) (by norm_num)
    (by norm_num) (hw.le.trans hr3)
  exact hh.trans (by norm_num)

theorem HVR_RADIUS_GE_EXPLICIT_MARGIN
    (L F : ℂ → ℂ) (c : ℕ → ℕ → ℂ) (d : ℕ → ℂ)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hF : AnalyticOnNhd ℂ F (ball 0 1))
    (hread : ∀ w ∈ ball (0 : ℂ) 1, F w = L (primeCayley w))
    (hL : ∀ s : ℂ, 1 - δ < s.re → |s.im| ≤ 15 → L s ≠ 0)
    (D : ℝ) (hD : 0 ≤ D)
    (htail : ∀ k, ‖logarithmicTaylor F k - d k‖ ≤ D)
    (hm : ∀ k, Tendsto (fun n => c n k) atTop (𝓝 (d k))) :
    marginRadius δ ≤ hvrRadius c := by
  have hr0 : 0 < marginRadius δ := (by norm_num : (0 : ℝ) < 2 / 3).trans
    (marginRadius_gt_seed δ hδ hδ1)
  have hr1 : marginRadius δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hfree : ∀ w ∈ ball (0 : ℂ) (marginRadius δ), F w ≠ 0 := by
    intro w hw
    have hw' : ‖w‖ < marginRadius δ := by
      simpa only [mem_ball, dist_zero_right] using hw
    obtain ⟨hleft, hheight⟩ := primeCayley_margin_readout δ hδ hδ1 w hw'
    rw [hread w (ball_subset_ball hr1 hw)]
    exact hL _ hleft hheight
  exact HVR_RADIUS_GE_ZERO_FREE_DISK F c d (marginRadius δ) hr1
    hF (hfree 0 (mem_ball_self hr0)) D hD htail hm hfree

/-- Use the genuine holomorphic continuation, not a literal product
evaluated at a removed pole. The Euler-region nonvanishing readout is
a separate premise because the existing continuation contract only
stores center-germ and open-strip agreement. -/
theorem REGISTERED_HVR_POLE_AWARE_EULER_SEED
    (A : AutomorphicData) (a : A.Datum)
    (I : PrimeLaguerreIdentity A) (P : AbsolutePrimeMomentSummability A)
    (F : GrandRHPoleRegularization.CayleyHolomorphicContinuation A)
    (hEuler : ∀ w : ℂ, ‖w‖ < 1 → 1 < (primeCayley w).re →
      F.regularized a w ≠ 0)
    (c : ℕ → ℕ → ℂ)
    (hm : ∀ k, Tendsto (fun n => c n k) atTop (𝓝 (finitePrimeLaguerre A a k))) :
    (2 / 3 : ℝ) ≤ hvrRadius c := by
  obtain ⟨D, hD, htail⟩ := boundedDifference_of_exponentialTail A
    (exponentialTail_of_primeIdentity_and_absoluteMoment A I P) a
  apply HVR_RADIUS_GE_ZERO_FREE_DISK (F.regularized a) c
    (finitePrimeLaguerre A a) (2 / 3) (by norm_num)
    (F.analytic a) (F.centerNonzero a) D hD ?_ hm
  · intro k
    rw [GrandRHPoleRegularization.continuation_taylor_eq A F a k]
    exact htail k
  · intro w hw
    have hw' : ‖w‖ < (2 / 3 : ℝ) := by
      simpa only [mem_ball, dist_zero_right] using hw
    exact hEuler w (hw'.trans (by norm_num)) (primeCayley_euler_seed w hw')

/-- The nonvanishing premise includes the filled-in value at the
possible removed pole on the Euler boundary. -/
theorem REGISTERED_HVR_POLE_AWARE_STRICT_SEED
    (A : AutomorphicData) (a : A.Datum)
    (I : PrimeLaguerreIdentity A) (P : AbsolutePrimeMomentSummability A)
    (F : GrandRHPoleRegularization.CayleyHolomorphicContinuation A)
    (hEuler : ∀ w : ℂ, ‖w‖ < 1 → 1 ≤ (primeCayley w).re →
      F.regularized a w ≠ 0)
    (c : ℕ → ℕ → ℂ)
    (hm : ∀ k, Tendsto (fun n => c n k) atTop (𝓝 (finitePrimeLaguerre A a k))) :
    (2 / 3 : ℝ) < hvrRadius c := by
  have hfree : ∀ w ∈ closedBall (0 : ℂ) (2 / 3 : ℝ),
      F.regularized a w ≠ 0 := by
    intro w hw
    have hw' : ‖w‖ ≤ (2 / 3 : ℝ) := by
      simpa only [mem_closedBall, dist_zero_right] using hw
    exact hEuler w (hw'.trans_lt (by norm_num))
      (primeCayley_closed_euler_seed w hw')
  obtain ⟨R, hR, hR1, hRfree⟩ :=
    ZERO_FREE_CLOSED_DISK_EXTENDS (F.regularized a) (2 / 3)
      (by norm_num) (by norm_num) (F.analytic a) hfree
  obtain ⟨D, hD, htail⟩ := boundedDifference_of_exponentialTail A
    (exponentialTail_of_primeIdentity_and_absoluteMoment A I P) a
  apply hR.trans_le
  apply HVR_RADIUS_GE_ZERO_FREE_DISK (F.regularized a) c
    (finitePrimeLaguerre A a) R hR1.le (F.analytic a)
    (F.centerNonzero a) D hD ?_ hm hRfree
  intro k
  rw [GrandRHPoleRegularization.continuation_taylor_eq A F a k]
  exact htail k

end MasterPackage.UniversalHVREulerSeedRadius

#print axioms MasterPackage.UniversalHVREulerSeedRadius.primeCayley_euler_seed
#print axioms MasterPackage.UniversalHVREulerSeedRadius.REGISTERED_HVR_EULER_SEED_RADIUS
#print axioms MasterPackage.UniversalHVREulerSeedRadius.HVR_RADIUS_GT_TWO_THIRDS_OF_CLOSED_EULER_REGION
#print axioms MasterPackage.UniversalHVREulerSeedRadius.HVR_RADIUS_GE_EXPLICIT_MARGIN
#print axioms MasterPackage.UniversalHVREulerSeedRadius.REGISTERED_HVR_POLE_AWARE_EULER_SEED
#print axioms MasterPackage.UniversalHVREulerSeedRadius.REGISTERED_HVR_POLE_AWARE_STRICT_SEED
