import LanglandsAssembly.PLSIAxiomaticMaster
import LanglandsAssembly.DirichletDedekindGrandRHChain

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory
open scoped Topology CompactlySupported BigOperators

namespace LanglandsAssembly.AHVRPNTSharpCutoff

/-!
Literal sharp-cutoff input, recovered from AHVRPNT@03d04eadf1a3f54943ee2020a54492f552deaab7.
The historical source's right-half-plane nonvanishing proof is NOT imported.
The normalization and the finite prime and zero statistics are copied here;
the premise-free reconstruction is the user's standing hypothesis, not an
unconditional theorem of the historical package.
-/

def entireRiemannXi (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta₀ s + (1 / 2 : ℂ)

def completion {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ := by
  classical
  exact if χ = 1 then entireRiemannXi s
    else (q : ℂ) ^ (s / 2) * DirichletCharacter.completedLFunction χ s

theorem entireRiemannXi_differentiable : Differentiable ℂ entireRiemannXi := by
  unfold entireRiemannXi
  have hpoly : Differentiable ℂ (fun s : ℂ => (1 / 2 : ℂ) * s * (s - 1)) :=
    ((differentiable_const _).mul differentiable_id).mul
      (differentiable_id.sub (differentiable_const _))
  exact (hpoly.mul differentiable_completedZeta₀).add (differentiable_const _)

theorem completion_differentiable {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : Differentiable ℂ (completion χ) := by
  classical
  by_cases hχ : χ = 1
  · have hbranch : completion χ = entireRiemannXi := by
      funext s
      simp only [completion, if_pos hχ]
    rw [hbranch]
    exact entireRiemannXi_differentiable
  · have hbranch : completion χ =
        fun s : ℂ => (q : ℂ) ^ (s / 2) * DirichletCharacter.completedLFunction χ s := by
      funext s
      simp only [completion, if_neg hχ]
    have hpow : Differentiable ℂ (fun z : ℂ => (q : ℂ) ^ (z / 2)) :=
      (differentiable_id.div_const (2 : ℂ)).const_cpow
        (.inl (NeZero.ne (q : ℂ)))
    rw [hbranch]
    exact hpow.mul (DirichletCharacter.differentiable_completedLFunction hχ)

def width (X : ℕ) : ℝ := (Real.sqrt (Real.log (X : ℝ)))⁻¹

def point (b t : ℝ) : ℂ := ⟨1 / 2 + b, t⟩

def responsePoint (X : ℕ) (t : ℝ) : ℂ := point (width X) t

def criticalPoint (t : ℝ) : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I

def twistCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)

def primeSum {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (X + 1), LSeries.term (twistCoeff χ) s n

def correctedPrimeSum {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (s : ℂ) : ℂ :=
  primeSum χ X s -
    (if q = 1 then (∫ u in (1 : ℝ)..(X : ℝ), (u : ℂ) ^ (-s)) else 0)

def completionCorrection {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ := by
  classical
  let parity : ℂ := if χ.Even then 0 else 1
  exact (if q = 1 then s⁻¹ else 0) +
    (Real.log ((q : ℝ) / Real.pi) : ℂ) / 2 +
    Complex.digamma ((s + parity) / 2) / 2

def approxResponse {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (t : ℝ) : ℝ :=
  (completionCorrection χ (responsePoint X t) -
    correctedPrimeSum χ X (responsePoint X t)).re

def weightedStatistic (r : ℝ → ℝ) (f : TestFunction) : ℝ :=
  Real.pi⁻¹ * ∫ t : ℝ, f t * r t

def primeStatistic {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X : ℕ) (f : TestFunction) : ℝ :=
  weightedStatistic (approxResponse χ X) f

def multiplicity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) : ℕ :=
  analyticOrderNatAt (completion χ) (criticalPoint t)

def zeroStatistic {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (f : TestFunction) : ℝ :=
  ∑' t : ℝ, (multiplicity χ t : ℝ) * f t

def SharpReconstruction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ f : TestFunction, Tendsto (fun X : ℕ => primeStatistic χ X f)
    atTop (𝓝 (zeroStatistic χ f))

/-- The frozen, premise-free, actual-character reconstruction hypothesis. -/
def AHVRPNT_UNCONDITIONAL : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → SharpReconstruction χ

/-- User-admitted standing AHVRPNT endpoint, not the historical theorem's
verified type. The original historical theorem has an explicit AHVR premise. -/
axiom ahvrpntUnconditional : AHVRPNT_UNCONDITIONAL

/-- Real sharp arithmetic response at a fixed abscissa. -/
def fixedResponse {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X : ℕ) (b t : ℝ) : ℝ :=
  (completionCorrection χ (point b t) - correctedPrimeSum χ X (point b t)).re

theorem moving_response_eq_fixed {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X : ℕ) (t : ℝ) : approxResponse χ X t = fixedResponse χ X (width X) t := rfl

def boundarySum {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (t : ℝ) : ℝ :=
  (correctedPrimeSum χ X (criticalPoint t)).re

def localL1 (r : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in Set.Icc (-T) T, |r t|

def LocalL1Bound {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 ≤ C ∧
    ∀ X : ℕ, localL1 (approxResponse χ X) T ≤ C

/-- Exact cutoff duality provider. Use multiplication by a compact cutoff
equal to one on [-T,T] to construct the continuous linear maps. The norm
domination follows by continuous approximation to the sign of the response.
These two actual-function matching facts remain explicit obligations. -/
structure LocalDualityProvider {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T : ℝ) where
  test : BoundedContinuousFunction ℝ ℝ → TestFunction
  functional : ℕ → BoundedContinuousFunction ℝ ℝ →L[ℝ] ℝ
  evaluate : ∀ (X : ℕ) (g : BoundedContinuousFunction ℝ ℝ),
    functional X g = primeStatistic χ X (test g)
  norm_control : ∀ X : ℕ,
    localL1 (approxResponse χ X) T ≤ Real.pi * ‖functional X‖

/-- This receiving theorem uses the actual Banach-Steinhaus theorem,
not an axiom asserting uniform boundedness of the arithmetic sequence. -/
theorem AHVRPNT_TO_LOCAL_L1_BOUNDEDNESS {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q)
    (h : SharpReconstruction χ)
    (P : ∀ T : ℝ, 0 < T → LocalDualityProvider χ T) :
    LocalL1Bound χ := by
  intro T hT
  let D := P T hT
  have hb : ∀ g : BoundedContinuousFunction ℝ ℝ, ∃ C : ℝ,
      ∀ X : ℕ, ‖D.functional X g‖ ≤ C := by
    intro g
    have ht : Tendsto (fun X : ℕ => D.functional X g) atTop
        (𝓝 (zeroStatistic χ (D.test g))) := by
      simpa only [D.evaluate] using h (D.test g)
    obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).mp
      (Metric.isBounded_range_of_tendsto _ ht)
    exact ⟨C, fun X => hC _ ⟨X, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := D.functional) hb
  refine ⟨Real.pi * max C 0,
    mul_nonneg Real.pi_pos.le (le_max_right C 0), ?_⟩
  intro X
  exact (D.norm_control X).trans
    (mul_le_mul_of_nonneg_left ((hC X).trans (le_max_left C 0)) Real.pi_pos.le)

def scaledBoundaryNorm {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T ε : ℝ) (X : ℕ) : ℝ :=
  localL1 (boundarySum χ X) T / Real.rpow ((X + 1 : ℕ) : ℝ) ε

def SubpolynomialCancellation {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, scaledBoundaryNorm χ T ε X ≤ C

/-- The concrete scalar Abel inequality for the original moving width.
The external analytic proof uses the exact partial summation identity,
bounded completion corrections, the fractional-cutoff remainder, and
a_X/(ε-a_X) <= 1/3 eventually. A,D,N may depend on χ,T,ε.
This is a numerical estimate on defined arithmetic norms, not GRH. -/
structure MovingAbelControl {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop where
  estimate : ∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧
      ∀ X : ℕ, N ≤ X → ∀ M : ℝ, 0 ≤ M →
        (∀ m : ℕ, m ≤ X → scaledBoundaryNorm χ T ε m ≤ M) →
          scaledBoundaryNorm χ T ε X ≤
            A * localL1 (approxResponse χ X) T + D + M / 3

/-- Running-record contraction, proved by strong induction. The current
index is allowed in the prefix envelope; no circular bound is assumed. -/
theorem CONTRACTING_PREFIX_ENVELOPE_BOUNDED
    (u : ℕ → ℝ) (N : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ X : ℕ, N ≤ X → ∀ M : ℝ, 0 ≤ M →
      (∀ m : ℕ, m ≤ X → u m ≤ M) → u X ≤ C + M / 3) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℕ, u X ≤ K := by
  let s : ℝ := ∑ m ∈ Finset.range N, |u m|
  have hs : 0 ≤ s := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  let K : ℝ := 2 * C + s
  have hK : 0 ≤ K := by dsimp [K]; linarith
  refine ⟨K, hK, ?_⟩
  intro X
  induction X using Nat.strong_induction_on with
  | h X ih =>
    by_cases hX : X < N
    · have hterm : |u X| ≤ s :=
        Finset.single_le_sum (fun m _ => abs_nonneg (u m))
          (Finset.mem_range.mpr hX)
      exact (le_abs_self (u X)).trans (hterm.trans (by dsimp [K]; linarith))
    · by_contra hbad
      have hgt : K < u X := lt_of_not_ge hbad
      have hM : 0 ≤ u X := hK.trans hgt.le
      have hp : ∀ m : ℕ, m ≤ X → u m ≤ u X := by
        intro m hm
        rcases lt_or_eq_of_le hm with hlt | heq
        · exact (ih m hlt).trans hgt.le
        · rw [heq]
      have hrec := h X (Nat.le_of_not_gt hX) (u X) hM hp
      dsimp [K] at hgt
      linarith

theorem MOVING_ABSCISSA_CANCELLATION_TRANSFER
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (P : MovingAbelControl χ) (h : LocalL1Bound χ) :
    SubpolynomialCancellation χ := by
  intro T hT ε hε
  obtain ⟨B, hB, hbound⟩ := h T hT
  obtain ⟨N, A, D, hA, hD, hest⟩ := P.estimate T hT ε hε
  apply CONTRACTING_PREFIX_ENVELOPE_BOUNDED
    (scaledBoundaryNorm χ T ε) N (A * B + D) (add_nonneg (mul_nonneg hA hB) hD)
  intro X hX M hM hp
  have hx := hest X hX M hM hp
  exact hx.trans (by
    have hmul := mul_le_mul_of_nonneg_left (hbound X) hA
    linarith)

def tailRate (b : ℝ) (X : ℕ) : ℝ :=
  Real.rpow ((X + 1 : ℕ) : ℝ) (-(b / 2))

theorem tailRate_tendsto_zero (b : ℝ) (hb : 0 < b) :
    Tendsto (tailRate b) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (show 0 < b / 2 by linarith)).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

/-- Explicit fixed-abscissa Abel tail bound. The exponent b0/2 is strictly
smaller than the lower abscissa b0, and the same constant works throughout
the compact strip. Its analytic proof remains an explicit provider. -/
structure FixedAbscissaTailControl {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop where
  estimate : ∀ T b0 b1 C : ℝ, 0 < T → 0 < b0 → b0 ≤ b1 → 0 ≤ C →
    (∀ X : ℕ, scaledBoundaryNorm χ T (b0 / 2) X ≤ C) →
      ∃ A : ℝ, 0 ≤ A ∧
        ∀ X Y : ℕ, X ≤ Y → ∀ b : ℝ, b0 ≤ b → b ≤ b1 →
          localL1 (fun t => fixedResponse χ Y b t - fixedResponse χ X b t) T
            ≤ A * tailRate b0 X

def FixedAbscissaCauchy {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ T b0 b1 : ℝ, 0 < T → 0 < b0 → b0 ≤ b1 →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ X Y : ℕ, N ≤ X → X ≤ Y → ∀ b : ℝ, b0 ≤ b → b ≤ b1 →
        localL1 (fun t => fixedResponse χ Y b t - fixedResponse χ X b t) T ≤ ε

theorem SUBPOLYNOMIAL_SUM_TO_FIXED_ABSCISSA_CAUCHY
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (P : FixedAbscissaTailControl χ) (h : SubpolynomialCancellation χ) :
    FixedAbscissaCauchy χ := by
  intro T b0 b1 hT hb0 hb1 ε hε
  obtain ⟨C, hC, hc⟩ := h T hT (b0 / 2) (by linarith)
  obtain ⟨A, _, hest⟩ := P.estimate T b0 b1 C hT hb0 hb1 hC hc
  have ht : Tendsto (fun X : ℕ => A * tailRate b0 X) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tailRate_tendsto_zero b0 hb0).const_mul A
  have hev : ∀ᶠ X : ℕ in atTop, A * tailRate b0 X < ε :=
    ht.eventually (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  exact ⟨N, fun X Y hX hXY b hbL hbR =>
    (hest X Y hXY b hbL hbR).trans (le_of_lt (hN X hX))⟩

def rightDomain : Set ℂ := {s | (1 / 2 : ℝ) < s.re}

theorem rightDomain_open : IsOpen rightDomain :=
  isOpen_lt continuous_const Complex.continuous_re

theorem rightDomain_preconnected : IsPreconnected rightDomain :=
  (convex_halfSpace_gt (𝕜 := ℝ)
    Complex.reCLM.toLinearMap.isLinear (1 / 2 : ℝ)).isPreconnected

/-- The analytic representative is required to be the genuine limit of
the actual finite corrected responses, not an arbitrary holomorphic function. -/
def FixedAbscissaLimit {q : ℕ} (χ : DirichletCharacter ℂ q)
    (r : ℝ → ℝ → ℝ) : Prop :=
  ∀ T b0 b1 : ℝ, 0 < T → 0 < b0 → b0 ≤ b1 →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      ∀ b : ℝ, b0 ≤ b → b ≤ b1 →
        localL1 (fun t => fixedResponse χ X b t - r b t) T ≤ ε

structure HolomorphicResponseLimit {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) where
  extension : ℂ → ℂ
  analytic : AnalyticOnNhd ℂ extension rightDomain
  response_limit : FixedAbscissaLimit χ (fun b t => (extension (point b t)).re)
  euler_identity : ∀ s : ℂ, 1 < s.re →
    extension s * completion χ s = deriv (completion χ) s

/-- Remaining analytic lift: locally L1 limits of the harmonic finite
responses, a harmonic conjugate on the simply connected right half-plane,
and imaginary-constant normalization on the Euler-product half-plane.
No nonvanishing on Re(s)>1/2 is stored here. -/
def HarmonicAnalyticLift {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Prop :=
  FixedAbscissaCauchy χ → Nonempty (HolomorphicResponseLimit χ)

private theorem entire_order_finite (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (h2 : F 2 ≠ 0) (z : ℂ) : analyticOrderAt F z ≠ ⊤ := by
  intro htop
  have ha : AnalyticOnNhd ℂ F Set.univ := fun w _ => hF.analyticAt w
  have hzero := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ z) (analyticOrderAt_eq_top.mp htop)
  exact h2 (hzero (Set.mem_univ (2 : ℂ)))

/-- The identity theorem and the strict drop of analytic vanishing order
exclude all right-half-plane zeros of a nonzero entire function whose
logarithmic derivative has the prescribed holomorphic extension. -/
theorem HARMONIC_EXTENSION_TO_ZERO_EXCLUSION
    (F H : ℂ → ℂ) (hF : Differentiable ℂ F) (h2 : F 2 ≠ 0)
    (hH : AnalyticOnNhd ℂ H rightDomain)
    (he : ∀ s : ℂ, 1 < s.re → H s * F s = deriv F s) :
    ∀ z : ℂ, (1 / 2 : ℝ) < z.re → F z ≠ 0 := by
  have hFa : AnalyticOnNhd ℂ F rightDomain := fun s _ => hF.analyticAt s
  have hDa : AnalyticOnNhd ℂ (deriv F) rightDomain :=
    fun s _ => (hF.analyticAt s).deriv
  have heOpen : IsOpen {s : ℂ | (1 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have he2 : (2 : ℂ) ∈ {s : ℂ | (1 : ℝ) < s.re} := by norm_num
  have hR2 : (2 : ℂ) ∈ rightDomain := by norm_num [rightDomain]
  have hev : H * F =ᶠ[𝓝 (2 : ℂ)] deriv F :=
    Filter.eventually_of_mem (heOpen.mem_nhds he2) (fun s hs => he s hs)
  have heq := (hH.mul hFa).eqOn_of_preconnected_of_eventuallyEq
    hDa rightDomain_preconnected hR2 hev
  intro z hz hzero
  have hzR : z ∈ rightDomain := hz
  have hlocal : H * F =ᶠ[𝓝 z] deriv F :=
    Filter.eventually_of_mem (rightDomain_open.mem_nhds hzR) (fun w hw => heq hw)
  have hOrd := analyticOrderAt_congr hlocal
  have hfz := hF.analyticAt z
  have hdrop : analyticOrderAt (deriv F) z + 1 = analyticOrderAt F z := by
    simpa only [hzero, sub_zero] using hfz.analyticOrderAt_deriv_add_one
  rw [← hOrd, analyticOrderAt_mul (hH z hzR) hfz] at hdrop
  have hfFinite := entire_order_finite F hF h2 z
  have hhFinite : analyticOrderAt H z ≠ ⊤ := by
    intro htop
    have he' : (⊤ : ℕ∞) = analyticOrderAt F z := by simpa [htop] using hdrop
    exact hfFinite he'.symm
  have hsFinite : analyticOrderAt H z + analyticOrderAt F z ≠ ⊤ := by
    intro htop
    exact (ENat.add_eq_top.mp htop).elim hhFinite hfFinite
  have hn := congrArg ENat.toNat hdrop
  rw [ENat.toNat_add hsFinite (by simp : (1 : ℕ∞) ≠ ⊤),
    ENat.toNat_add hhFinite hfFinite] at hn
  change (analyticOrderAt H z).toNat + (analyticOrderAt F z).toNat + 1 =
    (analyticOrderAt F z).toNat at hn
  omega

/-- Use the existing PLSI Dirichlet harness for reflected zeros, exact
critical-strip readout and analytic zero-divisor separation. The new
normalization must match the copied completion pointwise. -/
structure ExactDirichletNormalization {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) where
  harness : PoissonLelong.DirichletHarness χ
  completion_eq : ∀ s : ℂ, harness.data.F (PoissonLelong.center s) = completion χ s
  anchor_nonzero : completion χ 2 ≠ 0

theorem RIGHT_ZERO_EXCLUSION_TO_DIRICHLET_PLSI {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (N : ExactDirichletNormalization χ)
    (h : ∀ s : ℂ, (1 / 2 : ℝ) < s.re → completion χ s ≠ 0) :
    PoissonLelong.SpectralConservation N.harness.data := by
  have hn : PoissonLelong.NoPositiveZero N.harness.data := by
    intro z hz
    by_contra hbad
    have hp : 0 < z.re := lt_of_not_ge hbad
    let s : ℂ := Complex.mk (z.re + (1 : ℝ) / 2) z.im
    have hs : (1 / 2 : ℝ) < s.re := by dsimp [s]; linarith
    have hc : PoissonLelong.center s = z := by
      apply Complex.ext <;> simp [PoissonLelong.center, s]
    have he := N.completion_eq s
    rw [hc, hz] at he
    exact h s hs he.symm
  exact (PoissonLelong.PLSI_SPECTRAL_CONSERVATION_IFF_CRITICAL_LINE
    N.harness.data N.harness.analytic).mpr
    ((PoissonLelong.noPositiveZero_iff_criticalLine
      N.harness.data N.harness.analytic).mp hn)

structure CharacterSharpCutoffProviders {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) where
  duality : ∀ T : ℝ, 0 < T → LocalDualityProvider χ T
  movingAbel : MovingAbelControl χ
  fixedTail : FixedAbscissaTailControl χ
  harmonicLift : HarmonicAnalyticLift χ
  normalization : ExactDirichletNormalization χ

theorem AHVRPNT_CHARACTER_TO_PLSI_CONSERVATION {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (P : CharacterSharpCutoffProviders χ)
    (h : SharpReconstruction χ) :
    PoissonLelong.SpectralConservation P.normalization.harness.data := by
  have hL1 := AHVRPNT_TO_LOCAL_L1_BOUNDEDNESS χ h P.duality
  have hsub := MOVING_ABSCISSA_CANCELLATION_TRANSFER χ P.movingAbel hL1
  have hCauchy := SUBPOLYNOMIAL_SUM_TO_FIXED_ABSCISSA_CAUCHY χ P.fixedTail hsub
  obtain ⟨H⟩ := P.harmonicLift hCauchy
  exact RIGHT_ZERO_EXCLUSION_TO_DIRICHLET_PLSI χ P.normalization
    (HARMONIC_EXTENSION_TO_ZERO_EXCLUSION (completion χ) H.extension
      (completion_differentiable χ) P.normalization.anchor_nonzero
      H.analytic H.euler_identity)

theorem AHVRPNT_SHARP_CUTOFF_TO_GRH
    (P : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → CharacterSharpCutoffProviders χ)
    (h : AHVRPNT_UNCONDITIONAL) :
    PoissonLelong.PrimitiveDirichletGRH := by
  intro q hq χ hp
  exact PoissonLelong.PLSI_TO_DIRICHLET_CRITICAL_LINE
    (P q χ hp).normalization.harness
    (AHVRPNT_CHARACTER_TO_PLSI_CONSERVATION χ (P q χ hp) (h q χ hp))

end LanglandsAssembly.AHVRPNTSharpCutoff
