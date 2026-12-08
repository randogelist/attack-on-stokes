import LanglandsAssembly.AHVRPNTFixedTailPolynomialBanachAbel
import LanglandsAssembly.AHVRPNTSharpCutoffClosure
import LanglandsAssembly.UniversalGrandRHBridge
import Mathlib.Analysis.Complex.LocallyUniformLimit

set_option autoImplicit false
noncomputable section

open Filter Set Metric
open scoped BigOperators Topology

namespace MasterPackage.UniversalAHVRPNTAbelBoundary

open LanglandsAssembly
open LanglandsAssembly.AHVRPNTSharpCutoff
open LanglandsAssembly.AHVRPNTFixedTailBanachAbel
open LanglandsAssembly.AHVRPNTFixedTailBoundaryAbelIdentity
open LanglandsAssembly.AHVRPNTFixedTailPolynomialBanachAbel
open LanglandsAssembly.AHVRPNTFixedTailKernel

/-!
# Selected arithmetic boundary envelope and native Abel transfer

The index j starts at the integer j+2. The coefficient is the actual
pole-corrected logarithmic-derivative coefficient when an arithmetic
realization is supplied. This module does not construct that realization.

The boundary envelope is passed through a fixed-cutoff coefficient limit.
Thresholds may depend on the cutoff, but the growth constant must not.
The target then has a direct Banach-Abel continuation; no limit of actual
source L-functions or Montel extraction is required.

The selected envelope is an arithmetic hypothesis, not a consequence of
individual characterwise AHVRPNT or finite Euler-factor matching. All
completion/pole corrections and the Euler-region readout are explicit.
-/

def dirichletKernel (j : ℕ) (s : ℂ) : ℂ :=
  Complex.exp ((Real.log ((j + 2 : ℕ) : ℝ) : ℂ) * (-s))

/-- The logarithmic exponential is the literal positive-base complex power. -/
theorem dirichletKernel_eq_cpow (j : ℕ) (s : ℂ) :
    dirichletKernel j s = (((j + 2 : ℕ) : ℂ) ^ (-s)) := by
  have hx : 0 < ((j + 2 : ℕ) : ℝ) := by positivity
  have hcast : ((((j + 2 : ℕ) : ℝ) : ℂ)) = ((j + 2 : ℕ) : ℂ) := by
    norm_cast
  unfold dirichletKernel
  rw [← hcast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le] <;> rfl

def dirichletPrefix (c : ℕ → ℂ) (m : ℕ) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.range m, c (j + 2) * dirichletKernel j s

def boundaryPrefix (c : ℕ → ℂ) (m : ℕ) (t : ℝ) : ℂ :=
  dirichletPrefix c m (criticalPoint t)

def BoundarySubpolynomial (c : ℕ → ℂ) : Prop :=
  ∀ T a : ℝ, 0 < T → 0 < a →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ∀ t : ℝ, |t| ≤ T →
      ‖boundaryPrefix c m t‖ ≤ C * ((m + 2 : ℕ) : ℝ) ^ a

/-- Only late source indices at each fixed cutoff are required, but the
constant is chosen before the cutoff. -/
def SelectedBoundaryEnvelope (c : ℕ → ℕ → ℂ) : Prop :=
  ∀ T a : ℝ, 0 < T → 0 < a →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ T →
        ‖boundaryPrefix (c n) m t‖ ≤ C * ((m + 2 : ℕ) : ℝ) ^ a

theorem BOUNDARY_PREFIX_TENDSTO_OF_COEFFICIENT_MATCHING
    (c : ℕ → ℕ → ℂ) (d : ℕ → ℂ)
    (h : ∀ j : ℕ, Tendsto (fun n => c n j) atTop (𝓝 (d j)))
    (m : ℕ) (t : ℝ) :
    Tendsto (fun n => boundaryPrefix (c n) m t) atTop
      (𝓝 (boundaryPrefix d m t)) := by
  unfold boundaryPrefix dirichletPrefix
  exact tendsto_finset_sum (Finset.range m)
    (fun j _ => (h (j + 2)).mul tendsto_const_nhds)

/-- The selected-family envelope descends to the actual target coefficient
sequence without exchanging any infinite sums. -/
theorem TARGET_BOUNDARY_ENVELOPE_OF_SELECTED_MATCHING
    (c : ℕ → ℕ → ℂ) (d : ℕ → ℂ)
    (hmatch : ∀ j : ℕ, Tendsto (fun n => c n j) atTop (𝓝 (d j)))
    (h : SelectedBoundaryEnvelope c) : BoundarySubpolynomial d := by
  intro T a hT ha
  obtain ⟨C, hC, hbound⟩ := h T a hT ha
  refine ⟨C, hC, ?_⟩
  intro m t ht
  apply le_of_tendsto
    (BOUNDARY_PREFIX_TENDSTO_OF_COEFFICIENT_MATCHING c d hmatch m t).norm
  exact (hbound m).mono (fun n hn => hn t ht)

/-- Conversely, under fixed-prefix uniform matching, a target envelope
gives the selected-family envelope with one extra unit in the constant.
Thus the existential envelope criterion is not independent of target
cancellation. -/
theorem SELECTED_BOUNDARY_ENVELOPE_OF_TARGET
    (c : ℕ → ℕ → ℂ) (d : ℕ → ℂ)
    (hmatch : ∀ (m : ℕ) (T : ℝ), 0 < T →
      TendstoUniformlyOn (fun n t => boundaryPrefix (c n) m t)
        (boundaryPrefix d m) atTop {t | |t| ≤ T})
    (h : BoundarySubpolynomial d) : SelectedBoundaryEnvelope c := by
  intro T a hT ha
  obtain ⟨C, hC, hbound⟩ := h T a hT ha
  refine ⟨C + 1, by linarith, ?_⟩
  intro m
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (hmatch m T hT) 1 zero_lt_one] with n hn
  intro t ht
  have hd : dist (boundaryPrefix (c n) m t) (boundaryPrefix d m t) < 1 := by
    first
    | exact hn t ht
    | simpa only [dist_comm] using hn t ht
  rw [dist_eq_norm] at hd
  have htri := norm_le_norm_sub_add (boundaryPrefix (c n) m t)
    (boundaryPrefix d m t)
  have hw : 1 ≤ ((m + 2 : ℕ) : ℝ) ^ a :=
    Real.one_le_rpow (by positivity) ha.le
  calc
    ‖boundaryPrefix (c n) m t‖ ≤
        ‖boundaryPrefix (c n) m t - boundaryPrefix d m t‖ +
          ‖boundaryPrefix d m t‖ := htri
    _ ≤ 1 + C * ((m + 2 : ℕ) : ℝ) ^ a :=
      add_le_add hd.le (hbound m t ht)
    _ ≤ (C + 1) * ((m + 2 : ℕ) : ℝ) ^ a := by
      rw [add_mul, one_mul]
      linarith

theorem SELECTED_BOUNDARY_ENVELOPE_IFF_TARGET
    (c : ℕ → ℕ → ℂ) (d : ℕ → ℂ)
    (hp : ∀ j : ℕ, Tendsto (fun n => c n j) atTop (𝓝 (d j)))
    (hu : ∀ (m : ℕ) (T : ℝ), 0 < T →
      TendstoUniformlyOn (fun n t => boundaryPrefix (c n) m t)
        (boundaryPrefix d m) atTop {t | |t| ≤ T}) :
    SelectedBoundaryEnvelope c ↔ BoundarySubpolynomial d :=
  ⟨TARGET_BOUNDARY_ENVELOPE_OF_SELECTED_MATCHING c d hp,
    SELECTED_BOUNDARY_ENVELOPE_OF_TARGET c d hu⟩

/-- Shift from the critical boundary to a fixed real abscissa. -/
theorem kernel_boundary_factor (j : ℕ) (s : ℂ) :
    dirichletKernel j s =
      (boundaryWeight (s.re - 1 / 2) j : ℂ) *
        dirichletKernel j (criticalPoint s.im) := by
  let x : ℝ := ((j + 2 : ℕ) : ℝ)
  let b : ℝ := s.re - 1 / 2
  have hx : 0 < x := by dsimp [x]; positivity
  have hs : s = criticalPoint s.im + (b : ℂ) := by
    apply Complex.ext <;> simp [criticalPoint, b] <;> ring
  have hw : (boundaryWeight b j : ℂ) =
      Complex.exp ((Real.log x : ℂ) * (-(b : ℂ))) := by
    change ((x ^ (-b) : ℝ) : ℂ) = _
    rw [Real.rpow_def_of_pos hx, Complex.ofReal_exp,
      Complex.ofReal_mul, Complex.ofReal_neg]
  have harg :
      (Real.log x : ℂ) * (-s) =
        (Real.log x : ℂ) * (-(b : ℂ)) +
          (Real.log x : ℂ) * (-(criticalPoint s.im)) := by
    calc
      _ = (Real.log x : ℂ) * (-(criticalPoint s.im + (b : ℂ))) :=
        congrArg (fun w : ℂ => (Real.log x : ℂ) * (-w)) hs
      _ = _ := by ring
  change Complex.exp ((Real.log x : ℂ) * (-s)) =
    (boundaryWeight b j : ℂ) *
      Complex.exp ((Real.log x : ℂ) * (-(criticalPoint s.im)))
  rw [harg, Complex.exp_add, hw]

theorem boundaryPrefix_succ_sub (c : ℕ → ℂ) (m : ℕ) (t : ℝ) :
    boundaryPrefix c (m + 1) t - boundaryPrefix c m t =
      c (m + 2) * dirichletKernel m (criticalPoint t) := by
  simp [boundaryPrefix, dirichletPrefix, Finset.sum_range_succ]

/-- The actual target cutoff difference is the existing Banach-Abel block. -/
theorem PREFIX_SUB_EQ_BOUNDARY_ABEL_BLOCK
    (c : ℕ → ℂ) (m N : ℕ) (s : ℂ) :
    dirichletPrefix c (m + N) s - dirichletPrefix c m s =
      weightedIncrementBlock (fun j => boundaryPrefix c j s.im)
        (boundaryWeight (s.re - 1 / 2)) m N := by
  unfold dirichletPrefix weightedIncrementBlock
  rw [Finset.sum_range_add, add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro i hi
  rw [boundaryPrefix_succ_sub, kernel_boundary_factor, Complex.real_smul]
  ring

/-- The native quantitative polynomial Abel estimate, now attached to the
literal complex Dirichlet cutoffs. -/
theorem DIRICHLET_PREFIX_TAIL_OF_BOUNDARY_ENVELOPE
    (c : ℕ → ℂ) (C a : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (m N : ℕ) (s : ℂ) (hb : a < s.re - 1 / 2)
    (hbound : ∀ j : ℕ, ‖boundaryPrefix c j s.im‖ ≤
      C * ((j + 2 : ℕ) : ℝ) ^ a) :
    ‖dirichletPrefix c (m + N) s - dirichletPrefix c m s‖ ≤
      C * polynomialAbelCoefficient a (s.re - 1 / 2) *
        ((m + 2 : ℕ) : ℝ) ^ (a - (s.re - 1 / 2)) := by
  rw [PREFIX_SUB_EQ_BOUNDARY_ABEL_BLOCK]
  exact norm_boundary_weighted_increment_block_poly_le
    (fun j => boundaryPrefix c j s.im) C a (s.re - 1 / 2)
    hC ha (ha.trans_lt hb) hb hbound m N

/-- Uniformize the explicit Abel constant on a compact abscissa interval. -/
theorem polynomialAbelCoefficient_le_on_strip
    (a b0 b1 b : ℝ) (ha : 0 ≤ a) (hgap : a < b0)
    (hl : b0 ≤ b) (hu : b ≤ b1) :
    polynomialAbelCoefficient a b ≤
      (2 : ℝ) ^ a + 2 + (2 : ℝ) ^ a * b1 / (b0 - a) := by
  have hden : 0 < b0 - a := sub_pos.mpr hgap
  have hden' : 0 < b - a := by linarith
  have hb1 : 0 ≤ b1 := by linarith
  have hpow : 0 ≤ (2 : ℝ) ^ a := by positivity
  unfold polynomialAbelCoefficient fixedTailCoefficient
  have hratio :
      (2 : ℝ) ^ a * b / (b - a) ≤
        (2 : ℝ) ^ a * b1 / (b0 - a) := by
    calc
      _ ≤ (2 : ℝ) ^ a * b1 / (b - a) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hu hpow) hden'.le
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hpow hb1)
        hden (by linarith)
  linarith

/-- Uniform cutoff tail on a compact subset of the right half-plane. -/
theorem COMPACT_DIRICHLET_TAIL_OF_BOUNDARY
    (c : ℕ → ℂ) (h : BoundarySubpolynomial c)
    (K : Set ℂ) (hKD : K ⊆ rightDomain) (hK : IsCompact K) :
    ∃ b C : ℝ, 0 < b ∧ 0 ≤ C ∧
      ∀ m N : ℕ, ∀ s ∈ K,
        ‖dirichletPrefix c (m + N) s - dirichletPrefix c m s‖ ≤
          C * tailRate b (m + 1) := by
  have hbc : Continuous (fun s : ℂ => s.re - 1 / 2) :=
    Complex.continuous_re.sub continuous_const
  obtain ⟨b0, hb0, hl⟩ :=
    hK.exists_forall_le' hbc.continuousOn (a := 0)
      (fun s hs => sub_pos.mpr (hKD hs))
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hbc.continuousOn
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    Complex.continuous_im.continuousOn
  let b1 := max B b0
  let T := max M 1
  let a := b0 / 2
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have ha : 0 < a := by dsimp [a]; linarith
  have hgap : a < b0 := by dsimp [a]; linarith
  obtain ⟨C, hC, hbound⟩ := h T a hT ha
  let D := (2 : ℝ) ^ a + 2 + (2 : ℝ) ^ a * b1 / (b0 - a)
  have hb1 : 0 < b1 := hb0.trans_le (le_max_right B b0)
  have hden : 0 < b0 - a := sub_pos.mpr hgap
  have hD : 0 ≤ D := by
    dsimp [D]
    exact add_nonneg
      (add_nonneg (Real.rpow_nonneg (by norm_num) _) (by norm_num))
      (div_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hb1.le)
        hden.le)
  refine ⟨b0, C * D, hb0, mul_nonneg hC hD, ?_⟩
  intro m N s hs
  have hslo : b0 ≤ s.re - 1 / 2 := hl s hs
  have hshi : s.re - 1 / 2 ≤ b1 := by
    have hnorm := hB s hs
    change ‖s.re - 1 / 2‖ ≤ B at hnorm
    rw [Real.norm_eq_abs] at hnorm
    exact (le_abs_self _).trans (hnorm.trans (le_max_left B b0))
  have ht : |s.im| ≤ T := by
    have hnorm := hM s hs
    rw [Real.norm_eq_abs] at hnorm
    exact hnorm.trans (le_max_left M 1)
  have hba : a < s.re - 1 / 2 := hgap.trans_le hslo
  have htail := DIRICHLET_PREFIX_TAIL_OF_BOUNDARY_ENVELOPE
    c C a hC ha.le m N s hba (fun j => hbound j s.im ht)
  have hcoef : polynomialAbelCoefficient a (s.re - 1 / 2) ≤ D :=
    polynomialAbelCoefficient_le_on_strip a b0 b1 (s.re - 1 / 2)
      ha.le hgap hslo hshi
  have hpow : ((m + 2 : ℕ) : ℝ) ^ (a - (s.re - 1 / 2)) ≤
      ((m + 2 : ℕ) : ℝ) ^ (-(b0 / 2)) :=
    Real.rpow_le_rpow_of_exponent_le (by positivity) (by dsimp [a]; linarith)
  calc
    _ ≤ C * polynomialAbelCoefficient a (s.re - 1 / 2) *
        ((m + 2 : ℕ) : ℝ) ^ (a - (s.re - 1 / 2)) := htail
    _ ≤ C * D * ((m + 2 : ℕ) : ℝ) ^ (a - (s.re - 1 / 2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef hC)
        (Real.rpow_nonneg (by positivity) _)
    _ ≤ C * D * ((m + 2 : ℕ) : ℝ) ^ (-(b0 / 2)) :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg hC hD)
    _ = _ := by rfl

theorem COMPACT_DIRICHLET_CAUCHY_OF_BOUNDARY
    (c : ℕ → ℂ) (h : BoundarySubpolynomial c)
    (K : Set ℂ) (hKD : K ⊆ rightDomain) (hK : IsCompact K) :
    UniformCauchySeqOn (dirichletPrefix c) atTop K := by
  obtain ⟨b, C, hb, hC, htail⟩ :=
    COMPACT_DIRICHLET_TAIL_OF_BOUNDARY c h K hKD hK
  have ht : Tendsto (fun m : ℕ => C * tailRate b (m + 1)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tailRate_tendsto_zero b hb).comp (tendsto_add_atTop_nat 1)).const_mul C
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  have hpair : ∀ i j : ℕ, M ≤ i → i ≤ j → ∀ s ∈ K,
      dist (dirichletPrefix c j s) (dirichletPrefix c i s) < ε := by
    intro i j hi hij s hs
    have hle := htail i (j - i) s hs
    rw [Nat.add_sub_of_le hij] at hle
    rw [dist_eq_norm]
    exact hle.trans_lt (hM i hi)
  refine ⟨M, ?_⟩
  intro i hi j hj s hs
  rcases le_total i j with hij | hji
  · rw [dist_comm]
    exact hpair i j hi hij s hs
  · exact hpair j i hj hji s hs

theorem dirichletPrefix_analyticAt
    (c : ℕ → ℂ) (m : ℕ) (s : ℂ) :
    AnalyticAt ℂ (dirichletPrefix c m) s := by
  induction m with
  | zero =>
    simpa [dirichletPrefix] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) s)
  | succ m ih =>
    have hterm : AnalyticAt ℂ
        (fun z => c (m + 2) * dirichletKernel m z) s := by
      unfold dirichletKernel
      fun_prop
    simpa only [dirichletPrefix, Finset.sum_range_succ] using ih.add hterm

/-- Construct the locally uniform analytic limit directly by completeness. -/
theorem DIRICHLET_ANALYTIC_LIMIT_OF_BOUNDARY
    (c : ℕ → ℂ) (h : BoundarySubpolynomial c) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G rightDomain ∧
      TendstoLocallyUniformlyOn (dirichletPrefix c) G atTop rightDomain := by
  classical
  have hC : ∀ K ⊆ rightDomain, IsCompact K →
      UniformCauchySeqOn (dirichletPrefix c) atTop K :=
    COMPACT_DIRICHLET_CAUCHY_OF_BOUNDARY c h
  have hp : ∀ s ∈ rightDomain, CauchySeq (fun m => dirichletPrefix c m s) := by
    intro s hs
    have hc := Metric.uniformCauchySeqOn_iff.mp
      (hC {s} (singleton_subset_iff.mpr hs) isCompact_singleton)
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    exact ⟨N, fun i hi j hj => hN i hi j hj s (by simp)⟩
  let G : ℂ → ℂ := fun s =>
    if hs : s ∈ rightDomain then
      Classical.choose (cauchySeq_tendsto_of_complete (hp s hs))
    else 0
  have hpoint : ∀ s ∈ rightDomain,
      Tendsto (fun m => dirichletPrefix c m s) atTop (𝓝 (G s)) := by
    intro s hs
    simp only [G, dif_pos hs]
    exact Classical.choose_spec (cauchySeq_tendsto_of_complete (hp s hs))
  have hL : TendstoLocallyUniformlyOn (dirichletPrefix c) G atTop rightDomain := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact rightDomain_open).mpr
    intro K hKD hK
    exact (hC K hKD hK).tendstoUniformlyOn_of_tendsto
      (fun s hs => hpoint s (hKD hs))
  have hF : ∀ m : ℕ, DifferentiableOn ℂ (dirichletPrefix c m) rightDomain :=
    fun m s _ => (dirichletPrefix_analyticAt c m s).differentiableAt.differentiableWithinAt
  exact ⟨G, (hL.differentiableOn (Eventually.of_forall hF)
    rightDomain_open).analyticOnNhd rightDomain_open, hL⟩

/-- The remaining Euler identity explicitly includes analytic completion
and pole corrections. The source must have genuinely matched coefficients. -/
theorem ENTIRE_ZERO_EXCLUSION_OF_SELECTED_ABEL_BOUNDARY
    (F correction : ℂ → ℂ) (hF : Differentiable ℂ F) (h₂ : F 2 ≠ 0)
    (hcorr : AnalyticOnNhd ℂ correction rightDomain)
    (c : ℕ → ℕ → ℂ) (d : ℕ → ℂ)
    (hmatch : ∀ j : ℕ, Tendsto (fun n => c n j) atTop (𝓝 (d j)))
    (hbound : SelectedBoundaryEnvelope c)
    (hEuler : ∀ s : ℂ, 1 < s.re →
      Tendsto (fun m => (correction s - dirichletPrefix d m s) * F s)
        atTop (𝓝 (deriv F s))) :
    ∀ z : ℂ, (1 / 2 : ℝ) < z.re → F z ≠ 0 := by
  have hd := TARGET_BOUNDARY_ENVELOPE_OF_SELECTED_MATCHING c d hmatch hbound
  obtain ⟨G, hG, hL⟩ := DIRICHLET_ANALYTIC_LIMIT_OF_BOUNDARY d hd
  apply HARMONIC_EXTENSION_TO_ZERO_EXCLUSION F (fun z => correction z - G z)
    hF h₂ (hcorr.sub hG)
  intro s hs
  have hsD : s ∈ rightDomain := by change (1 / 2 : ℝ) < s.re; linarith
  have hlim : Tendsto (fun m => (correction s - dirichletPrefix d m s) * F s)
      atTop (𝓝 ((correction s - G s) * F s)) :=
    (tendsto_const_nhds.sub (hL.tendsto_at hsD)).mul tendsto_const_nhds
  exact tendsto_nhds_unique hlim (hEuler s hs)

structure UniversalSelectedAbelSupply (U : UniversalCompletedLFamily) where
  completion : U.Object → ℂ → ℂ
  correction : U.Object → ℂ → ℂ
  entire : ∀ L, Differentiable ℂ (completion L)
  anchor : ∀ L, completion L 2 ≠ 0
  correction_analytic : ∀ L, AnalyticOnNhd ℂ (correction L) rightDomain
  zero_readout : ∀ L z, U.nontrivialZero L z → completion L z = 0
  source : U.Object → ℕ → ℕ → ℂ
  target : U.Object → ℕ → ℂ
  matching : ∀ L j, Tendsto (fun n => source L n j) atTop (𝓝 (target L j))
  boundary : ∀ L, SelectedBoundaryEnvelope (source L)
  euler : ∀ L s, 1 < s.re →
    Tendsto (fun m => (correction L s - dirichletPrefix (target L) m s) *
      completion L s) atTop (𝓝 (deriv (completion L) s))
  reflection : ∀ L z, U.nontrivialZero L z →
    ∃ (M : U.Object) (w : ℂ), U.nontrivialZero M w ∧ w.re = 1 - z.re

theorem UNIVERSAL_RH_OF_SELECTED_ABEL_BOUNDARY
    (U : UniversalCompletedLFamily) (B : UniversalSelectedAbelSupply U) :
    UNIVERSAL_RH_PLUS U := by
  have hr : ∀ L z, U.nontrivialZero L z → z.re ≤ (1 : ℝ) / 2 := by
    intro L z hz
    by_contra hn
    exact (ENTIRE_ZERO_EXCLUSION_OF_SELECTED_ABEL_BOUNDARY
      (B.completion L) (B.correction L) (B.entire L) (B.anchor L)
      (B.correction_analytic L) (B.source L) (B.target L) (B.matching L)
      (B.boundary L) (B.euler L) z (lt_of_not_ge hn)) (B.zero_readout L z hz)
  intro L z hz
  have hle := hr L z hz
  obtain ⟨M, w, hw, he⟩ := B.reflection L z hz
  have hwle := hr M w hw
  linarith

end MasterPackage.UniversalAHVRPNTAbelBoundary

#print axioms MasterPackage.UniversalAHVRPNTAbelBoundary.SELECTED_BOUNDARY_ENVELOPE_IFF_TARGET
#print axioms MasterPackage.UniversalAHVRPNTAbelBoundary.DIRICHLET_PREFIX_TAIL_OF_BOUNDARY_ENVELOPE
#print axioms MasterPackage.UniversalAHVRPNTAbelBoundary.DIRICHLET_ANALYTIC_LIMIT_OF_BOUNDARY
#print axioms MasterPackage.UniversalAHVRPNTAbelBoundary.UNIVERSAL_RH_OF_SELECTED_ABEL_BOUNDARY
