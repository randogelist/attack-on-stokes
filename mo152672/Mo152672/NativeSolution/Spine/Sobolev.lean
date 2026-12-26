import Mathlib

/-!
# Smooth approximation in local Sobolev spaces

For an open subset of a finite-dimensional Euclidean space and 1 ≤ p < ∞,
one sequence of globally smooth functions converges on each compact subset
in Lᵖ together with all derivatives of order at most k.

For each compact V, choose a compact thickening K inside the open set.
Convolve the indicator restriction of u to K with a shrinking smooth kernel.
Testing against the reflected kernel gives the weak derivative formula on V.
Translation continuity and a probability average bound give the Lᵖ estimate.
A compact exhaustion lets us choose one sequence for all compacts.

The proof is adapted from randogelist/attack-on-stokes, revision
b2f4e5efdbd93275f9ac5b71fbfe45a6a176696c, mo152672/Mo152672/SubmissionReplay.lean.
The definitions and statement are adapted from the MO-152672 formalization
by CydeWeys in lefttosolve2/open-math-agents, statements/mo-152672.lean.
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
See ../LICENSE-OMA and ../NOTICE-OMA for the statement's Apache 2.0 terms.
Source https://mathoverflow.net/questions/152672
-/

namespace Mo152672.NativeSolution

open MeasureTheory
open scoped ENNReal ContDiff

/-- Partial derivative along the i-th standard basis vector. -/
noncomputable def partialDeriv {d : ℕ} (i : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  fun x => fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))

/-- Ordered iterated partial derivative, using the original List.finRange.foldr. -/
noncomputable def partialIter {d : ℕ} (α : Fin d → ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  (List.finRange d).foldr (fun i g => (partialDeriv i)^[α i] g) f

/-- Distributional weak partial derivative on the open set Ω. -/
def HasWeakPartial {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u g : EuclideanSpace ℝ (Fin d) → ℝ) (α : Fin d → ℕ) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x, g x * φ x =
      (-1 : ℝ) ^ (∑ i : Fin d, α i) * ∫ x, u x * partialIter α φ x

/-- Local Sobolev data with the prescribed weak derivative family. -/
def InWkpLoc {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (p : ℝ≥0∞) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (D : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  D 0 = u ∧
  ∀ α : Fin d → ℕ, (∑ i : Fin d, α i) ≤ k →
    HasWeakPartial Ω u (D α) α ∧
    ∀ V : Set (EuclideanSpace ℝ (Fin d)), IsCompact V → V ⊆ Ω →
      MemLp (D α) p (volume.restrict V)

end Mo152672.NativeSolution

namespace Mo152672.NativeSolution.Spine

open Mo152672.NativeSolution

variable {d : ℕ}

/-! ## Ordered derivatives -/

noncomputable def partialFold (is : List (Fin d))
    (α : Fin d → ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  is.foldr (fun i g => (partialDeriv i)^[α i] g) f

theorem partialIter_eq_partialFold (α : Fin d → ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    partialIter α f = partialFold (List.finRange d) α f := rfl

end Mo152672.NativeSolution.Spine

namespace Mo152672.NativeSolution.Spine

open MeasureTheory
open scoped ENNReal Topology

variable {d : ℕ}
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ## Strong continuity of translations in finite Lᵖ -/

def euclideanTranslationMap (a : Euc d) : C(Euc d, Euc d) :=
  ⟨fun x => x + a, continuous_id.add continuous_const⟩

theorem euclideanTranslationMap_continuous :
    Continuous (euclideanTranslationMap (d := d)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_snd.add continuous_fst

noncomputable def lpTranslate {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : Euc d) (f : Lp ℝ p (volume : Measure (Euc d))) :
    Lp ℝ p (volume : Measure (Euc d)) :=
  Lp.compMeasurePreserving (euclideanTranslationMap a)
    (measurePreserving_add_right (volume : Measure (Euc d)) a) f

theorem lpTranslate_zero {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℝ p (volume : Measure (Euc d))) :
    lpTranslate (d := d) (0 : Euc d) f = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving f
    (measurePreserving_add_right (volume : Measure (Euc d)) (0 : Euc d))] with x hx
  simpa [lpTranslate, euclideanTranslationMap] using hx

theorem lpTranslate_continuous {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (f : Lp ℝ p (volume : Measure (Euc d))) :
    Continuous (fun a : Euc d => lpTranslate (d := d) a f) := by
  change Continuous (fun a : Euc d =>
    Lp.compMeasurePreserving (euclideanTranslationMap a)
      (measurePreserving_add_right (volume : Measure (Euc d)) a) f)
  exact continuous_const.compMeasurePreservingLp
    (euclideanTranslationMap_continuous (d := d))
    (fun a => measurePreserving_add_right (volume : Measure (Euc d)) a) hp

theorem lpTranslate_tendsto_zero {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (f : Lp ℝ p (volume : Measure (Euc d))) :
    Filter.Tendsto (fun a : Euc d => lpTranslate (d := d) a f)
      (nhds 0) (nhds f) := by
  have hzero := lpTranslate_zero (d := d) (p := p) f
  conv_rhs => rw [← hzero]
  exact (lpTranslate_continuous (d := d) hp f).continuousAt
    (x := (0 : Euc d))

end Mo152672.NativeSolution.Spine

namespace Mo152672.NativeSolution.Spine

open MeasureTheory
open ContinuousLinearMap
open scoped Convolution

variable {d : ℕ}

/-! ## Smooth kernels with shrinking support -/

noncomputable def sobolevBump (n : ℕ) : ContDiffBump (0 : Euc d) where
  rIn := 1 / (2 * ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    apply (div_lt_div_iff₀ (by positivity : 0 < 2 * ((n : ℝ) + 1)) hn).2
    nlinarith

theorem sobolevBump_radius_tendsto :
    Filter.Tendsto (fun n => (sobolevBump (d := d) n).rOut)
      Filter.atTop (nhds 0) := by
  simpa [sobolevBump] using
    (tendsto_one_div_add_atTop_nhds_zero_nat :
      Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0))

end Mo152672.NativeSolution.Spine

namespace Mo152672.NativeSolution.Spine

open MeasureTheory
open ContinuousLinearMap
open scoped Convolution ContDiff

variable {d : ℕ}

theorem smoothConvolutionRight
    {f ρ : Euc d → ℝ}
    (hρ : HasCompactSupport ρ)
    (hf : LocallyIntegrable f (volume : Measure (Euc d)))
    (hρsmooth : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (f ⋆[lsmul ℝ ℝ, (volume : Measure (Euc d))] ρ) := by
  exact hρ.contDiff_convolution_right (L := lsmul ℝ ℝ)
    hf hρsmooth

end Mo152672.NativeSolution.Spine

namespace Mo152672.NativeSolution.Spine
open MeasureTheory ContinuousLinearMap Set
open scoped Convolution ContDiff

variable {d : ℕ}

/-! ## Differentiation under the convolution integral -/

noncomputable def moConv (f ρ : Euc d → ℝ) : Euc d → ℝ :=
  f ⋆[lsmul ℝ ℝ, (volume : Measure (Euc d))] ρ

theorem mo_partialDeriv_smooth (i : Fin d) {ρ : Euc d → ℝ}
    (hs : ContDiff ℝ ∞ ρ) : ContDiff ℝ ∞ (partialDeriv i ρ) := by
  exact (hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem mo_partialDeriv_support (i : Fin d) (ρ : Euc d → ℝ) :
    tsupport (partialDeriv i ρ) ⊆ tsupport ρ :=
  tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1 : ℝ))

theorem mo_partialDeriv_compact (i : Fin d) {ρ : Euc d → ℝ}
    (hc : HasCompactSupport ρ) : HasCompactSupport (partialDeriv i ρ) :=
  hc.fderiv_apply ℝ (EuclideanSpace.single i (1 : ℝ))

theorem mo_partialDeriv_convolution (i : Fin d) {f ρ : Euc d → ℝ}
    (hf : LocallyIntegrable f volume) (hc : HasCompactSupport ρ)
    (hs : ContDiff ℝ ∞ ρ) :
    partialDeriv i (moConv f ρ) = moConv f (partialDeriv i ρ) := by
  funext x
  change fderiv ℝ (f ⋆[lsmul ℝ ℝ, (volume : Measure (Euc d))] ρ) x
      (EuclideanSpace.single i (1 : ℝ)) = _
  rw [(hc.hasFDerivAt_convolution_right (L := lsmul ℝ ℝ)
    hf (hs.of_le (by simp)) x).fderiv]
  exact convolution_precompR_apply (L := lsmul ℝ ℝ) hf
    (hc.fderiv ℝ) (hs.continuous_fderiv (by simp)) x
    (EuclideanSpace.single i (1 : ℝ))

theorem mo_iterate_convolution (i : Fin d) (n : ℕ) {f ρ : Euc d → ℝ}
    (hf : LocallyIntegrable f volume) (hc : HasCompactSupport ρ)
    (hs : ContDiff ℝ ∞ ρ) :
    let ρ' := (partialDeriv i)^[n] ρ
    ContDiff ℝ ∞ ρ' ∧ HasCompactSupport ρ' ∧ tsupport ρ' ⊆ tsupport ρ ∧
      (partialDeriv i)^[n] (moConv f ρ) = moConv f ρ' := by
  induction n with
  | zero => exact ⟨hs, hc, Subset.rfl, rfl⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    obtain ⟨hsm,hco,hsub,heq⟩ := ih
    refine ⟨mo_partialDeriv_smooth i hsm, mo_partialDeriv_compact i hco,
      (mo_partialDeriv_support i _).trans hsub, ?_⟩
    rw [heq]
    exact mo_partialDeriv_convolution i hf hco hsm

theorem mo_fold_convolution (is : List (Fin d)) (α : Fin d → ℕ)
    {f ρ : Euc d → ℝ}
    (hf : LocallyIntegrable f volume) (hc : HasCompactSupport ρ)
    (hs : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (partialFold is α ρ) ∧
      HasCompactSupport (partialFold is α ρ) ∧
      tsupport (partialFold is α ρ) ⊆ tsupport ρ ∧
      partialFold is α (moConv f ρ) = moConv f (partialFold is α ρ) := by
  induction is with
  | nil => exact ⟨hs,hc,Subset.rfl,rfl⟩
  | cons i is ih =>
    obtain ⟨hsm,hco,hsub,heq⟩ := ih
    obtain ⟨hsm',hco',hsub',heq'⟩ :=
      mo_iterate_convolution i (α i) hf hco hsm
    refine ⟨hsm',hco',hsub'.trans hsub,?_⟩
    change (partialDeriv i)^[α i] (partialFold is α (moConv f ρ)) =
      moConv f ((partialDeriv i)^[α i] (partialFold is α ρ))
    rw [heq]
    exact heq'

theorem mo_partialIter_convolution (α : Fin d → ℕ)
    {f ρ : Euc d → ℝ}
    (hf : LocallyIntegrable f volume) (hc : HasCompactSupport ρ)
    (hs : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (partialIter α ρ) ∧
      HasCompactSupport (partialIter α ρ) ∧
      tsupport (partialIter α ρ) ⊆ tsupport ρ ∧
      partialIter α (moConv f ρ) = moConv f (partialIter α ρ) := by
  simpa only [partialIter_eq_partialFold] using
    mo_fold_convolution (List.finRange d) α hf hc hs

theorem mo_indicator_test_mul {K : Set (Euc d)}
    {ψ : Euc d → ℝ} (hψ : tsupport ψ ⊆ K) (F : Euc d → ℝ) (z : Euc d) :
    K.indicator F z * ψ z = F z * ψ z := by
  classical
  by_cases hz : z ∈ K
  · rw [Set.indicator_of_mem hz]
  · have hzero : ψ z = 0 := by
      by_contra hn
      exact hz (hψ (subset_closure (show z ∈ Function.support ψ from hn)))
    rw [hzero, mul_zero, mul_zero]

end Mo152672.NativeSolution.Spine

namespace Mo152672.NativeSolution.Spine
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ContDiff BigOperators

variable {d : ℕ}

/-! ## Reflection and the sign of each ordered derivative -/

theorem mo_partialDeriv_reflect_scaled (i : Fin d) (c : ℝ)
    (ρ : Euc d → ℝ) (hs : ContDiff ℝ ∞ ρ) (x : Euc d) :
    partialDeriv i (fun z => c * ρ (x-z)) =
      fun z => (-c) * partialDeriv i ρ (x-z) := by
  funext z
  have hsub : HasFDerivAt (fun t : Euc d => x-t)
      (-(ContinuousLinearMap.id ℝ (Euc d))) z :=
    (hasFDerivAt_id (𝕜 := ℝ) z).const_sub x
  have hd : HasFDerivAt (fun y : Euc d => c * ρ (x-y))
      (c • (fderiv ℝ ρ (x-z)).comp (-(ContinuousLinearMap.id ℝ (Euc d)))) z :=
    ((hs.differentiable (by simp) (x-z)).hasFDerivAt.comp z hsub).const_mul c
  unfold partialDeriv
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.id_apply, map_neg, smul_eq_mul]
  ring

theorem mo_iterate_reflect_scaled (i : Fin d) (m : ℕ) (c : ℝ)
    (ρ : Euc d → ℝ) (hs : ContDiff ℝ ∞ ρ) (x : Euc d) :
    ContDiff ℝ ∞ ((partialDeriv i)^[m] ρ) ∧
      (partialDeriv i)^[m] (fun z => c * ρ (x-z)) =
      fun z => (c * (-1 : ℝ)^m) * ((partialDeriv i)^[m] ρ) (x-z) := by
  induction m with
  | zero => exact ⟨hs, by simp⟩
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    refine ⟨mo_partialDeriv_smooth i ih.1, ?_⟩
    rw [ih.2, mo_partialDeriv_reflect_scaled i _ _ ih.1 x]
    funext z
    rw [pow_succ]
    ring

theorem mo_fold_reflect_scaled (is : List (Fin d)) (α : Fin d → ℕ)
    (c : ℝ) (ρ : Euc d → ℝ) (hs : ContDiff ℝ ∞ ρ) (x : Euc d) :
    ContDiff ℝ ∞ (partialFold is α ρ) ∧
      partialFold is α (fun z => c * ρ (x-z)) =
      fun z => (c * (-1 : ℝ)^((is.map α).sum)) * partialFold is α ρ (x-z) := by
  induction is with
  | nil => exact ⟨hs, by simp [partialFold]⟩
  | cons i is ih =>
    obtain ⟨hsm,heq⟩ := ih
    obtain ⟨hsm',heq'⟩ := mo_iterate_reflect_scaled i (α i)
      (c * (-1 : ℝ)^((is.map α).sum)) (partialFold is α ρ) hsm x
    refine ⟨hsm', ?_⟩
    change (partialDeriv i)^[α i] (partialFold is α (fun z => c * ρ (x-z))) =
      fun z => (c * (-1 : ℝ)^(((i :: is).map α).sum)) *
        ((partialDeriv i)^[α i] (partialFold is α ρ)) (x-z)
    rw [heq, heq']
    funext z
    simp only [List.map_cons, List.sum_cons, pow_add]
    ring

theorem mo_partialIter_reflect (α : Fin d → ℕ)
    (ρ : Euc d → ℝ) (hs : ContDiff ℝ ∞ ρ) (x : Euc d) :
    partialIter α (fun z => ρ (x-z)) =
      fun z => (-1 : ℝ)^(∑ i : Fin d, α i) * partialIter α ρ (x-z) := by
  have hsum : ((List.finRange d).map α).sum = ∑ i : Fin d, α i := by
    rw [← List.ofFn_eq_map, List.sum_ofFn]
  simpa only [one_mul, hsum, partialIter_eq_partialFold] using
    (mo_fold_reflect_scaled (List.finRange d) α 1 ρ hs x).2

theorem mo_reflected_bump_support (n : ℕ) (x : Euc d) :
    tsupport (fun z => (sobolevBump (d := d) n).normed volume (x-z)) ⊆
      Metric.closedBall x (sobolevBump (d := d) n).rOut := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  have hm : x-z ∈ Function.support ((sobolevBump (d := d) n).normed volume) := hz
  rw [(sobolevBump (d := d) n).support_normed_eq (μ := volume)] at hm
  change dist (x-z) 0 < _ at hm
  rw [dist_zero_right] at hm
  change dist z x ≤ _
  rw [dist_comm, dist_eq_norm]
  exact hm.le

theorem mo_reflected_bump_buffer {V : Set (Euc d)} {δ : ℝ}
    (n : ℕ) {x : Euc d} (hx : x ∈ V)
    (hr : (sobolevBump (d := d) n).rOut ≤ δ) :
    tsupport (fun z => (sobolevBump (d := d) n).normed volume (x-z)) ⊆
      Metric.cthickening δ V := by
  intro z hz
  have hb := mo_reflected_bump_support n x hz
  exact Metric.mem_cthickening_of_dist_le z x δ V hx (hb.trans hr)

theorem mo_compact_buffer {V Ω : Set (Euc d)}
    (hV : IsCompact V) (hΩ : IsOpen Ω) (hsub : V ⊆ Ω) :
    ∃ δ > 0, IsCompact (Metric.cthickening δ V) ∧
      Metric.cthickening δ V ⊆ Ω ∧ V ⊆ Metric.cthickening δ V := by
  obtain ⟨δ,hδ,hK⟩ := hV.exists_cthickening_subset_open hΩ hsub
  exact ⟨δ,hδ,hV.cthickening,hK,Metric.self_subset_cthickening _⟩

end Mo152672.NativeSolution.Spine

namespace Mo152672.NativeSolution.Spine
open MeasureTheory Set Filter
open scoped ContDiff BigOperators

variable {d : ℕ}

/-! ## Weak derivative transport inside the compact buffer -/

theorem mo_buffered_weak_convolution
    {Ω K : Set (Euc d)} {u g ρ : Euc d → ℝ} (α : Fin d → ℕ)
    (hweak : HasWeakPartial Ω u g α)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hf : LocallyIntegrable (K.indicator u) volume)
    (hρc : HasCompactSupport ρ) (hρs : ContDiff ℝ ∞ ρ)
    (x : Euc d) (hbuf : tsupport (fun z => ρ (x-z)) ⊆ K) :
    partialIter α (moConv (K.indicator u) ρ) x =
      moConv (K.indicator g) ρ x := by
  -- Both the test and its ordered derivatives vanish outside K.
  let φ : Euc d → ℝ := fun z => ρ (x-z)
  have hφs : ContDiff ℝ ∞ φ :=
    hρs.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport φ := hK.of_isClosed_subset (isClosed_tsupport _) hbuf
  have hφD : tsupport (partialIter α φ) ⊆ K :=
    ((mo_partialIter_convolution α hf hφc hφs).2.2.1).trans hbuf
  have hw := hweak φ hφs hφc (hbuf.trans hKΩ)
  have hleft : (∫ z, g z * φ z) = ∫ z, K.indicator g z * φ z := by
    exact integral_congr_ae (Eventually.of_forall fun z =>
      (mo_indicator_test_mul hbuf g z).symm)
  have hright : (∫ z, u z * partialIter α φ z) =
      ∫ z, K.indicator u z * partialIter α φ z := by
    exact integral_congr_ae (Eventually.of_forall fun z =>
      (mo_indicator_test_mul hφD u z).symm)
  rw [hleft,hright] at hw
  have hreflect : partialIter α φ =
      fun z => (-1 : ℝ)^(∑ i : Fin d, α i) * partialIter α ρ (x-z) :=
    mo_partialIter_reflect α ρ hρs x
  let s : ℝ := (-1 : ℝ)^(∑ i : Fin d, α i)
  -- The sign from the weak identity cancels the sign from reflection.
  have hsign : s*s = 1 := by
    change (-1 : ℝ)^_ * (-1 : ℝ)^_ = 1
    rw [← mul_pow]
    norm_num
  have hscaled : (∫ z, K.indicator u z * partialIter α φ z) =
      s * ∫ z, K.indicator u z * partialIter α ρ (x-z) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    rw [hreflect]
    change K.indicator u z * (s * partialIter α ρ (x-z)) =
      s * (K.indicator u z * partialIter α ρ (x-z))
    ring
  rw [hscaled] at hw
  change (∫ z, K.indicator g z * φ z) =
    s * (s * ∫ z, K.indicator u z * partialIter α ρ (x-z)) at hw
  rw [← mul_assoc, hsign, one_mul] at hw
  rw [(mo_partialIter_convolution α hf hρc hρs).2.2.2]
  exact hw.symm

end Mo152672.NativeSolution.Spine

namespace Mo152672.NativeSolution.Spine

open MeasureTheory Set Filter
open scoped ENNReal

variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]
variable {μ : Measure X} {ν : Measure T}

/-! ## Bounds for probability averages -/

theorem mo_probability_average_enorm_le [IsProbabilityMeasure ν]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : T → ℝ}
    (hf : AEStronglyMeasurable f ν) :
    ‖∫ t, f t ∂ν‖ₑ ≤ eLpNorm f p ν := by
  calc
    _ ≤ ∫⁻ t, ‖f t‖ₑ ∂ν := enorm_integral_le_lintegral_enorm f
    _ = eLpNorm f 1 ν := eLpNorm_one_eq_lintegral_enorm.symm
    _ ≤ eLpNorm f p ν := eLpNorm_le_eLpNorm_of_exponent_le hp hf

private theorem mo_eLpNorm_rpow_eq {A : Type*} [MeasurableSpace A]
    (η : Measure A) (f : A → ℝ) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hpt : p ≠ ∞) :
    (eLpNorm f p η) ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂η := by
  rw [eLpNorm_eq_eLpNorm' hp0 hpt]
  exact (lintegral_rpow_enorm_eq_rpow_eLpNorm'
    (ENNReal.toReal_pos hp0 hpt)).symm

theorem mo_probability_average_product_rpow
    [SFinite μ] [IsProbabilityMeasure ν] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (F : X → T → ℝ) (hF : Measurable (Function.uncurry F)) :
    (eLpNorm (fun x => ∫ t, F x t ∂ν) p μ)^p.toReal ≤
      ∫⁻ t, (eLpNorm (fun x => F x t) p μ)^p.toReal ∂ν := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hpoint (x : X) :
      ‖∫ t, F x t ∂ν‖ₑ ≤ eLpNorm (F x) p ν := by
    apply mo_probability_average_enorm_le hp
    have hs : Measurable (F x) :=
      hF.comp (measurable_const.prodMk measurable_id)
    exact hs.aestronglyMeasurable
  have hMeas : AEMeasurable
      (Function.uncurry (fun x t => ‖F x t‖ₑ ^ p.toReal)) (μ.prod ν) :=
    ((ENNReal.continuous_rpow_const (y := p.toReal)).measurable.comp
      hF.enorm).aemeasurable
  rw [mo_eLpNorm_rpow_eq μ _ hp0 hpt]
  calc
    _ ≤ ∫⁻ x, (eLpNorm (F x) p ν)^p.toReal ∂μ :=
      lintegral_mono (fun x => ENNReal.rpow_le_rpow (hpoint x) hpos.le)
    _ = ∫⁻ x, ∫⁻ t, ‖F x t‖ₑ ^ p.toReal ∂ν ∂μ := by
      simp_rw [mo_eLpNorm_rpow_eq ν _ hp0 hpt]
    _ = ∫⁻ t, ∫⁻ x, ‖F x t‖ₑ ^ p.toReal ∂μ ∂ν :=
      lintegral_lintegral_swap hMeas
    _ = _ := by simp_rw [mo_eLpNorm_rpow_eq μ _ hp0 hpt]

theorem mo_probability_average_eLpNorm_le
    [SFinite μ] [IsProbabilityMeasure ν] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (F : X → T → ℝ) (hF : Measurable (Function.uncurry F))
    (ε : ℝ≥0∞)
    (hε : ∀ᵐ t ∂ν, eLpNorm (fun x => F x t) p μ ≤ ε) :
    eLpNorm (fun x => ∫ t, F x t ∂ν) p μ ≤ ε := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  apply (ENNReal.rpow_le_rpow_iff hpos).mp
  calc
    _ ≤ ∫⁻ t, (eLpNorm (fun x => F x t) p μ)^p.toReal ∂ν :=
      mo_probability_average_product_rpow hp hpt F hF
    _ ≤ ∫⁻ _ : T, ε^p.toReal ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hε] with t ht
      exact ENNReal.rpow_le_rpow ht hpos.le
    _ = _ := by simp

end Mo152672.NativeSolution.Spine

namespace Mo152672.NativeSolution.Spine
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d : ℕ}

/-! ## Translation error on shrinking supports -/

theorem mo_translate_error_tendsto {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (g : Euc d → ℝ) (hg : MemLp g p volume) :
    Tendsto (fun t : Euc d =>
      eLpNorm (fun x => g (x-t)-g x) p volume) (𝓝 0) (𝓝 0) := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  let G := hg.toLp g
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm
    (fun a : Euc d => lpTranslate (d := d) a G) g hg).mp
    (lpTranslate_tendsto_zero (d := d) hpt G)
  have he (a : Euc d) :
      eLpNorm (⇑(lpTranslate (d := d) a G)-g) p volume =
        eLpNorm (fun x => g (x+a)-g x) p volume := by
    apply eLpNorm_congr_ae
    have hm := measurePreserving_add_right (volume : Measure (Euc d)) a
    have hc := (Lp.coeFn_compMeasurePreserving G hm).trans
      (hm.quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp)
    filter_upwards [hc] with x hx
    change lpTranslate a G x-g x = g (x+a)-g x
    change (lpTranslate (d := d) a G) x = g (x+a) at hx
    rw [hx]
  have hplus : Tendsto (fun a : Euc d =>
      eLpNorm (fun x => g (x+a)-g x) p volume) (𝓝 0) (𝓝 0) := by
    exact ht.congr' (Eventually.of_forall he)
  have hneg : Tendsto (fun t : Euc d => -t) (𝓝 0) (𝓝 0) := by
    have h : Tendsto (fun t : Euc d => -t) (𝓝 (0 : Euc d))
        (𝓝 (-(0 : Euc d))) := continuous_neg.continuousAt
    simpa only [neg_zero] using h
  simpa only [Function.comp_def,sub_eq_add_neg] using hplus.comp hneg

theorem mo_probability_translation_error_tendsto
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (g : Euc d → ℝ) (hg : MemLp g p volume) (hgm : Measurable g)
    (ν : ℕ → Measure (Euc d)) (hν : ∀ n, IsProbabilityMeasure (ν n))
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hs : ∀ n, ∀ᵐ t ∂ν n, t ∈ Metric.ball 0 (r n)) :
    Tendsto (fun n => eLpNorm
      (fun x => ∫ t, g (x-t)-g x ∂ν n) p volume) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun n => ha.trans_le bot_le)
  · intro b hb
    obtain ⟨ε,hε,hεb⟩ := exists_between hb
    have hev := (mo_translate_error_tendsto hp hpt g hg).eventually
      (Iio_mem_nhds hε)
    obtain ⟨δ,hδ,hnear⟩ := Metric.mem_nhds_iff.mp hev
    filter_upwards [hr.eventually (Iio_mem_nhds hδ)] with n hn
    let : IsProbabilityMeasure (ν n) := hν n
    have hbound : ∀ᵐ t ∂ν n,
        eLpNorm (fun x => g (x-t)-g x) p volume ≤ ε := by
      filter_upwards [hs n] with t ht
      exact (hnear ((Metric.ball_subset_ball hn.le) ht)).le
    have hm : Measurable (Function.uncurry (fun x t : Euc d => g (x-t)-g x)) :=
      (hgm.comp (measurable_fst.sub measurable_snd)).sub (hgm.comp measurable_fst)
    exact (mo_probability_average_eLpNorm_le (μ := volume)
      (ν := ν n) hp hpt (fun x t => g (x-t)-g x) hm ε hbound).trans_lt hεb

noncomputable def sobolevBumpProbability (d : ℕ) (n : ℕ) : Measure (Euc d) :=
  (volume : Measure (Euc d)).withDensity
    (fun t => ENNReal.ofReal ((sobolevBump (d := d) n).normed volume t))

theorem sobolevBumpProbability_isProbability (d n : ℕ) :
    IsProbabilityMeasure (sobolevBumpProbability d n) := by
  constructor
  unfold sobolevBumpProbability
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((sobolevBump (d := d) n).integrable_normed (μ := volume))
    (Eventually.of_forall (fun t => (sobolevBump (d := d) n).nonneg_normed t))]
  rw [(sobolevBump (d := d) n).integral_normed]
  simp

theorem sobolevBumpProbability_support (d n : ℕ) :
    ∀ᵐ t ∂sobolevBumpProbability d n,
      t ∈ Metric.ball 0 (sobolevBump (d := d) n).rOut := by
  unfold sobolevBumpProbability
  apply (ae_withDensity_iff ((sobolevBump (d := d) n).continuous_normed
    (μ := volume)).measurable.ennreal_ofReal).mpr
  filter_upwards with t ht
  have hn : (sobolevBump (d := d) n).normed volume t ≠ 0 := by
    intro hz
    exact ht (by rw [hz]; simp)
  have hm : t ∈ Function.support ((sobolevBump (d := d) n).normed volume) := hn
  rwa [(sobolevBump (d := d) n).support_normed_eq (μ := volume)] at hm

theorem mo_normalized_bump_difference_tendsto {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (g : Euc d → ℝ) (hg : MemLp g p volume) (hgm : Measurable g) :
    Tendsto (fun n => eLpNorm (fun x =>
      ∫ t, g (x-t)-g x ∂sobolevBumpProbability d n) p volume) atTop (𝓝 0) :=
  mo_probability_translation_error_tendsto hp hpt g hg hgm
    (sobolevBumpProbability d) (sobolevBumpProbability_isProbability d)
    (fun n => (sobolevBump (d := d) n).rOut)
    (sobolevBump_radius_tendsto (d := d)) (sobolevBumpProbability_support d)

end Mo152672.NativeSolution.Spine

namespace Mo152672.NativeSolution.Spine
open MeasureTheory ContinuousLinearMap Set Filter
open scoped ENNReal Convolution Topology

variable {d : ℕ}

/-! ## From probability averages to convolution in Lᵖ -/

noncomputable def moBumpConv (g : Euc d → ℝ) (n : ℕ) : Euc d → ℝ :=
  g ⋆[lsmul ℝ ℝ, (volume : Measure (Euc d))] ((sobolevBump (d := d) n).normed volume)

theorem mo_probability_average_eq_convolution (g : Euc d → ℝ)
    (hg : LocallyIntegrable g volume) (n : ℕ) (x : Euc d) :
    (∫ t, g (x-t)-g x ∂sobolevBumpProbability d n) = moBumpConv g n x - g x := by
  let ρ := (sobolevBump (d := d) n).normed volume
  have hc : HasCompactSupport ρ := (sobolevBump (d := d) n).hasCompactSupport_normed
  have hcont : Continuous ρ := (sobolevBump (d := d) n).continuous_normed
  have hnon (t : Euc d) : 0 ≤ ρ t := (sobolevBump (d := d) n).nonneg_normed t
  have hi : Integrable ρ volume := (sobolevBump (d := d) n).integrable_normed
  have hm : (∫ t, ρ t ∂volume) = 1 := (sobolevBump (d := d) n).integral_normed
  have hprod : Integrable (fun z => g z * ρ (x-z)) volume :=
    hc.convolutionExists_right (L := lsmul ℝ ℝ) hg hcont x
  have hprod' : Integrable (fun t => g (x-t) * ρ t) volume := by
    simpa only [sub_sub_cancel] using hprod.comp_sub_left x
  have hconst : Integrable (fun t => g x * ρ t) volume := hi.const_mul (g x)
  have he : (∫ t, (g (x-t)-g x) ∂sobolevBumpProbability d n) =
      ∫ t, (g (x-t)-g x) * ρ t ∂volume := by
    change (∫ t, (g (x-t)-g x) ∂(volume.withDensity (fun t => ENNReal.ofReal (ρ t)))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hcont.measurable.ennreal_ofReal
      (Eventually.of_forall (fun t => ENNReal.ofReal_lt_top)) ]
    apply integral_congr_ae
    filter_upwards with t
    rw [ENNReal.toReal_ofReal (hnon t), smul_eq_mul, mul_comm]
  have hchange : (∫ t, g (x-t) * ρ t ∂volume) =
      ∫ z, g z * ρ (x-z) ∂volume := by
    simpa only [sub_sub_cancel] using
      (integral_sub_left_eq_self (fun z => g z * ρ (x-z)) volume x)
  rw [he]
  simp_rw [sub_mul]
  rw [integral_sub hprod' hconst, hchange, integral_const_mul, hm, mul_one]
  rfl

theorem mo_bump_convolution_error_tendsto_measurable {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (g : Euc d → ℝ) (hg : MemLp g p volume)
    (hgm : Measurable g) (hgl : LocallyIntegrable g volume) :
    Tendsto (fun n => eLpNorm (fun x => moBumpConv g n x - g x) p volume)
      atTop (𝓝 0) := by
  apply (mo_normalized_bump_difference_tendsto hp hpt g hg hgm).congr'
  exact Eventually.of_forall fun n => by
    apply congrArg (fun h => eLpNorm h p volume)
    funext x
    exact mo_probability_average_eq_convolution g hgl n x

theorem mo_bump_convolution_congr_ae {f g : Euc d → ℝ}
    (h : f =ᵐ[volume] g) (n : ℕ) (x : Euc d) :
    moBumpConv f n x = moBumpConv g n x := by
  unfold moBumpConv
  rw [convolution_def, convolution_def]
  apply integral_congr_ae
  filter_upwards [h] with z hz
  rw [hz]

theorem mo_bump_convolution_error_tendsto {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (g : Euc d → ℝ) (hg : MemLp g p volume)
    (hgl : LocallyIntegrable g volume) :
    Tendsto (fun n => eLpNorm (fun x => moBumpConv g n x - g x) p volume)
      atTop (𝓝 0) := by
  let g' := hg.aemeasurable.mk g
  have he : g =ᵐ[volume] g' := hg.aemeasurable.ae_eq_mk
  have hg' : MemLp g' p volume := (memLp_congr_ae he).mp hg
  have hl' : LocallyIntegrable g' volume := hgl.congr he
  apply (mo_bump_convolution_error_tendsto_measurable hp hpt g' hg'
    hg.aemeasurable.measurable_mk hl').congr'
  exact Eventually.of_forall fun n => by
    apply eLpNorm_congr_ae
    filter_upwards [he] with x hx
    rw [mo_bump_convolution_congr_ae he n x, hx]

end Mo152672.NativeSolution.Spine

namespace Mo152672.NativeSolution.Spine

open MeasureTheory
open Mo152672.NativeSolution
open scoped ENNReal

/-! ## Simultaneous approximation of all derivatives through order k -/

def DerivativeIndices (d k : ℕ) : Finset (Fin d → ℕ) :=
  (Finset.univ.image fun f : Fin d → Fin (k + 1) =>
    fun i => (f i).val).filter
      fun α => (∑ i : Fin d, α i) ≤ k

end Mo152672.NativeSolution.Spine

namespace Mo152672.NativeSolution.Spine

open Set

variable {d : ℕ}

/-! ## Compact exhaustion and the diagonal sequence -/

structure CompactExhaustion (Ω : Set (Euc d)) where
  carrier : ℕ → Set (Euc d)
  compact_carrier : ∀ n, IsCompact (carrier n)
  inside : ∀ n, carrier n ⊆ Ω
  monotone : Monotone carrier
  cofinal : ∀ V, IsCompact V → V ⊆ Ω →
    ∃ n, V ⊆ carrier n

end Mo152672.NativeSolution.Spine

namespace Mo152672.NativeSolution.Spine
open Mo152672.NativeSolution
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

variable {d : ℕ}

theorem compactExhaustion_of_open {Ω : Set (Euc d)} (hΩ : IsOpen Ω) :
    Nonempty (CompactExhaustion Ω) := by
  let : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  let K := _root_.CompactExhaustion.choice Ω
  refine ⟨{
    carrier := fun n => (Subtype.val : Ω → Euc d) '' K n
    compact_carrier := fun n => (K.isCompact n).image continuous_subtype_val
    inside := ?_
    monotone := ?_
    cofinal := ?_ }⟩
  · intro n x hx
    rcases hx with ⟨y,hy,rfl⟩
    exact y.property
  · intro m n h
    exact Set.image_mono (K.subset h)
  · intro V hV hinside
    have himage : (Subtype.val : Ω → Euc d) ''
        ((Subtype.val : Ω → Euc d) ⁻¹' V) = V := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x,hinside hx⟩,hx,rfl⟩
    have hVC : IsCompact ((Subtype.val : Ω → Euc d) ⁻¹' V) := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, himage]
      exact hV
    obtain ⟨n,hn⟩ := K.exists_superset_of_isCompact hVC
    refine ⟨n, ?_⟩
    intro x hx
    exact ⟨⟨x,hinside hx⟩, hn hx, rfl⟩

theorem mem_derivativeIndices (d k : ℕ) (α : Fin d → ℕ)
    (hα : (∑ i : Fin d, α i) ≤ k) : α ∈ DerivativeIndices d k := by
  classical
  have hb (i : Fin d) : α i ≤ k :=
    (Finset.single_le_sum (f := α) (fun j _ => Nat.zero_le (α j))
      (Finset.mem_univ i)).trans hα
  let f : Fin d → Fin (k+1) := fun i => ⟨α i, Nat.lt_succ_of_le (hb i)⟩
  unfold DerivativeIndices
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨f,Finset.mem_univ _,rfl⟩,hα⟩

theorem finite_common_scale {I : Type*} (S : Finset I)
    (F : I → ℕ → ℝ≥0∞)
    (hF : ∀ i ∈ S, Tendsto (F i) atTop (𝓝 0))
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ i ∈ S, F i n < ε := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨N,hN⟩ := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have ev := (hF a (Finset.mem_insert_self _ _)).eventually (Iio_mem_nhds hε)
    obtain ⟨M,hM⟩ := eventually_atTop.1 ev
    refine ⟨max N M, ?_⟩
    intro n hn i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hM n ((le_max_right _ _).trans hn)
    · exact hN n ((le_max_left _ _).trans hn) i hi

def LocalCompactApproximation (Ω : Set (Euc d)) (k : ℕ) (p : ℝ≥0∞)
    (D : (Fin d → ℕ) → Euc d → ℝ) : Prop :=
  ∀ V, IsCompact V → V ⊆ Ω → ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ f : Euc d → ℝ, ContDiff ℝ ∞ f ∧
      ∀ α : Fin d → ℕ, (∑ i, α i) ≤ k →
        eLpNorm (fun x => partialIter α f x - D α x) p (volume.restrict V) ≤ ε

theorem MO152672_DIAGONAL_FROM_LOCAL
    {Ω : Set (Euc d)} {k : ℕ} {p : ℝ≥0∞}
    {D : (Fin d → ℕ) → Euc d → ℝ}
    (hΩ : IsOpen Ω) (hlocal : LocalCompactApproximation Ω k p D) :
    ∃ f : ℕ → Euc d → ℝ, (∀ n, ContDiff ℝ ∞ (f n)) ∧
      ∀ V, IsCompact V → V ⊆ Ω →
        ∀ α : Fin d → ℕ, (∑ i, α i) ≤ k →
          Tendsto (fun n => eLpNorm
            (fun x => partialIter α (f n) x - D α x) p
            (volume.restrict V)) atTop (𝓝 0) := by
  classical
  obtain ⟨K⟩ := compactExhaustion_of_open hΩ
  let ε (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / ((n:ℝ)+1))
  have hε (n : ℕ) : 0 < ε n := by
    exact ENNReal.ofReal_pos.mpr (by positivity)
  choose f hf using fun n => hlocal (K.carrier n) (K.compact_carrier n)
    (K.inside n) (ε n) (hε n)
  refine ⟨f,fun n => (hf n).1,?_⟩
  intro V hV hVΩ α hα
  obtain ⟨N,hN⟩ := K.cofinal V hV hVΩ
  have he : Tendsto ε atTop (𝓝 0) := by
    simpa [ε, Function.comp_def] using (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds he (Eventually.of_forall (fun n => bot_le)) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono
    (hN.trans (K.monotone hn)) le_rfl)).trans ((hf n).2 α hα)

end Mo152672.NativeSolution.Spine

namespace Mo152672.NativeSolution.Spine
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology BigOperators

variable {d : ℕ}

/-! ## Local approximation by one common mollifier -/

theorem mo_compact_indicator_integrable {K : Set (Euc d)} {p : ℝ≥0∞}
    {g : Euc d → ℝ} (hK : IsCompact K) (hp : 1 ≤ p)
    (hg : MemLp g p (volume.restrict K)) :
    MemLp (K.indicator g) p volume ∧ Integrable (K.indicator g) volume := by
  let : IsFiniteMeasure ((volume : Measure (Euc d)).restrict K) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hK.measure_lt_top
  exact ⟨(memLp_indicator_iff_restrict hK.measurableSet).mpr hg,
    (integrable_indicator_iff hK.measurableSet).mpr (hg.integrable hp)⟩

theorem MO152672_LOCAL_FROM_BUFFER
    {Ω : Set (Euc d)} {k : ℕ} {p : ℝ≥0∞}
    {u : Euc d → ℝ} {D : (Fin d → ℕ) → Euc d → ℝ}
    (hΩ : IsOpen Ω) (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (hSob : InWkpLoc Ω k p u D) :
    LocalCompactApproximation Ω k p D := by
  classical
  intro V hV hVΩ ε hε
  obtain ⟨δ,hδ,hKc,hKΩ,hVK⟩ := mo_compact_buffer hV hΩ hVΩ
  let K := Metric.cthickening δ V
  have hD (α : Fin d → ℕ) (hα : (∑ i, α i) ≤ k) :
      MemLp (K.indicator (D α)) p volume ∧ Integrable (K.indicator (D α)) volume :=
    mo_compact_indicator_integrable hKc hp ((hSob.2 α hα).2 K hKc hKΩ)
  have hu : Integrable (K.indicator u) volume := by
    rw [← hSob.1]
    exact (hD 0 (by simp)).2
  let F (α : Fin d → ℕ) (n : ℕ) : ℝ≥0∞ :=
    eLpNorm (fun x => moBumpConv (K.indicator (D α)) n x -
      K.indicator (D α) x) p volume
  have hF (α : Fin d → ℕ) (hα : α ∈ DerivativeIndices d k) :
      Tendsto (F α) atTop (𝓝 0) := by
    have hα' : (∑ i : Fin d, α i) ≤ k :=
      (Finset.mem_filter.mp hα).2
    exact mo_bump_convolution_error_tendsto hp hpt _ (hD α hα').1
      (hD α hα').2.locallyIntegrable
  obtain ⟨N,hN⟩ := finite_common_scale (DerivativeIndices d k) F hF ε hε
  have hev := (sobolevBump_radius_tendsto (d := d)).eventually (Iio_mem_nhds hδ)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hev
  -- N controls every derivative error. M keeps the tests inside K.
  let n := max N M
  have hr : (sobolevBump (d := d) n).rOut ≤ δ := (hM n (le_max_right _ _)).le
  let ρ := (sobolevBump (d := d) n).normed volume
  have hρc : HasCompactSupport ρ := (sobolevBump (d := d) n).hasCompactSupport_normed
  have hρs : ContDiff ℝ ∞ ρ := (sobolevBump (d := d) n).contDiff_normed
  refine ⟨moBumpConv (K.indicator u) n,
    smoothConvolutionRight hρc hu.locallyIntegrable hρs, ?_⟩
  intro α hα
  have hEq : ∀ x ∈ V,
      partialIter α (moBumpConv (K.indicator u) n) x - D α x =
        moBumpConv (K.indicator (D α)) n x - K.indicator (D α) x := by
    intro x hx
    have htrans := mo_buffered_weak_convolution α (hSob.2 α hα).1
      hKc hKΩ hu.locallyIntegrable hρc hρs x
      (mo_reflected_bump_buffer n hx hr)
    change partialIter α (moConv (K.indicator u) ρ) x - D α x =
      moConv (K.indicator (D α)) ρ x - K.indicator (D α) x
    rw [htrans, Set.indicator_of_mem (hVK hx)]
  calc
    _ = eLpNorm (fun x => moBumpConv (K.indicator (D α)) n x -
      K.indicator (D α) x) p (volume.restrict V) := by
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
      exact hEq x hx
    _ ≤ F α n := eLpNorm_restrict_le _ _ _ _
    _ ≤ ε := (hN n (le_max_left _ _) α (mem_derivativeIndices d k α hα)).le

end Mo152672.NativeSolution.Spine

namespace Mo152672.NativeSolution

open MeasureTheory
open scoped ENNReal ContDiff

/-- A single globally smooth sequence gives local Sobolev convergence on every compact. -/
theorem smooth_approximation :
    ∀ (d k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (p : ℝ≥0∞),
      IsOpen Ω → 1 ≤ p → p ≠ ⊤ →
      ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ)
        (D : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ),
        InWkpLoc Ω k p u D →
        ∃ u_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
          (∀ n, ContDiff ℝ ∞ (u_seq n)) ∧
          ∀ V : Set (EuclideanSpace ℝ (Fin d)), IsCompact V → V ⊆ Ω →
            ∀ α : Fin d → ℕ, ∑ i : Fin d, α i ≤ k →
              Filter.Tendsto
                (fun n => eLpNorm (fun x => partialIter α (u_seq n) x - D α x) p
                  (volume.restrict V))
                Filter.atTop (nhds 0) := by
  intro d k Ω p hΩ hp hpt u D hSob
  exact Spine.MO152672_DIAGONAL_FROM_LOCAL hΩ
    (Spine.MO152672_LOCAL_FROM_BUFFER hΩ hp hpt hSob)

end Mo152672.NativeSolution

#print axioms Mo152672.NativeSolution.smooth_approximation
