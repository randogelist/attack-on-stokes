import QFASafeH1Restart.Endpoint
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import MethbokeAddon.QuasiFeffermanA.H1Spectral
import MethbokeAddon.QuasiFeffermanA.H1FourierReverse
import MethbokeAddon.QuasiFeffermanA.LeraySolenoidal
import MethbokeAddon.QuasiFeffermanA.RealFourier
import QFALC005.Density
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

set_option autoImplicit false

namespace MethbokeAddon.QuasiFeffermanA

open Filter FourierTransform MeasureTheory QFA.Representation QFA.Endpoints.Restart
open scoped BigOperators ENNReal FourierTransform NNReal Topology

/-- On Euclidean space of dimension `d`, the compact-support Sobolev
estimate uses the conjugate exponent satisfying `1/q = 1/p - 1/d`. -/
theorem euclidean_compact_support_sobolev {d : ℕ} (hd : 0 < d)
    {p q : ℝ≥0} (hp : 1 ≤ p) (hq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - (d : ℝ)⁻¹)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    eLpNorm f q volume ≤
      SNormLESNormFDerivOfEqConst (EuclideanSpace ℝ (Fin d))
        (volume : Measure (EuclideanSpace ℝ (Fin d))) p *
        eLpNorm (fderiv ℝ f) p volume := by
  apply eLpNorm_le_eLpNorm_fderiv_of_eq
    (volume : Measure (EuclideanSpace ℝ (Fin d))) hf hs hp
  · simpa [finrank_euclideanSpace] using hd
  · simpa [finrank_euclideanSpace] using hq

/-- The Euclidean Sobolev estimate for smooth compactly supported vector
fields in the physical whole-space carrier. -/
theorem compact_support_eLpNorm_six_le (f : Space → Space)
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    eLpNorm f 6 volume ≤
      SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 *
        eLpNorm (fderiv ℝ f) 2 volume := by
  apply eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure Space) hf hs
      (p := 2) (p' := 6)
  · norm_num
  · norm_num [Space, QFA.Endpoints.Agmon.Space, finrank_euclideanSpace]
  · norm_num [Space, QFA.Endpoints.Agmon.Space, finrank_euclideanSpace]

/-- Pass the compact-support Sobolev estimate to the almost-everywhere limit
of approximants whose derivative norms converge. -/
theorem eLpNorm_six_le_of_smooth_approximation
    {f : Space → Space} {g : ℕ → Space → Space} {A : ℕ → ℝ≥0∞} {B : ℝ≥0∞}
    (hsmooth : ∀ n, ContDiff ℝ 1 (g n))
    (hcompact : ∀ n, HasCompactSupport (g n))
    (hpoint : ∀ᵐ x ∂(volume : Measure Space), Tendsto (fun n => g n x) atTop (𝓝 (f x)))
    (hupper : ∀ n, eLpNorm (fderiv ℝ (g n)) 2 volume ≤ A n)
    (hgrad : Tendsto A atTop (𝓝 B)) :
    eLpNorm f 6 volume ≤ SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 * B := by
  let C := (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 : ℝ≥0∞)
  let F : ℕ → Space → ℝ≥0∞ := fun n x => ‖g n x‖ₑ ^ (6 : ℝ)
  have heq : (fun x => liminf (fun n => F n x) atTop) =ᵐ[volume]
      (fun x => ‖f x‖ₑ ^ (6 : ℝ)) := by
    filter_upwards [hpoint] with x hx
    exact ((ENNReal.continuous_rpow_const (y := 6)).continuousAt.tendsto.comp
      hx.enorm).liminf_eq
  have hfatou := lintegral_liminf_le (μ := (volume : Measure Space))
    (f := F) (u := atTop) (fun n => ((hsmooth n).continuous.measurable.enorm).pow_const _)
  rw [lintegral_congr_ae heq] at hfatou
  have hnorm (v : Space → Space) :
      (∫⁻ x, ‖v x‖ₑ ^ (6 : ℝ) ∂volume) = eLpNorm v 6 volume ^ (6 : ℝ) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num : (6 : ℝ≥0∞) ≠ 0)
      (by norm_num : (6 : ℝ≥0∞) ≠ ⊤)]
    simpa using lintegral_rpow_enorm_eq_rpow_eLpNorm' (f := v)
      (μ := (volume : Measure Space)) (show (0 : ℝ) < 6 by norm_num)
  have hbound (n : ℕ) : (∫⁻ x, F n x ∂volume) ≤
      (C * A n) ^ (6 : ℝ) := by
    change (∫⁻ x, ‖g n x‖ₑ ^ (6 : ℝ) ∂volume) ≤ _
    rw [hnorm]
    exact ENNReal.rpow_le_rpow
      ((compact_support_eLpNorm_six_le (g n) (hsmooth n) (hcompact n)).trans
        (by gcongr; exact hupper n)) (by norm_num)
  have hC : C ≠ ⊤ := ENNReal.coe_ne_top
  have hmul := (ENNReal.continuous_const_mul hC).continuousAt.tendsto.comp hgrad
  have hlimit : Tendsto (fun n => (C * A n) ^ (6 : ℝ))
      atTop (𝓝 ((C * B) ^ (6 : ℝ))) :=
    ENNReal.continuous_rpow_const.continuousAt.tendsto.comp hmul
  rw [hnorm] at hfatou
  exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 6)).mp
    (hfatou.trans ((liminf_le_liminf (Eventually.of_forall hbound)).trans_eq hlimit.liminf_eq))

/-- Strong L² approximation of the velocity supplies the almost-everywhere
subsequence needed for the Sobolev estimate. -/
theorem eLpNorm_six_le_of_L2_smooth_approximation
    {f : Space → Space} {g : ℕ → Space → Space} {A : ℕ → ℝ≥0∞} {B : ℝ≥0∞}
    (hf : AEStronglyMeasurable f volume)
    (hsmooth : ∀ n, ContDiff ℝ 1 (g n))
    (hcompact : ∀ n, HasCompactSupport (g n))
    (hL2 : Tendsto (fun n => eLpNorm (g n - f) 2 volume) atTop (𝓝 0))
    (hupper : ∀ n, eLpNorm (fderiv ℝ (g n)) 2 volume ≤ A n)
    (hgrad : Tendsto A atTop (𝓝 B)) :
    eLpNorm f 6 volume ≤ SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 * B := by
  have hm := tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (fun n => (hsmooth n).continuous.aestronglyMeasurable) hf hL2
  obtain ⟨ns, hns, hae⟩ := hm.exists_seq_tendsto_ae
  exact eLpNorm_six_le_of_smooth_approximation
    (fun n => hsmooth (ns n)) (fun n => hcompact (ns n)) hae
    (fun n => hupper (ns n)) (hgrad.comp hns.tendsto_atTop)

/-- Bound the operator norm of a derivative by the sum of its coordinate
derivative norms. This relates the Sobolev estimate to coordinate gradients. -/
theorem derivative_opNorm_le_sum_coordinate (L : Space →L[ℝ] Space) :
    ‖L‖ ≤ ∑ j : Fin 3, ‖L (coordinateVector j)‖ := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hb (j : Fin 3) : b j = coordinateVector j := EuclideanSpace.basisFun_apply (Fin 3) Real j
  apply L.opNorm_le_bound (Finset.sum_nonneg fun j _ => norm_nonneg _)
  intro x
  have hx : (∑ j : Fin 3, (b.repr x j) • b j) = x := b.sum_repr x
  calc
    ‖L x‖ = ‖∑ j : Fin 3, (b.repr x j) • L (b j)‖ := by
      conv_lhs => rw [← hx, map_sum]
      simp only [map_smul]
    _ ≤ ∑ j : Fin 3, ‖(b.repr x j) • L (b j)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin 3, ‖L (coordinateVector j)‖ * ‖x‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, hb j, mul_comm ‖L (coordinateVector j)‖]
      gcongr
      have h := norm_inner_le_norm (𝕜 := ℝ) (b j) x
      rw [show inner ℝ (b j) x = b.repr x j from EuclideanSpace.basisFun_inner (Fin 3) Real x j,
        b.orthonormal.norm_eq_one j, one_mul] at h
      exact h
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- Use coordinate derivative norms in the whole-space approximation estimate.
The right-hand side is the sum of their limiting norms. -/
theorem eLpNorm_six_le_of_coordinate_approximation
    {f : Space → Space} {g : ℕ → Space → Space} {B : Fin 3 → ℝ≥0∞}
    (hf : AEStronglyMeasurable f volume)
    (hsmooth : ∀ n, ContDiff ℝ 1 (g n))
    (hcompact : ∀ n, HasCompactSupport (g n))
    (hL2 : Tendsto (fun n => eLpNorm (g n - f) 2 volume) atTop (𝓝 0))
    (hcoord : ∀ j, Tendsto
      (fun n => eLpNorm (fun x => fderiv ℝ (g n) x (coordinateVector j)) 2 volume)
      atTop (𝓝 (B j))) :
    eLpNorm f 6 volume ≤ SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 *
      ∑ j, B j := by
  let D (n : ℕ) (j : Fin 3) (x : Space) := ‖fderiv ℝ (g n) x (coordinateVector j)‖
  have hD (n : ℕ) (j : Fin 3) : Continuous (D n j) :=
    (((hsmooth n).continuous_fderiv (by norm_num)).clm_apply continuous_const).norm
  refine eLpNorm_six_le_of_L2_smooth_approximation (A := fun n => Finset.univ.sum (fun j => eLpNorm (fun x => fderiv Real (g n) x (coordinateVector j)) 2 volume)) hf hsmooth hcompact hL2 ?_ ?_
  · intro n
    calc
      eLpNorm (fderiv ℝ (g n)) 2 volume ≤ eLpNorm (∑ j, D n j) 2 volume :=
        eLpNorm_mono_real (fun x => by
          simpa only [Finset.sum_apply] using derivative_opNorm_le_sum_coordinate (fderiv ℝ (g n) x))
      _ ≤ ∑ j, eLpNorm (D n j) 2 volume :=
        eLpNorm_sum_le (fun j _ => (hD n j).aestronglyMeasurable) (by norm_num)
      _ = ∑ j, eLpNorm (fun x => fderiv ℝ (g n) x (coordinateVector j)) 2 volume := by
        simp only [D, eLpNorm_norm]
  · exact tendsto_finset_sum _ (fun j _ => hcoord j)

/-- Strong approximation of the physical velocity and each gradient field
gives the Sobolev bound directly in terms of the physical gradient norms. -/
theorem physical_eLpNorm_six_le_of_gradient_approximation
    {u : SpatialL2} {G : Fin 3 → SpatialL2} {g : ℕ → Space → Space}
    (hsmooth : ∀ n, ContDiff ℝ 1 (g n))
    (hcompact : ∀ n, HasCompactSupport (g n))
    (hvelocity : Tendsto (fun n => eLpNorm (g n - ⇑u) 2 volume) atTop (𝓝 0))
    (hgradient : ∀ j, Tendsto
      (fun n => eLpNorm ((fun x => fderiv ℝ (g n) x (coordinateVector j)) - ⇑(G j)) 2 volume)
      atTop (𝓝 0)) :
    eLpNorm u 6 volume ≤ SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 *
      ∑ j, ‖G j‖ₑ := by
  refine eLpNorm_six_le_of_coordinate_approximation
    (Lp.aestronglyMeasurable u) hsmooth hcompact hvelocity ?_
  intro j
  let d (n : ℕ) (x : Space) := fderiv ℝ (g n) x (coordinateVector j)
  have hd (n : ℕ) : MemLp (d n) 2 volume := by
    refine Continuous.memLp_of_hasCompactSupport ?_ ((hcompact n).fderiv_apply Real (coordinateVector j))
    exact ((hsmooth n).continuous_fderiv (by norm_num)).clm_apply continuous_const
  let v (n : ℕ) : SpatialL2 := (hd n).toLp (d n)
  have hcoe (n : ℕ) : ⇑(v n) =ᵐ[volume] d n := (hd n).coeFn_toLp
  have hedist (n : ℕ) : edist (v n) (G j) = eLpNorm (d n - ⇑(G j)) 2 volume := by
    rw [Lp.edist_def]
    apply eLpNorm_congr_ae
    filter_upwards [hcoe n] with x hx
    exact congrArg (fun z : Space => z - G j x) hx
  have hv : Tendsto v atTop (𝓝 (G j)) := by
    apply tendsto_iff_edist_tendsto_0.mpr
    simpa only [hedist] using hgradient j
  have hnorm (n : ℕ) : ‖v n‖ₑ = eLpNorm (d n) 2 volume :=
    (Lp.enorm_def _).trans (eLpNorm_congr_ae (hcoe n))
  simpa only [hnorm] using hv.enorm

set_option maxHeartbeats 600000 in
/-- Compactly supported Schwartz fields approximate a given Schwartz field
in both velocity and each coordinate derivative in physical L². -/
theorem schwartz_exists_compact_graph_approximation
    (f : SchwartzMap Space Space) :
    ∃ g : ℕ → SchwartzMap Space Space,
      (∀ n, HasCompactSupport (g n : Space → Space)) ∧
      Tendsto (fun n => eLpNorm ((⇑(g n)) - ⇑f) 2 volume) atTop (𝓝 0) ∧
      ∀ j : Fin 3, Tendsto (fun n =>
        eLpNorm ((fun x => fderiv ℝ (g n) x (coordinateVector j)) -
          (fun x => fderiv ℝ f x (coordinateVector j))) 2 volume) atTop (𝓝 0) := by
  obtain ⟨g, hg, hlim⟩ := mem_closure_iff_seq_limit.mp
    (SchwartzMap.qfa_dense_hasCompactSupport f)
  have hL2 {a : SchwartzMap Space Space} {s : ℕ → SchwartzMap Space Space}
      (hs : Tendsto s atTop (𝓝 a)) :
      Tendsto (fun n => eLpNorm ((⇑(s n)) - ⇑a) 2 volume) atTop (𝓝 0) := by
    have ht : Tendsto (fun n => (s n).toLp 2 volume) atTop (𝓝 (a.toLp 2 volume)) :=
      SchwartzMap.continuous_toLp.continuousAt.tendsto.comp hs
    have h := tendsto_iff_edist_tendsto_0.mp ht
    have heq (n : ℕ) : edist ((s n).toLp 2 volume) (a.toLp 2 volume) =
        eLpNorm ((⇑(s n)) - ⇑a) 2 volume := by
      rw [Lp.edist_def]
      apply eLpNorm_congr_ae
      filter_upwards [SchwartzMap.coeFn_toLp (s n) 2 (volume : Measure Space),
        SchwartzMap.coeFn_toLp a 2 (volume : Measure Space)] with x hx hy
      simpa only [Pi.sub_apply] using congrArg₂ (· - ·) hx hy
    simpa only [heq] using h
  refine ⟨g, hg, hL2 hlim, ?_⟩
  intro j
  let K : SchwartzMap Space Space → SchwartzMap Space Space :=
    LineDeriv.lineDerivOp (coordinateVector j)
  have hc : Continuous K := LineDeriv.continuous_lineDerivOp (coordinateVector j)
  have hd : Tendsto (fun n => K (g n)) atTop (𝓝 (K f)) :=
    hc.continuousAt.tendsto.comp hlim
  have heq (w : SchwartzMap Space Space) :
      ⇑(K w) = fun x => fderiv ℝ w x (coordinateVector j) :=
    funext (SchwartzMap.lineDerivOp_apply_eq_fderiv (coordinateVector j) w)
  simpa only [heq] using hL2 hd

/-- Whole-space Sobolev bound for Schwartz fields, with the three
coordinate derivative norms on the right. -/
theorem schwartz_eLpNorm_six_le (f : SchwartzMap Space Space) :
    eLpNorm f 6 volume ≤ SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 *
      ∑ j : Fin 3, eLpNorm (fun x => fderiv ℝ f x (coordinateVector j)) 2 volume := by
  obtain ⟨g, hcompact, hvelocity, hgrad⟩ := schwartz_exists_compact_graph_approximation f
  let u : SpatialL2 := f.toLp 2 volume
  let G (j : Fin 3) : SpatialL2 :=
    (LineDeriv.lineDerivOp (coordinateVector j) f : SchwartzMap Space Space).toLp 2 volume
  have hu : ⇑u =ᵐ[volume] (f : Space → Space) := f.coeFn_toLp 2 volume
  have hG (j : Fin 3) : ⇑(G j) =ᵐ[volume] fun x => fderiv ℝ f x (coordinateVector j) := by
    have h := (LineDeriv.lineDerivOp (coordinateVector j) f : SchwartzMap Space Space)
      |>.coeFn_toLp 2 (volume : Measure Space)
    filter_upwards [h] with x hx
    exact hx.trans (SchwartzMap.lineDerivOp_apply_eq_fderiv (coordinateVector j) f x)
  have heq (k : Space → Space) {a b : Space → Space} (h : a =ᵐ[volume] b) :
      eLpNorm (k - a) 2 volume = eLpNorm (k - b) 2 volume :=
    eLpNorm_congr_ae (h.mono fun x hx => congrArg (fun y => k x - y) hx)
  have h := physical_eLpNorm_six_le_of_gradient_approximation (u := u) (G := G)
    (g := fun n => g n) (fun n => (g n).smooth 1) hcompact
    (by simpa only [heq _ hu] using hvelocity)
    (fun j => by simpa only [heq _ (hG j)] using hgrad j)
  rw [eLpNorm_congr_ae hu] at h
  have hnorm (j : Fin 3) : ‖G j‖ₑ =
      eLpNorm (fun x => fderiv ℝ f x (coordinateVector j)) 2 volume :=
    (Lp.enorm_def _).trans (eLpNorm_congr_ae (hG j))
  simpa only [hnorm] using h

/-- Extend the Schwartz Sobolev estimate to the closure of the Schwartz
velocity and coordinate derivative graph in physical L². -/
theorem physical_eLpNorm_six_le_of_schwartz_graph_limit
    {u : SpatialL2} {G : Fin 3 → SpatialL2} {f : ℕ → SchwartzMap Space Space}
    (hu : Tendsto (fun n => (f n).toLp 2 volume) atTop (𝓝 u))
    (hG : ∀ j, Tendsto (fun n =>
      (LineDeriv.lineDerivOp (coordinateVector j) (f n) :
        SchwartzMap Space Space).toLp 2 volume) atTop (𝓝 (G j))) :
    eLpNorm u 6 volume ≤ SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 *
      ∑ j, ‖G j‖ₑ := by
  let C := (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 : ℝ≥0∞)
  let A (n : ℕ) (j : Fin 3) : SpatialL2 :=
    (LineDeriv.lineDerivOp (coordinateVector j) (f n) : SchwartzMap Space Space).toLp 2 volume
  have hb (n : ℕ) : eLpNorm (fun x => (f n).toLp 2 volume x) 6 volume ≤
      C * ∑ j, ‖A n j‖ₑ := by
    have hc (j : Fin 3) : ‖A n j‖ₑ =
        eLpNorm (fun x => fderiv ℝ (f n) x (coordinateVector j)) 2 volume := by
      rw [show ‖A n j‖ₑ = eLpNorm (A n j) 2 volume from Lp.enorm_def _]
      apply eLpNorm_congr_ae
      have h := (LineDeriv.lineDerivOp (coordinateVector j) (f n) : SchwartzMap Space Space)
        |>.coeFn_toLp 2 (volume : Measure Space)
      filter_upwards [h] with x hx
      exact hx.trans (SchwartzMap.lineDerivOp_apply_eq_fderiv (coordinateVector j) (f n) x)
    rw [eLpNorm_congr_ae ((f n).coeFn_toLp 2 (volume : Measure Space))]
    simpa only [hc] using schwartz_eLpNorm_six_le (f n)
  have hc : C ≠ ⊤ := ENNReal.coe_ne_top
  have hlim : Tendsto (fun n => C * ∑ j, ‖A n j‖ₑ) atTop (𝓝 (C * ∑ j, ‖G j‖ₑ)) :=
    (ENNReal.continuous_const_mul hc).continuousAt.tendsto.comp
      (tendsto_finset_sum _ (fun j _ => (hG j).enorm))
  by_contra hn
  obtain ⟨d, hd, hu'⟩ := exists_between (lt_of_not_ge hn)
  have hbound : ∀ᶠ n in atTop, eLpNorm (fun x => (f n).toLp 2 volume x) 6 volume ≤ d := by
    filter_upwards [hlim.eventually (gt_mem_nhds hd)] with n hnd
    exact (hb n).trans hnd.le
  exact (not_le_of_gt hu') (eLpNorm_le_of_tendstoInMeasure hbound
    (tendstoInMeasure_of_tendsto_Lp hu)
    (fun n => Lp.aestronglyMeasurable ((f n).toLp 2 volume)))

/-- The native weak gradient gives a square-integrable Fourier transform
after multiplication by the weight that measures one derivative. -/
theorem memLp_weighted_fourier_of_weak_gradient
    {u : SpatialL2} {G : Fin 3 → SpatialL2} (hG : SpatialWeakGradient u G) :
    MemLp (fun ξ : Space => Real.sqrt (1 + ‖ξ‖ ^ 2) •
      (𝓕 (QFA.Endpoints.Representation.complexifyL2 u) : QFA.Endpoints.Agmon.ComplexL2) ξ) 2 volume := by
  let v : QFA.Endpoints.Agmon.ComplexL2 := 𝓕 (QFA.Endpoints.Representation.complexifyL2 u)
  have hw : Continuous (fun ξ : Space => Real.sqrt (1 + ‖ξ‖ ^ 2)) := by fun_prop
  refine (memLp_two_iff_integrable_sq_norm
    (hw.aestronglyMeasurable.smul (Lp.aestronglyMeasurable v))).mpr ?_
  have hi := (H1Spectral.integrable_fourier_energy u).add
    (H1Spectral.integrable_fourier_weighted hG)
  refine hi.congr (Eventually.of_forall fun ξ => ?_)
  change ‖v ξ‖ ^ 2 + ‖ξ‖ ^ 2 * ‖v ξ‖ ^ 2 =
    ‖Real.sqrt (1 + ‖ξ‖ ^ 2) • v ξ‖ ^ 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity)]
  ring

/-- Dividing by the one-derivative weight bounds each Fourier coordinate
multiplier uniformly by one. -/
theorem abs_coordinate_div_sqrt_one_add_norm_sq_le (ξ : Space) (j : Fin 3) :
    |inner ℝ ξ (coordinateVector j) / Real.sqrt (1 + ‖ξ‖ ^ 2)| ≤ 1 := by
  have hb : ‖coordinateVector j‖ = 1 := by
    change ‖EuclideanSpace.single j (1 : ℝ)‖ = 1
    simp
  have hc := norm_inner_le_norm (𝕜 := ℝ) ξ (coordinateVector j)
  rw [hb, mul_one, Real.norm_eq_abs] at hc
  have hs : 0 < Real.sqrt (1 + ‖ξ‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, one_mul]
  apply hc.trans
  nlinarith [Real.sq_sqrt (show 0 ≤ 1 + ‖ξ‖ ^ 2 by positivity), norm_nonneg ξ]

/-- Dividing a frequency-side Schwartz field by the one-derivative
weight stays in Schwartz space. -/
noncomputable def schwartzDivideFourierWeight
    (f : SchwartzMap Space QFA.Endpoints.Agmon.ComplexVector) :
    SchwartzMap Space QFA.Endpoints.Agmon.ComplexVector :=
  SchwartzMap.smulLeftCLM QFA.Endpoints.Agmon.ComplexVector
    (fun ξ : Space => (1 + ‖ξ‖ ^ 2) ^ (-(1 / 2) : ℝ)) f

theorem schwartzDivideFourierWeight_apply
    (f : SchwartzMap Space QFA.Endpoints.Agmon.ComplexVector) (ξ : Space) :
    schwartzDivideFourierWeight f ξ = (Real.sqrt (1 + ‖ξ‖ ^ 2))⁻¹ • f ξ := by
  rw [schwartzDivideFourierWeight, SchwartzMap.smulLeftCLM_apply
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow Space (-(1 / 2) : ℝ))]
  have h : 0 ≤ 1 + ‖ξ‖ ^ 2 := by positivity
  simp only [Real.sqrt_eq_rpow, Real.rpow_neg h]

/-- Division by the weight is a contraction for the pointwise vector norm. -/
theorem norm_schwartzDivideFourierWeight_le
    (f : SchwartzMap Space QFA.Endpoints.Agmon.ComplexVector) (ξ : Space) :
    ‖schwartzDivideFourierWeight f ξ‖ ≤ ‖f ξ‖ := by
  have h : 1 ≤ Real.sqrt (1 + ‖ξ‖ ^ 2) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + ‖ξ‖ ^ 2 by positivity)
  rw [schwartzDivideFourierWeight_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h) (norm_nonneg (f ξ))

/-- Approximation error in the weighted Fourier field bounds the error
after removing the weight, both for the velocity and for each coordinate. -/
theorem fourier_weight_approximation_error
    (f : SchwartzMap Space QFA.Endpoints.Agmon.ComplexVector)
    (v : Space → QFA.Endpoints.Agmon.ComplexVector) :
    eLpNorm (fun ξ => schwartzDivideFourierWeight f ξ - v ξ) 2 volume ≤
      eLpNorm (fun ξ => f ξ - Real.sqrt (1 + ‖ξ‖ ^ 2) • v ξ) 2 volume ∧
    ∀ j : Fin 3,
      eLpNorm (fun ξ => (inner ℝ ξ (coordinateVector j)) •
        (schwartzDivideFourierWeight f ξ - v ξ)) 2 volume ≤
        eLpNorm (fun ξ => f ξ - Real.sqrt (1 + ‖ξ‖ ^ 2) • v ξ) 2 volume := by
  let w (ξ : Space) := Real.sqrt (1 + ‖ξ‖ ^ 2)
  have hw (ξ : Space) : 1 ≤ w ξ := by
    simpa [w] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + ‖ξ‖ ^ 2 by positivity)
  have heq (ξ : Space) : schwartzDivideFourierWeight f ξ - v ξ =
      (w ξ)⁻¹ • (f ξ - w ξ • v ξ) := by
    rw [schwartzDivideFourierWeight_apply, smul_sub, smul_smul,
      inv_mul_cancel₀ (ne_of_gt (zero_lt_one.trans_le (hw ξ))), one_smul]
  constructor
  · apply eLpNorm_mono
    intro ξ
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (hw ξ))
  · intro j
    apply eLpNorm_mono
    intro ξ
    rw [heq, smul_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (by simpa only [div_eq_mul_inv, w] using abs_coordinate_div_sqrt_one_add_norm_sq_le ξ j)

/-- Approximate the Fourier transform of a physical weak-gradient field by
Schwartz fields in velocity and all three frequency coordinates. -/
theorem exists_schwartz_fourier_approximation
    {u : SpatialL2} {G : Fin 3 → SpatialL2} (hG : SpatialWeakGradient u G) :
    let v : QFA.Endpoints.Agmon.ComplexL2 := 𝓕 (QFA.Endpoints.Representation.complexifyL2 u)
    ∃ f : ℕ → SchwartzMap Space QFA.Endpoints.Agmon.ComplexVector,
      Tendsto (fun n => eLpNorm (fun ξ => f n ξ - v ξ) 2 volume) atTop (𝓝 0) ∧
      ∀ j : Fin 3, Tendsto (fun n => eLpNorm (fun ξ =>
        (inner ℝ ξ (coordinateVector j)) • (f n ξ - v ξ)) 2 volume) atTop (𝓝 0) := by
  let v : QFA.Endpoints.Agmon.ComplexL2 := 𝓕 (QFA.Endpoints.Representation.complexifyL2 u)
  let w (ξ : Space) := Real.sqrt (1 + ‖ξ‖ ^ 2) • v ξ
  have hw : MemLp w 2 volume := memLp_weighted_fourier_of_weak_gradient hG
  let wL : QFA.Endpoints.Agmon.ComplexL2 := hw.toLp w
  have hd := SchwartzMap.denseRange_toLpCLM (E := Space)
    (F := QFA.Endpoints.Agmon.ComplexVector) (p := 2)
    (μ := (volume : Measure Space)) ENNReal.ofNat_ne_top
  obtain ⟨a, ha, halim⟩ := mem_closure_iff_seq_limit.mp (hd wL)
  choose g hg using ha
  have hlim : Tendsto (fun n => (g n).toLp 2 volume) atTop (𝓝 wL) := by
    convert halim using 1
    funext n
    simpa only [SchwartzMap.toLpCLM_apply] using hg n
  have heq (n : ℕ) : edist ((g n).toLp 2 volume) wL =
      eLpNorm (fun ξ => g n ξ - w ξ) 2 volume := by
    rw [Lp.edist_def]
    apply eLpNorm_congr_ae
    filter_upwards [(g n).coeFn_toLp 2 (volume : Measure Space), hw.coeFn_toLp] with ξ h₁ h₂
    exact congrArg₂ (· - ·) h₁ h₂
  have herror : Tendsto (fun n => eLpNorm (fun ξ => g n ξ - w ξ) 2 volume) atTop (𝓝 0) :=
    by simpa only [heq] using tendsto_iff_edist_tendsto_0.mp hlim
  refine ⟨fun n => schwartzDivideFourierWeight (g n), ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds herror
      (fun _ => bot_le) (fun n => (fourier_weight_approximation_error (g n) v).1)
  · intro j
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds herror
      (fun _ => bot_le) (fun n => (fourier_weight_approximation_error (g n) v).2 j)

/-- Transfer a Schwartz approximation of a Fourier transform back to the
physical complex L² carrier by Plancherel. -/
theorem tendsto_inverse_fourier_schwartz_toLp
    {v : QFA.Endpoints.Agmon.ComplexL2}
    {f : ℕ → SchwartzMap Space QFA.Endpoints.Agmon.ComplexVector}
    (h : Tendsto (fun n => eLpNorm (fun ξ => f n ξ -
      (𝓕 v : QFA.Endpoints.Agmon.ComplexL2) ξ) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => (𝓕⁻ (f n)).toLp 2 volume) atTop (𝓝 v) := by
  let T := Lp.fourierTransformₗᵢ Space QFA.Endpoints.Agmon.ComplexVector
  have heq (n : ℕ) : edist ((f n).toLp 2 volume) (𝓕 v) =
      eLpNorm (fun ξ => f n ξ - (𝓕 v : QFA.Endpoints.Agmon.ComplexL2) ξ) 2 volume := by
    rw [Lp.edist_def]
    apply eLpNorm_congr_ae
    filter_upwards [(f n).coeFn_toLp 2 (volume : Measure Space)] with ξ hξ
    exact congrArg (fun z => z - (𝓕 v : QFA.Endpoints.Agmon.ComplexL2) ξ) hξ
  have hf : Tendsto (fun n => (f n).toLp 2 volume) atTop (𝓝 (𝓕 v)) :=
    tendsto_iff_edist_tendsto_0.mpr (by simpa only [heq] using h)
  have he (n : ℕ) : T.symm ((f n).toLp 2 volume) = (𝓕⁻ (f n)).toLp 2 volume := by
    apply T.injective
    rw [T.apply_symm_apply]
    change (f n).toLp 2 volume = 𝓕 ((𝓕⁻ (f n)).toLp 2 volume)
    rw [SchwartzMap.toLp_fourier_eq, fourier_fourierInv_eq]
  have hback : Tendsto (fun n => T.symm ((f n).toLp 2 volume)) atTop (𝓝 (T.symm (T v))) :=
    T.symm.continuous.continuousAt.tendsto.comp hf
  simpa only [he, T.symm_apply_apply] using hback

/-- Inverting the weighted Fourier approximants gives convergence of the
complexified physical velocity and all three complexified weak derivatives. -/
theorem exists_complex_schwartz_gradient_approximation
    {u : SpatialL2} {G : Fin 3 → SpatialL2} (hG : SpatialWeakGradient u G) :
    ∃ f : ℕ → SchwartzMap Space QFA.Endpoints.Agmon.ComplexVector,
      Tendsto (fun n => (f n).toLp 2 volume) atTop
        (𝓝 (QFA.Endpoints.Representation.complexifyL2 u)) ∧
      ∀ j : Fin 3, Tendsto (fun n =>
        (LineDeriv.lineDerivOp (coordinateVector j) (f n) :
          SchwartzMap Space QFA.Endpoints.Agmon.ComplexVector).toLp 2 volume) atTop
        (𝓝 (QFA.Endpoints.Representation.complexifyL2 (G j))) := by
  obtain ⟨f, hf, hd⟩ := exists_schwartz_fourier_approximation hG
  refine ⟨fun n => 𝓕⁻ (f n), tendsto_inverse_fourier_schwartz_toLp hf, ?_⟩
  intro j
  let c : ℂ := 2 * Real.pi * Complex.I
  let m (ξ : Space) := inner ℝ ξ (coordinateVector j)
  let v : QFA.Endpoints.Agmon.ComplexL2 := 𝓕 (QFA.Endpoints.Representation.complexifyL2 u)
  let F (n : ℕ) := c • SchwartzMap.smulLeftCLM QFA.Endpoints.Agmon.ComplexVector m (f n)
  have hm : m.HasTemperateGrowth := ((innerSL ℝ).flip (coordinateVector j)).hasTemperateGrowth
  have heq (n : ℕ) :
      (fun ξ => F n ξ -
        (𝓕 (QFA.Endpoints.Representation.complexifyL2 (G j)) : QFA.Endpoints.Agmon.ComplexL2) ξ)
        =ᵐ[volume] (c • (fun ξ => m ξ • (f n ξ - v ξ))) := by
    filter_upwards [H1Fourier.spatialWeakGradient_fourier_ae hG] with ξ hξ
    have hj := hξ j
    rw [hj]
    change c • (SchwartzMap.smulLeftCLM _ m (f n)) ξ - (c * (m ξ : ℂ)) • v ξ =
      c • (m ξ • (f n ξ - v ξ))
    simp only [SchwartzMap.smulLeftCLM_apply hm, mul_smul, smul_sub, Complex.real_smul]
    congr 2
  have hnorm (n : ℕ) : eLpNorm (fun ξ => F n ξ -
      (𝓕 (QFA.Endpoints.Representation.complexifyL2 (G j)) : QFA.Endpoints.Agmon.ComplexL2) ξ)
        2 volume = ‖c‖ₑ * eLpNorm (fun ξ => m ξ • (f n ξ - v ξ)) 2 volume := by
    rw [eLpNorm_congr_ae (heq n), eLpNorm_const_smul]
  have hd' : Tendsto (fun n => eLpNorm (fun ξ => m ξ • (f n ξ - v ξ)) 2 volume)
      atTop (𝓝 0) := hd j
  have hconv : Tendsto (fun n => ‖c‖ₑ * eLpNorm (fun ξ => m ξ • (f n ξ - v ξ)) 2 volume)
      atTop (𝓝 (‖c‖ₑ * 0)) :=
    (ENNReal.continuous_const_mul (enorm_ne_top (x := c))).continuousAt.tendsto.comp hd'
  have hF : Tendsto (fun n => eLpNorm (fun ξ => F n ξ -
      (𝓕 (QFA.Endpoints.Representation.complexifyL2 (G j)) : QFA.Endpoints.Agmon.ComplexL2) ξ)
      2 volume) atTop (𝓝 0) := by
    simpa only [hnorm, mul_zero] using hconv
  simpa only [SchwartzMap.lineDerivOp_fourierInv_eq, F, m, c] using
    tendsto_inverse_fourier_schwartz_toLp hF

/-- Schwartz fields are dense in the graph of the native physical weak
gradient. Real-part projection preserves both convergences. -/
theorem exists_real_schwartz_gradient_approximation
    {u : SpatialL2} {G : Fin 3 → SpatialL2} (hG : SpatialWeakGradient u G) :
    ∃ f : ℕ → SchwartzMap Space Space,
      Tendsto (fun n => (f n).toLp 2 volume) atTop (𝓝 u) ∧
      ∀ j : Fin 3, Tendsto (fun n =>
        (LineDeriv.lineDerivOp (coordinateVector j) (f n) :
          SchwartzMap Space Space).toLp 2 volume) atTop (𝓝 (G j)) := by
  obtain ⟨f, hf, hd⟩ := exists_complex_schwartz_gradient_approximation hG
  let R := RealFourier.realPartVectorCLM
  let P (g : SchwartzMap Space QFA.Endpoints.Agmon.ComplexVector) := g.postcompCLM R
  let L := RealFourier.realPartL2CLM
  have hP (g : SchwartzMap Space QFA.Endpoints.Agmon.ComplexVector) :
      L (g.toLp 2 volume) = (P g).toLp 2 volume := by
    apply Lp.ext
    filter_upwards [RealFourier.realPartL2_ae (g.toLp 2 volume),
      g.coeFn_toLp 2 (volume : Measure Space), (P g).coeFn_toLp 2 (volume : Measure Space)]
      with x h₁ h₂ h₃
    exact h₁.trans ((congrArg R h₂).trans h₃.symm)
  have project {a : SpatialL2}
      {g : ℕ → SchwartzMap Space QFA.Endpoints.Agmon.ComplexVector}
      (h : Tendsto (fun n => (g n).toLp 2 volume) atTop
        (𝓝 (QFA.Endpoints.Representation.complexifyL2 a))) :
      Tendsto (fun n => (P (g n)).toLp 2 volume) atTop (𝓝 a) := by
    have h' : Tendsto (fun n => L ((g n).toLp 2 volume)) atTop
        (𝓝 (L (QFA.Endpoints.Representation.complexifyL2 a))) :=
      L.continuous.continuousAt.tendsto.comp h
    simpa only [hP, L, RealFourier.realPartL2_complexify] using h'
  refine ⟨fun n => P (f n), project hf, ?_⟩
  intro j
  have hcomm (g : SchwartzMap Space QFA.Endpoints.Agmon.ComplexVector) :
      LineDeriv.lineDerivOp (coordinateVector j) (P g) =
        P (LineDeriv.lineDerivOp (coordinateVector j) g) := by
    apply SchwartzMap.ext
    intro x
    change fderiv ℝ (fun y : Space => R (g y)) x (coordinateVector j) =
      R (fderiv ℝ g x (coordinateVector j))
    exact congrArg (fun A : Space →L[ℝ] Space => A (coordinateVector j))
      ((R.hasFDerivAt.comp x (g.hasFDerivAt x)).fderiv)
  simpa only [hcomm] using project (hd j)

/-- The whole-space Sobolev bound on actual physical weak-gradient data. -/
theorem physical_eLpNorm_six_le_of_weak_gradient
    {u : SpatialL2} {G : Fin 3 → SpatialL2} (hG : SpatialWeakGradient u G) :
    eLpNorm u 6 volume ≤ SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 *
      ∑ j, ‖G j‖ₑ := by
  obtain ⟨_, hu, hgrad⟩ := exists_real_schwartz_gradient_approximation hG
  exact physical_eLpNorm_six_le_of_schwartz_graph_limit hu hgrad

theorem eLpNorm_three_le_interpolation (v : Space → Space) (m : Measure Space) (hv : AEStronglyMeasurable v m) :
    eLpNorm v 3 m ≤
      eLpNorm v 2 m ^ (1 / 2 : ℝ) *
        eLpNorm v 6 m ^ (1 / 2 : ℝ) := by
  letI : ENNReal.HolderTriple 4 12 3 := by
    have h : Real.HolderTriple (4 : ℝ) 12 3 := by constructor <;> norm_num
    simpa using h.ennrealOfReal
  have hc : AEStronglyMeasurable (fun x => ‖v x‖ ^ (1 / 2 : ℝ))
      m :=
    (Real.continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable hv.norm
  have hprod : (fun x => ‖v x‖ ^ (1 / 2 : ℝ) * ‖v x‖ ^ (1 / 2 : ℝ)) =
      (fun x => ‖v x‖) := by
    funext x
    rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num)]
    norm_num
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm
    (μ := m) (p := 4) (q := 12) (r := 3)
    hc hc
    (fun a b : ℝ => a * b) 1
    (Filter.Eventually.of_forall (fun x => by
      simp only [norm_mul, NNReal.coe_one, one_mul, le_refl]))
  rw [hprod, eLpNorm_norm,
    eLpNorm_norm_rpow v (by norm_num), eLpNorm_norm_rpow v (by norm_num)] at h
  have h4 : (4 : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ) = 2 := by
    calc
      _ = ENNReal.ofReal ((4 : ℝ) * (1 / 2 : ℝ)) := by
        rw [ENNReal.ofReal_mul (by norm_num)]
        norm_num
      _ = 2 := by norm_num
  have h12 : (12 : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ) = 6 := by
    calc
      _ = ENNReal.ofReal ((12 : ℝ) * (1 / 2 : ℝ)) := by
        rw [ENNReal.ofReal_mul (by norm_num)]
        norm_num
      _ = 6 := by norm_num
  simpa only [h4, h12, ENNReal.coe_one, one_mul] using h

/-- Whole-space interpolation of the native physical energy and Sobolev bound. -/
theorem physical_eLpNorm_three_le_of_weak_gradient
    {u : SpatialL2} {G : Fin 3 → SpatialL2} (hG : SpatialWeakGradient u G) :
    eLpNorm u 3 volume ≤ ‖u‖ₑ ^ (1 / 2 : ℝ) *
      ((SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 : ℝ≥0∞) *
        ∑ j, ‖G j‖ₑ) ^ (1 / 2 : ℝ) := by
  calc
    eLpNorm u 3 volume ≤ eLpNorm u 2 volume ^ (1 / 2 : ℝ) *
        eLpNorm u 6 volume ^ (1 / 2 : ℝ) :=
      eLpNorm_three_le_interpolation _ _ (Lp.aestronglyMeasurable u)
    _ ≤ _ := by
      rw [← Lp.enorm_def u]
      gcongr
      exact physical_eLpNorm_six_le_of_weak_gradient hG

private theorem physical_convection_eLpNorm_two_le_holder
    {p q : ℝ≥0∞} [ENNReal.HolderTriple p q 2]
    (u : SpatialL2) (G : Fin 3 → SpatialL2) :
    eLpNorm (fun x : Space => ∑ j : Fin 3,
      inner ℝ (u x) (coordinateVector j) • G j x) 2 volume ≤
      eLpNorm u p volume * ∑ j : Fin 3, eLpNorm (G j) q volume := by
  let F (j : Fin 3) (x : Space) : Space := inner ℝ (u x) (coordinateVector j) • G j x
  have hm (j : Fin 3) : AEStronglyMeasurable (F j) volume := by
    have hi : AEStronglyMeasurable (fun x : Space => inner ℝ (u x) (coordinateVector j)) volume :=
      (Lp.aestronglyMeasurable u).inner aestronglyMeasurable_const
    exact hi.smul (Lp.aestronglyMeasurable (G j))
  have hb (j : Fin 3) : eLpNorm (F j) 2 volume ≤ eLpNorm u p volume * eLpNorm (G j) q volume := by
    have h := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm
      (μ := (volume : Measure Space)) (p := p) (q := q) (r := 2)
      (Lp.aestronglyMeasurable u).norm (Lp.aestronglyMeasurable (G j)).norm
      (fun a b : ℝ => a * b) 1
      (Eventually.of_forall (fun _ => by simp only [norm_mul, NNReal.coe_one, one_mul, le_refl]))
    simp only [ENNReal.coe_one, one_mul, eLpNorm_norm] at h
    apply le_trans (eLpNorm_mono_real (fun x => ?_)) h
    have hn : ‖coordinateVector j‖ = 1 := by
      change ‖EuclideanSpace.single j (1 : ℝ)‖ = 1
      simp
    rw [show ‖F j x‖ = ‖inner ℝ (u x) (coordinateVector j)‖ * ‖G j x‖ from norm_smul _ _]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa only [hn, mul_one] using norm_inner_le_norm (𝕜 := ℝ) (u x) (coordinateVector j)
  calc
    _ = eLpNorm (∑ j, F j) 2 volume := by
      congr 1
    _ ≤ ∑ j, eLpNorm (F j) 2 volume := eLpNorm_sum_le (fun j _ => hm j) (by norm_num)
    _ ≤ ∑ j, eLpNorm u p volume * eLpNorm (G j) q volume := Finset.sum_le_sum (fun j _ => hb j)
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Hölder in the velocity-L³, gradient-L⁶ order. -/
theorem physical_convection_eLpNorm_two_le (u : SpatialL2) (G : Fin 3 → SpatialL2) :
    eLpNorm (fun x : Space => ∑ j : Fin 3,
      inner ℝ (u x) (coordinateVector j) • G j x) 2 volume ≤
      eLpNorm u 3 volume * ∑ j : Fin 3, eLpNorm (G j) 6 volume := by
  letI : ENNReal.HolderTriple 3 6 2 := by
    have h : Real.HolderTriple (3 : ℝ) 6 2 := by constructor <;> norm_num
    simpa using h.ennrealOfReal
  exact physical_convection_eLpNorm_two_le_holder u G

/-- Control the convection field using the physical velocity, gradient and
coordinate weak second derivatives. -/
theorem physical_convection_eLpNorm_two_le_of_second_gradient
    {u : SpatialL2} {G : Fin 3 → SpatialL2} {H : Fin 3 → Fin 3 → SpatialL2}
    (hG : SpatialWeakGradient u G) (hH : ∀ j, SpatialWeakGradient (G j) (H j)) :
    eLpNorm (fun x : Space => ∑ j : Fin 3,
      inner ℝ (u x) (coordinateVector j) • G j x) 2 volume ≤
      (‖u‖ₑ ^ (1 / 2 : ℝ) *
        ((SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 : ℝ≥0∞) *
          ∑ j, ‖G j‖ₑ) ^ (1 / 2 : ℝ)) *
      ∑ j, (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 : ℝ≥0∞) *
        ∑ k, ‖H j k‖ₑ := by
  refine (physical_convection_eLpNorm_two_le u G).trans ?_
  exact mul_le_mul' (physical_eLpNorm_three_le_of_weak_gradient hG)
    (Finset.sum_le_sum fun j _ => physical_eLpNorm_six_le_of_weak_gradient (hH j))

/-- Convert the sum of the three coordinate norms into the normalization
used by the physical enstrophy. -/
theorem sum_gradient_norm_le_sqrt_energy (G : Fin 3 → SpatialL2) :
    (∑ j, ‖G j‖) ≤ Real.sqrt (3 * gradientEnergy G) := by
  have hs : 0 ≤ ∑ j, ‖G j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
  have he : 0 ≤ 3 * gradientEnergy G := mul_nonneg (by norm_num) (gradientEnergy_nonneg G)
  apply (sq_le_sq₀ hs (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt he]
  simp only [gradientEnergy, Fin.sum_univ_three]
  nlinarith [sq_nonneg (‖G 0‖ - ‖G 1‖), sq_nonneg (‖G 0‖ - ‖G 2‖),
    sq_nonneg (‖G 1‖ - ‖G 2‖)]

/-- Sobolev in the physical enstrophy normalization. -/
theorem physical_eLpNorm_six_le_enstrophy
    {u : SpatialL2} {G : Fin 3 → SpatialL2} (hG : SpatialWeakGradient u G) :
    eLpNorm u 6 volume ≤ SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 *
      ENNReal.ofReal (Real.sqrt (3 * gradientEnergy G)) := by
  refine (physical_eLpNorm_six_le_of_weak_gradient hG).trans ?_
  gcongr
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => norm_nonneg (G j))]
  exact ENNReal.ofReal_le_ofReal (sum_gradient_norm_le_sqrt_energy G)

/-- In the velocity-L⁶, gradient-L³ order, the second derivatives enter
the L² convection estimate with exponent one half. -/
theorem physical_convection_eLpNorm_two_le_interpolated_gradient
    {u : SpatialL2} {G : Fin 3 → SpatialL2} {H : Fin 3 → Fin 3 → SpatialL2}
    (hG : SpatialWeakGradient u G) (hH : ∀ j, SpatialWeakGradient (G j) (H j)) :
    let S := (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 : ℝ≥0∞)
    eLpNorm (fun x : Space => ∑ j : Fin 3,
      inner ℝ (u x) (coordinateVector j) • G j x) 2 volume ≤
      (S * ENNReal.ofReal (Real.sqrt (3 * gradientEnergy G))) *
      ∑ j, ‖G j‖ₑ ^ (1 / 2 : ℝ) * (S * ∑ k, ‖H j k‖ₑ) ^ (1 / 2 : ℝ) := by
  letI : ENNReal.HolderTriple 6 3 2 := by
    have h : Real.HolderTriple (6 : ℝ) 3 2 := by constructor <;> norm_num
    simpa using h.ennrealOfReal
  exact (physical_convection_eLpNorm_two_le_holder (p := 6) (q := 3) u G).trans
    (mul_le_mul' (physical_eLpNorm_six_le_enstrophy hG)
      (Finset.sum_le_sum fun j _ => physical_eLpNorm_three_le_of_weak_gradient (hH j)))

/-- The physical convection bound expressed using the energy of the
velocity and the enstrophy of each differentiated field. -/
theorem physical_convection_eLpNorm_two_le_enstrophy
    {u : SpatialL2} {G : Fin 3 → SpatialL2} {H : Fin 3 → Fin 3 → SpatialL2}
    (hG : SpatialWeakGradient u G) (hH : ∀ j, SpatialWeakGradient (G j) (H j)) :
    let S := (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 : ℝ≥0∞)
    eLpNorm (fun x : Space => ∑ j : Fin 3,
      inner ℝ (u x) (coordinateVector j) • G j x) 2 volume ≤
      (‖u‖ₑ ^ (1 / 2 : ℝ) *
        (S * ENNReal.ofReal (Real.sqrt (3 * gradientEnergy G))) ^ (1 / 2 : ℝ)) *
      ∑ j, S * ENNReal.ofReal (Real.sqrt (3 * gradientEnergy (H j))) := by
  dsimp only
  apply (physical_convection_eLpNorm_two_le u G).trans
  apply mul_le_mul'
  · refine (eLpNorm_three_le_interpolation _ _ (Lp.aestronglyMeasurable u)).trans ?_
    rw [← Lp.enorm_def u]
    gcongr
    exact physical_eLpNorm_six_le_enstrophy hG
  · exact Finset.sum_le_sum fun j _ => physical_eLpNorm_six_le_enstrophy (hH j)

/-- Each weak second derivative has the product of its two coordinate
multipliers on the Fourier side. -/
theorem spatialWeakHessian_fourier_ae
    {u : SpatialL2} {G : Fin 3 → SpatialL2} {H : Fin 3 → Fin 3 → SpatialL2}
    (hG : SpatialWeakGradient u G) (hH : ∀ j, SpatialWeakGradient (G j) (H j)) :
    ∀ᵐ ξ : Space ∂volume, ∀ j k : Fin 3,
      (𝓕 (QFA.Endpoints.Representation.complexifyL2 (H j k)) :
        QFA.Endpoints.Agmon.ComplexL2) ξ =
      (((2 * Real.pi * Complex.I) * (inner ℝ ξ (coordinateVector k) : ℂ)) *
        ((2 * Real.pi * Complex.I) * (inner ℝ ξ (coordinateVector j) : ℂ))) •
        (𝓕 (QFA.Endpoints.Representation.complexifyL2 u) :
          QFA.Endpoints.Agmon.ComplexL2) ξ := by
  have hh := ae_all_iff.mpr (fun j => H1Fourier.spatialWeakGradient_fourier_ae (hH j))
  filter_upwards [H1Fourier.spatialWeakGradient_fourier_ae hG, hh] with ξ h₁ h₂
  intro j k
  rw [h₂ j k, h₁ j, smul_smul]

/-- The sum of the Fourier-side Hessian energies equals the squared norm
of the Fourier-side diagonal sum, frequency by frequency. -/
theorem spatialWeakHessian_fourier_energy_ae
    {u : SpatialL2} {G : Fin 3 → SpatialL2} {H : Fin 3 → Fin 3 → SpatialL2}
    (hG : SpatialWeakGradient u G) (hH : ∀ j, SpatialWeakGradient (G j) (H j)) :
    ∀ᵐ ξ : Space ∂volume,
      (∑ j : Fin 3, ∑ k : Fin 3,
        ‖(𝓕 (QFA.Endpoints.Representation.complexifyL2 (H j k)) :
          QFA.Endpoints.Agmon.ComplexL2) ξ‖ ^ 2) =
      ‖∑ j : Fin 3, (𝓕 (QFA.Endpoints.Representation.complexifyL2 (H j j)) :
        QFA.Endpoints.Agmon.ComplexL2) ξ‖ ^ 2 := by
  filter_upwards [spatialWeakHessian_fourier_ae hG hH] with ξ hξ
  simp only [hξ]
  let c : ℂ := 2 * Real.pi * Complex.I
  let m (j : Fin 3) : ℝ := inner ℝ ξ (coordinateVector j)
  let v : QFA.Endpoints.Agmon.ComplexVector :=
    (𝓕 (QFA.Endpoints.Representation.complexifyL2 u) : QFA.Endpoints.Agmon.ComplexL2) ξ
  change (∑ j : Fin 3, ∑ k : Fin 3, ‖((c * (m k : ℂ)) * (c * (m j : ℂ))) • v‖ ^ 2) =
    ‖∑ j : Fin 3, ((c * (m j : ℂ)) * (c * (m j : ℂ))) • v‖ ^ 2
  have hd : (∑ j : Fin 3, ((c * (m j : ℂ)) * (c * (m j : ℂ))) • v) =
      (c ^ 2 * ((∑ j : Fin 3, m j ^ 2 : ℝ) : ℂ)) • v := by
    rw [← Finset.sum_smul]
    congr 1
    simp only [Fin.sum_univ_three, Complex.ofReal_add, Complex.ofReal_pow]
    ring
  rw [hd]
  simp only [norm_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg (m j)), Fin.sum_univ_three]
  ring

/-- On physical weak second derivatives, total Hessian energy equals the
squared L² norm of the diagonal sum (the weak Laplacian). -/
theorem weakHessian_energy_eq_laplacian_norm_sq
    {u : SpatialL2} {G : Fin 3 → SpatialL2} {H : Fin 3 → Fin 3 → SpatialL2}
    (hG : SpatialWeakGradient u G) (hH : ∀ j, SpatialWeakGradient (G j) (H j)) :
    (∑ j, gradientEnergy (H j)) = ‖∑ j : Fin 3, H j j‖ ^ 2 := by
  let T (v : SpatialL2) : QFA.Endpoints.Agmon.ComplexL2 :=
    𝓕 (QFA.Endpoints.Representation.complexifyL2 v)
  let D : SpatialL2 := ∑ j : Fin 3, H j j
  have hsum : T D = T (H 0 0) + T (H 1 1) + T (H 2 2) := by
    change (Lp.fourierTransformₗᵢ Space QFA.Endpoints.Agmon.ComplexVector)
      (QFA.Endpoints.Representation.complexifyL2LI D) = _
    simp only [D, Fin.sum_univ_three, map_add]
    rfl
  have hcoe : (fun ξ : Space => T D ξ) =ᵐ[volume]
      (fun ξ => ∑ j : Fin 3, T (H j j) ξ) := by
    rw [hsum]
    filter_upwards [Lp.coeFn_add (T (H 0 0) + T (H 1 1)) (T (H 2 2)),
      Lp.coeFn_add (T (H 0 0)) (T (H 1 1))] with ξ h₁ h₂
    simpa only [Pi.add_apply, Fin.sum_univ_three, h₂] using h₁
  have hi (j k : Fin 3) : Integrable (fun ξ : Space => ‖T (H j k) ξ‖ ^ 2) volume :=
    H1Spectral.integrable_fourier_energy (H j k)
  calc
    (∑ j, gradientEnergy (H j)) =
        ∑ j, ∑ k, ∫ ξ : Space, ‖T (H j k) ξ‖ ^ 2 := by
      simp only [gradientEnergy, T, H1Spectral.integral_fourier_energy]
    _ = ∫ ξ : Space, ∑ j, ∑ k, ‖T (H j k) ξ‖ ^ 2 := by
      rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ fun k _ => hi j k)]
      exact Finset.sum_congr rfl fun j _ => (integral_finset_sum _ fun k _ => hi j k).symm
    _ = ∫ ξ : Space, ‖T D ξ‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [spatialWeakHessian_fourier_energy_ae hG hH, hcoe] with ξ hξ hd
      exact hξ.trans (congrArg (fun z : QFA.Endpoints.Agmon.ComplexVector => ‖z‖ ^ 2) hd.symm)
    _ = ‖D‖ ^ 2 := H1Spectral.integral_fourier_energy D

/-- Bound the sum of the three row factors in the convection estimate by
the norm of the physical weak Laplacian. -/
theorem sum_hessian_row_factors_le_laplacian
    {u : SpatialL2} {G : Fin 3 → SpatialL2} {H : Fin 3 → Fin 3 → SpatialL2}
    (hG : SpatialWeakGradient u G) (hH : ∀ j, SpatialWeakGradient (G j) (H j)) :
    (∑ j, Real.sqrt (3 * gradientEnergy (H j))) ≤ 3 * ‖∑ j : Fin 3, H j j‖ := by
  let a (j : Fin 3) := Real.sqrt (3 * gradientEnergy (H j))
  have ha (j : Fin 3) : a j ^ 2 = 3 * gradientEnergy (H j) :=
    Real.sq_sqrt (mul_nonneg (by norm_num) (gradientEnergy_nonneg (H j)))
  have hb : (∑ j, a j) ^ 2 ≤ 3 * ∑ j, a j ^ 2 := by
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (a 0 - a 1), sq_nonneg (a 0 - a 2), sq_nonneg (a 1 - a 2)]
  apply (sq_le_sq₀ (Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _)
    (mul_nonneg (by norm_num) (norm_nonneg _))).mp
  calc
    (∑ j, a j) ^ 2 ≤ 3 * ∑ j, a j ^ 2 := hb
    _ = _ := by
      simp only [ha, ← Finset.mul_sum, weakHessian_energy_eq_laplacian_norm_sq hG hH]
      ring

/-- Whole-space convection in terms of physical enstrophy and the weak
Laplacian norm. -/
theorem physical_convection_eLpNorm_two_le_laplacian
    {u : SpatialL2} {G : Fin 3 → SpatialL2} {H : Fin 3 → Fin 3 → SpatialL2}
    (hG : SpatialWeakGradient u G) (hH : ∀ j, SpatialWeakGradient (G j) (H j)) :
    let S := (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 : ℝ≥0∞)
    eLpNorm (fun x : Space => ∑ j : Fin 3,
      inner ℝ (u x) (coordinateVector j) • G j x) 2 volume ≤
      (‖u‖ₑ ^ (1 / 2 : ℝ) *
        (S * ENNReal.ofReal (Real.sqrt (3 * gradientEnergy G))) ^ (1 / 2 : ℝ)) *
      (S * ENNReal.ofReal (3 * ‖∑ j : Fin 3, H j j‖)) := by
  dsimp only
  refine (physical_convection_eLpNorm_two_le_enstrophy hG hH).trans ?_
  gcongr
  rw [← Finset.mul_sum]
  gcongr
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => Real.sqrt_nonneg (3 * gradientEnergy (H j)))]
  exact ENNReal.ofReal_le_ofReal (sum_hessian_row_factors_le_laplacian hG hH)

/-- Real form of the whole-space convection estimate, with the coefficient
used by the restart absorption argument. -/
theorem physical_convection_norm_le_laplacian
    {u : SpatialL2} {G : Fin 3 → SpatialL2} {H : Fin 3 → Fin 3 → SpatialL2}
    (hG : SpatialWeakGradient u G) (hH : ∀ j, SpatialWeakGradient (G j) (H j)) :
    let C : ℝ := SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2
    (eLpNorm (fun x : Space => ∑ j : Fin 3,
      inner ℝ (u x) (coordinateVector j) • G j x) 2 volume).toReal ≤
      (3 * C * Real.sqrt (C * Real.sqrt (velocityEnergy u) *
        Real.sqrt (3 * gradientEnergy G))) * ‖∑ j : Fin 3, H j j‖ := by
  dsimp only
  have hb := physical_convection_eLpNorm_two_le_laplacian hG hH
  dsimp only at hb
  have h := ENNReal.toReal_mono (by finiteness) hb
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal, toReal_enorm,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    ENNReal.toReal_ofReal (show 0 ≤ 3 * ‖∑ j : Fin 3, H j j‖ by positivity),
    ← Real.sqrt_eq_rpow, velocityEnergy, Real.sqrt_sq (norm_nonneg _)] at h ⊢
  rw [← Real.sqrt_mul (norm_nonneg u)] at h
  convert h using 1 <;> ring_nf

/-- Pair the physical convection field with the weak Laplacian. This is
the nonlinear term in the real enstrophy estimate. -/
theorem physical_convection_laplacian_pairing_le
    {u : SpatialL2} {G : Fin 3 → SpatialL2} {H : Fin 3 → Fin 3 → SpatialL2}
    (hG : SpatialWeakGradient u G) (hH : ∀ j, SpatialWeakGradient (G j) (H j)) :
    let C : ℝ := SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2
    let D : SpatialL2 := ∑ j : Fin 3, H j j
    |∫ x : Space, inner ℝ (∑ j : Fin 3, inner ℝ (u x) (coordinateVector j) • G j x)
      (D x)| ≤ (3 * C * Real.sqrt (C * Real.sqrt (velocityEnergy u) *
        Real.sqrt (3 * gradientEnergy G))) * ‖D‖ ^ 2 := by
  dsimp only
  let D : SpatialL2 := ∑ j : Fin 3, H j j
  let F (j : Fin 3) (x : Space) : Space := inner ℝ (u x) (coordinateVector j) • G j x
  let N (x : Space) : Space := ∑ j, F j x
  have hm (j : Fin 3) : AEStronglyMeasurable (F j) volume := by
    have hi : AEStronglyMeasurable (fun x : Space => inner ℝ (u x) (coordinateVector j)) volume :=
      (Lp.aestronglyMeasurable u).inner aestronglyMeasurable_const
    exact hi.smul (Lp.aestronglyMeasurable (G j))
  have hN : MemLp N 2 volume := by
    refine ⟨?_, ?_⟩
    · simp only [N, Fin.sum_univ_three]
      exact ((hm 0).add (hm 1)).add (hm 2)
    · exact lt_of_le_of_lt (physical_convection_eLpNorm_two_le_laplacian hG hH)
        (by finiteness)
  let n : SpatialL2 := hN.toLp N
  have hp : (∫ x : Space, inner ℝ (N x) (D x)) = inner ℝ n D := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hN.coeFn_toLp] with x hx
    exact congrArg (fun z : Space => inner ℝ z (D x)) hx.symm
  have hn : ‖n‖ = (eLpNorm N 2 volume).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hN.coeFn_toLp]
  change |∫ x : Space, inner ℝ (N x) (D x)| ≤ _
  rw [hp, ← Real.norm_eq_abs]
  calc
    ‖inner ℝ n D‖ ≤ ‖n‖ * ‖D‖ := norm_inner_le_norm (𝕜 := ℝ) _ _
    _ ≤ _ := by
      rw [hn, pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (physical_convection_norm_le_laplacian hG hH) (norm_nonneg _)

/-- Literal Fourier factor for the unforced whole-space heat evolution. -/
noncomputable def wholeSpaceHeatFactor (ν t : ℝ) (ξ : Space) : ℝ :=
  Real.exp (-(4 * Real.pi ^ 2 * ν * t * ‖ξ‖ ^ 2))

theorem wholeSpaceHeatFactor_le_one {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (ξ : Space) :
    wholeSpaceHeatFactor ν t ξ ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact neg_nonpos.mpr (by positivity)

/-- The Fourier heat factor gains one derivative with a time singularity
of order one half. -/
theorem norm_mul_wholeSpaceHeatFactor_le {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (ξ : Space) :
    ‖ξ‖ * wholeSpaceHeatFactor ν t ξ ≤ (Real.sqrt (4 * Real.pi ^ 2 * ν * t))⁻¹ := by
  let a := 4 * Real.pi ^ 2 * ν * t
  have ha : 0 < a := by dsimp [a]; positivity
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsq : (Real.sqrt a * ‖ξ‖) ^ 2 = a * ‖ξ‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ha.le]
  have hlin : Real.sqrt a * ‖ξ‖ ≤ a * ‖ξ‖ ^ 2 + 1 := by
    nlinarith only [hsq, sq_nonneg (Real.sqrt a * ‖ξ‖ - 1)]
  have he := hlin.trans (show a * ‖ξ‖ ^ 2 + 1 ≤ Real.exp (a * ‖ξ‖ ^ 2) from
    Real.add_one_le_exp _)
  change ‖ξ‖ * Real.exp (-(a * ‖ξ‖ ^ 2)) ≤ (Real.sqrt a)⁻¹
  rw [Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hs]
  simpa only [one_mul, mul_comm ‖ξ‖] using he

theorem memLp_wholeSpaceHeatFactor_smul
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (v : QFA.Endpoints.Agmon.ComplexL2) :
    MemLp (fun ξ => wholeSpaceHeatFactor ν t ξ • v ξ) 2 volume := by
  have hc : Continuous (wholeSpaceHeatFactor ν t) := by
    unfold wholeSpaceHeatFactor
    fun_prop
  refine (Lp.memLp v).mono (hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable v)) ?_
  filter_upwards with ξ
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by unfold wholeSpaceHeatFactor; positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) (wholeSpaceHeatFactor_le_one hν ht ξ)

/-- The heat evolution viewed as an actual complex L² Fourier multiplier. -/
noncomputable def wholeSpaceHeatFourier
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (v : QFA.Endpoints.Agmon.ComplexL2) :
    QFA.Endpoints.Agmon.ComplexL2 :=
  (memLp_wholeSpaceHeatFactor_smul hν ht v).toLp _

theorem wholeSpaceHeatFourier_ae
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (v : QFA.Endpoints.Agmon.ComplexL2) :
    ⇑(wholeSpaceHeatFourier hν ht v) =ᵐ[volume] fun ξ => wholeSpaceHeatFactor ν t ξ • v ξ :=
  (memLp_wholeSpaceHeatFactor_smul hν ht v).coeFn_toLp

/-- Strong time continuity of the whole-space heat multiplier, including at zero. -/
theorem continuous_wholeSpaceHeatFourier {ν : ℝ} (hν : 0 ≤ ν)
    (v : QFA.Endpoints.Agmon.ComplexL2) :
    Continuous (fun t : ℝ => wholeSpaceHeatFourier hν (le_max_right t 0) v) := by
  let k := fun (t : ℝ) (x : Space) => wholeSpaceHeatFactor ν (max t 0) x
  let H := fun t : ℝ => wholeSpaceHeatFourier hν (le_max_right t 0) v
  have hk (t : ℝ) (x : Space) : k t x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.exp_nonneg _, wholeSpaceHeatFactor_le_one hν (le_max_right t 0) x⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  let F := fun (r : ℝ) (x : Space) => ‖(k r x - k t x) • v x‖ ^ 2
  have hmeas (r : ℝ) : AEStronglyMeasurable (F r) volume := by
    have hc : Continuous (fun x => k r x - k t x) := by
      dsimp [k, wholeSpaceHeatFactor]
      fun_prop
    exact (hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable v)).norm.pow 2
  have hbound (r : ℝ) (x : Space) : ‖F r x‖ ≤ ‖v x‖ ^ 2 := by
    have hd : |k r x - k t x| ≤ 1 := abs_le.mpr
      ⟨by linarith [(hk r x).1, (hk t x).2], by linarith [(hk r x).2, (hk t x).1]⟩
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) hd) 2
  have hlim (x : Space) : Tendsto (fun r => F r x) (𝓝 t) (𝓝 0) := by
    have hc : Continuous (fun r => F r x) := by
      dsimp [F, k, wholeSpaceHeatFactor]
      fun_prop
    have h := hc.tendsto t
    change Tendsto (fun r => F r x) (𝓝 t) (𝓝 (F t x)) at h
    simpa only [F, sub_self, zero_smul, norm_zero, zero_pow (by decide : 2 ≠ 0)] using h
  have hi := tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (f := fun _ : Space => (0 : ℝ)) (fun x => ‖v x‖ ^ 2)
    (Eventually.of_forall hmeas) (Eventually.of_forall fun r => Eventually.of_forall (hbound r))
    ((Lp.memLp v).integrable_norm_pow (p := 2) (by decide)) (Eventually.of_forall hlim)
  have he (r : ℝ) : (∫ x, F r x) = ‖H r - H t‖ ^ 2 := by
    rw [← QFA.LC001SpectralReduction.integral_norm_sq_eq_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (H r) (H t), wholeSpaceHeatFourier_ae hν (le_max_right r 0) v,
      wholeSpaceHeatFourier_ae hν (le_max_right t 0) v] with x hx hr ht
    dsimp only [F, k]
    rw [hx, Pi.sub_apply, sub_smul]
    change _ = ‖wholeSpaceHeatFourier hν (le_max_right r 0) v x -
      wholeSpaceHeatFourier hν (le_max_right t 0) v x‖ ^ 2
    rw [hr, ht]
  have hi' : Tendsto (fun r => ‖H r - H t‖ ^ 2) (𝓝 t) (𝓝 0) := by
    simpa only [he, integral_zero] using hi
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hi'

theorem wholeSpaceHeatFourier_zero {ν : ℝ} (hν : 0 ≤ ν) (v : QFA.Endpoints.Agmon.ComplexL2) :
    wholeSpaceHeatFourier hν le_rfl v = v := by
  apply Lp.ext
  filter_upwards [wholeSpaceHeatFourier_ae hν le_rfl v] with ξ hξ
  simpa [wholeSpaceHeatFactor] using hξ

theorem wholeSpaceHeatFourier_add
    {ν s t : ℝ} (hν : 0 ≤ ν) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (v : QFA.Endpoints.Agmon.ComplexL2) :
    wholeSpaceHeatFourier hν (add_nonneg hs ht) v =
      wholeSpaceHeatFourier hν hs (wholeSpaceHeatFourier hν ht v) := by
  apply Lp.ext
  filter_upwards [wholeSpaceHeatFourier_ae hν (add_nonneg hs ht) v,
    wholeSpaceHeatFourier_ae hν hs (wholeSpaceHeatFourier hν ht v),
    wholeSpaceHeatFourier_ae hν ht v] with ξ hst hs' ht'
  rw [hst, hs', ht', smul_smul]
  congr 1
  unfold wholeSpaceHeatFactor
  rw [← Real.exp_add]
  congr 1
  ring

/-- The nonnegative-time Fourier heat multiplier contracts L². -/
theorem norm_wholeSpaceHeatFourier_le
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (v : QFA.Endpoints.Agmon.ComplexL2) :
    ‖wholeSpaceHeatFourier hν ht v‖ ≤ ‖v‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  apply ENNReal.toReal_mono (by rw [← Lp.enorm_def]; exact enorm_ne_top)
  apply eLpNorm_mono_ae
  filter_upwards [wholeSpaceHeatFourier_ae hν ht v] with ξ hξ
  rw [hξ, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by unfold wholeSpaceHeatFactor; positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) (wholeSpaceHeatFactor_le_one hν ht ξ)

/-- The nonnegative-time Fourier heat multiplier is a bounded linear map,
with operator bound one. -/
noncomputable def wholeSpaceHeatFourierCLM
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) :
    QFA.Endpoints.Agmon.ComplexL2 →L[ℂ] QFA.Endpoints.Agmon.ComplexL2 :=
  LinearMap.mkContinuous
    { toFun := wholeSpaceHeatFourier hν ht
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [wholeSpaceHeatFourier_ae hν ht (u + v),
          wholeSpaceHeatFourier_ae hν ht u, wholeSpaceHeatFourier_ae hν ht v,
          Lp.coeFn_add u v,
          Lp.coeFn_add (wholeSpaceHeatFourier hν ht u) (wholeSpaceHeatFourier hν ht v)]
          with ξ h₁ h₂ h₃ h₄ h₅
        rw [h₁, h₄, h₅, Pi.add_apply, Pi.add_apply, h₂, h₃, smul_add]
      map_smul' := by
        intro z u
        apply Lp.ext
        filter_upwards [wholeSpaceHeatFourier_ae hν ht (z • u),
          wholeSpaceHeatFourier_ae hν ht u, Lp.coeFn_smul z u,
          Lp.coeFn_smul z (wholeSpaceHeatFourier hν ht u)] with ξ h₁ h₂ h₃ h₄
        rw [RingHom.id_apply, h₁, h₃, h₄, Pi.smul_apply, Pi.smul_apply, h₂]
        exact smul_comm _ _ _ }
    1 (fun v => by
      change ‖wholeSpaceHeatFourier hν ht v‖ ≤ 1 * ‖v‖
      rw [one_mul]
      exact norm_wholeSpaceHeatFourier_le hν ht v)

/-- Each coordinate of the differentiated heat multiplier has the
one-derivative L² smoothing bound. -/
theorem eLpNorm_coordinate_wholeSpaceHeatFourier_le
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (v : QFA.Endpoints.Agmon.ComplexL2) (j : Fin 3) :
    eLpNorm (fun ξ : Space => inner ℝ ξ (coordinateVector j) •
      wholeSpaceHeatFourier hν.le ht.le v ξ) 2 volume ≤
      ENNReal.ofReal ((Real.sqrt (4 * Real.pi ^ 2 * ν * t))⁻¹) * eLpNorm v 2 volume := by
  let c := (Real.sqrt (4 * Real.pi ^ 2 * ν * t))⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hj : ‖coordinateVector j‖ = 1 := by
    change ‖EuclideanSpace.single j (1 : ℝ)‖ = 1
    simp
  calc
    _ ≤ eLpNorm (c • (v : Space → QFA.Endpoints.Agmon.ComplexVector)) 2 volume := by
      apply eLpNorm_mono_ae
      filter_upwards [wholeSpaceHeatFourier_ae hν.le ht.le v] with ξ hξ
      have hw : 0 ≤ wholeSpaceHeatFactor ν t ξ := by unfold wholeSpaceHeatFactor; positivity
      have hi := norm_inner_le_norm (𝕜 := ℝ) ξ (coordinateVector j)
      rw [hj, mul_one] at hi
      change ‖inner ℝ ξ (coordinateVector j) • wholeSpaceHeatFourier hν.le ht.le v ξ‖ ≤
        ‖c • v ξ‖
      rw [hξ, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hw, Real.norm_eq_abs, abs_of_nonneg hc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hi) hw).trans
          (norm_mul_wholeSpaceHeatFactor_le hν ht ξ)) (norm_nonneg _)
    _ = _ := by
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hc]

/-- The positive-time differentiated heat multiplier is an actual L² field. -/
theorem memLp_coordinate_wholeSpaceHeatFourier
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (v : QFA.Endpoints.Agmon.ComplexL2) (j : Fin 3) :
    MemLp (fun ξ : Space => inner ℝ ξ (coordinateVector j) •
      wholeSpaceHeatFourier hν.le ht.le v ξ) 2 volume := by
  have hc : Continuous (fun ξ : Space => inner ℝ ξ (coordinateVector j)) := by fun_prop
  refine ⟨hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _), ?_⟩
  apply lt_of_le_of_lt (eLpNorm_coordinate_wholeSpaceHeatFourier_le hν ht v j)
  rw [← Lp.enorm_def]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top

/-- The frequency-side L² representative of a coordinate multiplier. -/
noncomputable def wholeSpaceHeatCoordinate
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (v : QFA.Endpoints.Agmon.ComplexL2) (j : Fin 3) : QFA.Endpoints.Agmon.ComplexL2 :=
  (memLp_coordinate_wholeSpaceHeatFourier hν ht v j).toLp _

theorem wholeSpaceHeatCoordinate_ae
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (v : QFA.Endpoints.Agmon.ComplexL2) (j : Fin 3) :
    (⇑(wholeSpaceHeatCoordinate hν ht v j)) =ᵐ[volume]
      (fun ξ : Space => inner ℝ ξ (coordinateVector j) •
        wholeSpaceHeatFourier hν.le ht.le v ξ) :=
  (memLp_coordinate_wholeSpaceHeatFourier hν ht v j).coeFn_toLp

/-- The heat semigroup acting in physical complex L². -/
noncomputable def wholeSpaceHeat
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (v : QFA.Endpoints.Agmon.ComplexL2) :
    QFA.Endpoints.Agmon.ComplexL2 :=
  𝓕⁻ (wholeSpaceHeatFourier hν ht (𝓕 v))

theorem wholeSpaceHeat_zero {ν : ℝ} (hν : 0 ≤ ν) (v : QFA.Endpoints.Agmon.ComplexL2) :
    wholeSpaceHeat hν le_rfl v = v := by
  rw [wholeSpaceHeat, wholeSpaceHeatFourier_zero, fourierInv_fourier_eq]

theorem wholeSpaceHeat_add
    {ν s t : ℝ} (hν : 0 ≤ ν) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (v : QFA.Endpoints.Agmon.ComplexL2) :
    wholeSpaceHeat hν (add_nonneg hs ht) v = wholeSpaceHeat hν hs (wholeSpaceHeat hν ht v) := by
  simp only [wholeSpaceHeat, fourier_fourierInv_eq, wholeSpaceHeatFourier_add]
  congr 1
  exact wholeSpaceHeatFourier_add hν hs ht _

theorem norm_wholeSpaceHeat_le
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (v : QFA.Endpoints.Agmon.ComplexL2) :
    ‖wholeSpaceHeat hν ht v‖ ≤ ‖v‖ := by
  rw [← Lp.norm_fourier_eq (wholeSpaceHeat hν ht v),
    ← Lp.norm_fourier_eq v, wholeSpaceHeat, fourier_fourierInv_eq]
  exact norm_wholeSpaceHeatFourier_le hν ht (𝓕 v)

open RealFourier in
/-- The even real heat factor commutes with Fourier conjugate reflection. -/
theorem hermitian_wholeSpaceHeatFourier
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (v : QFA.Endpoints.Agmon.ComplexL2) :
    hermitianL2CLM (wholeSpaceHeatFourier hν ht v) =
      wholeSpaceHeatFourier hν ht (hermitianL2CLM v) := by
  apply Lp.ext
  filter_upwards [hermitianL2_ae (wholeSpaceHeatFourier hν ht v),
    ae_neg_of_ae (wholeSpaceHeatFourier_ae hν ht v),
    wholeSpaceHeatFourier_ae hν ht (hermitianL2CLM v), hermitianL2_ae v]
    with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, map_smul]
  simp only [wholeSpaceHeatFactor, norm_neg]

/-- The whole-space heat semigroup on the native real physical velocity. -/
noncomputable def realWholeSpaceHeat
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (v : SpatialL2) : SpatialL2 :=
  RealFourier.realPartL2CLM (wholeSpaceHeat hν ht (QFA.Endpoints.Representation.complexifyL2 v))

open QFA.Endpoints.Representation in
/-- The nonnegative-time real heat flow as a continuous linear operator. -/
noncomputable def realWholeSpaceHeatCLM
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) : SpatialL2 →L[ℝ] SpatialL2 :=
  let T := Lp.fourierTransformₗᵢ Space QFA.Endpoints.Agmon.ComplexVector
  let A := T.toContinuousLinearEquiv.toContinuousLinearMap
  let B := T.symm.toContinuousLinearEquiv.toContinuousLinearMap
  RealFourier.realPartL2CLM.comp
    ((B.comp ((wholeSpaceHeatFourierCLM hν ht).comp A)).restrictScalars ℝ)
    |>.comp complexifyL2LI.toContinuousLinearMap

theorem realWholeSpaceHeatCLM_apply
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (u : SpatialL2) :
    realWholeSpaceHeatCLM hν ht u = realWholeSpaceHeat hν ht u := rfl

open RealFourier QFA.Endpoints.Representation in
theorem complexify_realWholeSpaceHeat
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (v : SpatialL2) :
    complexifyL2 (realWholeSpaceHeat hν ht v) = wholeSpaceHeat hν ht (complexifyL2 v) := by
  apply complexify_realPartL2_of_conjugate_eq
  apply (conjugate_eq_iff_hermitian_fourier_eq _).mpr
  rw [wholeSpaceHeat, fourier_fourierInv_eq, hermitian_wholeSpaceHeatFourier,
    hermitian_fourier_complexify]

open QFA.Endpoints.Representation in
/-- Each weak derivative evolves by the same real heat flow. -/
theorem spatialWeakGradient_realWholeSpaceHeat
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t)
    {u : SpatialL2} {G : Fin 3 → SpatialL2} (hG : SpatialWeakGradient u G) :
    SpatialWeakGradient (realWholeSpaceHeat hν ht u) (fun j => realWholeSpaceHeat hν ht (G j)) := by
  apply (H1Fourier.spatialWeakGradient_iff_fourier_ae _ _).mpr
  simp only [complexify_realWholeSpaceHeat, wholeSpaceHeat, fourier_fourierInv_eq]
  have hg := ae_all_iff.mpr (fun j => wholeSpaceHeatFourier_ae hν ht (𝓕 (complexifyL2 (G j))))
  filter_upwards [hg, wholeSpaceHeatFourier_ae hν ht (𝓕 (complexifyL2 u)),
    H1Fourier.spatialWeakGradient_fourier_ae hG] with ξ h₁ h₂ h₃
  intro j
  rw [h₁ j, h₂, h₃ j]
  exact smul_comm _ _ _

open QFA.Endpoints.Representation in
/-- The real heat flow preserves the physical compact-test divergence condition. -/
theorem solenoidal_realWholeSpaceHeat
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t)
    {u : SpatialL2} (hu : Solenoidal u) : Solenoidal (realWholeSpaceHeat hν ht u) := by
  apply (LeraySolenoidal.solenoidal_iff_fourier_transverse _).mpr
  simp only [complexify_realWholeSpaceHeat, wholeSpaceHeat, fourier_fourierInv_eq]
  filter_upwards [wholeSpaceHeatFourier_ae hν ht (𝓕 (complexifyL2 u)),
    (LeraySolenoidal.solenoidal_iff_fourier_transverse u).mp hu] with ξ h₁ h₂
  rw [h₁]
  change inner ℂ (complexifyVectorLI ξ) ((wholeSpaceHeatFactor ν t ξ : ℂ) •
    (𝓕 (complexifyL2 u) : QFA.Endpoints.Agmon.ComplexL2) ξ) = 0
  rw [inner_smul_right, h₂, mul_zero]

/-- Evolve a physical solenoidal H¹ datum, applying the same heat
semigroup to its velocity and the three weak derivatives. -/
noncomputable def wholeSpaceHeatH1Sigma
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (v : PhysicalH1Sigma) : PhysicalH1Sigma := by
  exact physicalH1SigmaOfWeakGradient (realWholeSpaceHeat hν ht (v.val 0))
    (fun j => realWholeSpaceHeat hν ht (v.val j.succ))
    (spatialWeakGradient_realWholeSpaceHeat hν ht (physicalH1Sigma_weakGradient v))
    (solenoidal_realWholeSpaceHeat hν ht (physicalH1Sigma_solenoidal v))

open QFA.Endpoints.Representation in
theorem norm_realWholeSpaceHeat_le
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (v : SpatialL2) :
    ‖realWholeSpaceHeat hν ht v‖ ≤ ‖v‖ := by
  rw [← complexifyL2_norm (realWholeSpaceHeat hν ht v),
    ← complexifyL2_norm v, complexify_realWholeSpaceHeat]
  exact norm_wholeSpaceHeat_le hν ht _

theorem norm_wholeSpaceHeatH1Sigma_le
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (v : PhysicalH1Sigma) :
    ‖wholeSpaceHeatH1Sigma hν ht v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [physicalH1Sigma_norm_sq, physicalH1Sigma_norm_sq]
  simp only [wholeSpaceHeatH1Sigma, physicalH1SigmaOfWeakGradient_velocity,
    physicalH1SigmaOfWeakGradient_gradient]
  have hb (w : SpatialL2) := pow_le_pow_left₀ (norm_nonneg _) (norm_realWholeSpaceHeat_le hν ht w) 2
  exact add_le_add (hb (v.val 0)) (Finset.sum_le_sum fun j _ => hb (v.val j.succ))

open QFA.Endpoints.Representation in
theorem realWholeSpaceHeat_zero {ν : ℝ} (hν : 0 ≤ ν) (v : SpatialL2) :
    realWholeSpaceHeat hν le_rfl v = v := by
  apply complexifyL2LI.injective
  change complexifyL2 (realWholeSpaceHeat hν le_rfl v) = complexifyL2 v
  rw [complexify_realWholeSpaceHeat, wholeSpaceHeat_zero]

open QFA.Endpoints.Representation in
theorem realWholeSpaceHeat_add
    {ν s t : ℝ} (hν : 0 ≤ ν) (hs : 0 ≤ s) (ht : 0 ≤ t) (v : SpatialL2) :
    realWholeSpaceHeat hν (add_nonneg hs ht) v =
      realWholeSpaceHeat hν hs (realWholeSpaceHeat hν ht v) := by
  apply complexifyL2LI.injective
  change complexifyL2 (realWholeSpaceHeat hν (add_nonneg hs ht) v) =
    complexifyL2 (realWholeSpaceHeat hν hs (realWholeSpaceHeat hν ht v))
  simp only [complexify_realWholeSpaceHeat]
  exact wholeSpaceHeat_add hν hs ht _

theorem wholeSpaceHeatH1Sigma_zero {ν : ℝ} (hν : 0 ≤ ν) (v : PhysicalH1Sigma) :
    wholeSpaceHeatH1Sigma hν le_rfl v = v := by
  apply physicalH1Sigma_velocity_injective
  change realWholeSpaceHeat hν le_rfl (v.val 0) = v.val 0
  exact realWholeSpaceHeat_zero hν _

theorem wholeSpaceHeatH1Sigma_add
    {ν s t : ℝ} (hν : 0 ≤ ν) (hs : 0 ≤ s) (ht : 0 ≤ t) (v : PhysicalH1Sigma) :
    wholeSpaceHeatH1Sigma hν (add_nonneg hs ht) v =
      wholeSpaceHeatH1Sigma hν hs (wholeSpaceHeatH1Sigma hν ht v) := by
  apply physicalH1Sigma_velocity_injective
  change realWholeSpaceHeat hν (add_nonneg hs ht) (v.val 0) =
    realWholeSpaceHeat hν hs (realWholeSpaceHeat hν ht (v.val 0))
  exact realWholeSpaceHeat_add hν hs ht _

open RealFourier QFA.Endpoints.Representation in
/-- At positive time the real heat flow of any real L² datum has a physical
weak gradient, realized by its Fourier coordinate multipliers. -/
theorem exists_spatialWeakGradient_realWholeSpaceHeat
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (u : SpatialL2) :
    ∃ G : Fin 3 → SpatialL2, SpatialWeakGradient (realWholeSpaceHeat hν.le ht.le u) G ∧
      ∀ j, ‖G j‖ ≤ ‖(2 * Real.pi * Complex.I : ℂ)‖ *
        ((Real.sqrt (4 * Real.pi ^ 2 * ν * t))⁻¹ * ‖u‖) := by
  let v : QFA.Endpoints.Agmon.ComplexL2 := 𝓕 (complexifyL2 u)
  let w := wholeSpaceHeatFourier hν.le ht.le v
  let c : ℂ := 2 * Real.pi * Complex.I
  let F (j : Fin 3) : QFA.Endpoints.Agmon.ComplexL2 :=
    c • wholeSpaceHeatCoordinate hν ht v j
  have hw : hermitianL2CLM w = w := by
    change hermitianL2CLM (wholeSpaceHeatFourier hν.le ht.le (𝓕 (complexifyL2 u))) = _
    rw [hermitian_wholeSpaceHeatFourier, hermitian_fourier_complexify]
  have hF (j : Fin 3) : ⇑(F j) =ᵐ[volume] fun ξ : Space =>
      (c * (inner ℝ ξ (coordinateVector j) : ℂ)) • w ξ := by
    filter_upwards [Lp.coeFn_smul c (wholeSpaceHeatCoordinate hν ht v j),
      wholeSpaceHeatCoordinate_ae hν ht v j] with ξ h₁ h₂
    change (F j) ξ = _
    rw [h₁, Pi.smul_apply, h₂]
    change c • (inner ℝ ξ (coordinateVector j) • w ξ) =
      (c * (inner ℝ ξ (coordinateVector j) : ℂ)) • w ξ
    rw [mul_smul c (inner ℝ ξ (coordinateVector j) : ℂ)]
    rfl
  have hh (j : Fin 3) : hermitianL2CLM (F j) = F j := by
    apply Lp.ext
    have hw' := hermitianL2_ae w
    rw [hw] at hw'
    filter_upwards [hermitianL2_ae (F j), ae_neg_of_ae (hF j), hF j, hw'] with ξ h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, conjugateVectorLI_smul, ← h₄]
    congr 1
    have htwo : (starRingEnd ℂ) 2 = 2 := by
      exact map_natCast (starRingEnd ℂ) 2
    simp [c, inner_neg_left, htwo]
  let G (j : Fin 3) := realPartL2CLM (𝓕⁻ (F j))
  have hg (j : Fin 3) : complexifyL2 (G j) = 𝓕⁻ (F j) := by
    apply complexify_realPartL2_of_conjugate_eq
    apply (conjugate_eq_iff_hermitian_fourier_eq _).mpr
    rw [fourier_fourierInv_eq, hh]
  refine ⟨G, (H1Fourier.spatialWeakGradient_iff_fourier_ae _ _).mpr ?_, ?_⟩
  · have h := ae_all_iff.mpr hF
    simpa only [hg, fourier_fourierInv_eq, complexify_realWholeSpaceHeat, wholeSpaceHeat] using h
  · intro j
    have hc : ‖wholeSpaceHeatCoordinate hν ht v j‖ ≤
        (Real.sqrt (4 * Real.pi ^ 2 * ν * t))⁻¹ * ‖v‖ := by
      have hb := eLpNorm_coordinate_wholeSpaceHeatFourier_le hν ht v j
      have h := ENNReal.toReal_mono (by
        rw [← Lp.enorm_def]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top) hb
      rw [Lp.norm_def, eLpNorm_congr_ae (wholeSpaceHeatCoordinate_ae hν ht v j),
        Lp.norm_def v]
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity :
        0 ≤ (Real.sqrt (4 * Real.pi ^ 2 * ν * t))⁻¹)] using h
    have hv : ‖v‖ = ‖u‖ := by
      simp only [v, Lp.norm_fourier_eq, complexifyL2_norm]
    rw [← complexifyL2_norm (G j), hg j, ← Lp.norm_fourier_eq (𝓕⁻ (F j)),
      fourier_fourierInv_eq, show ‖F j‖ = ‖c‖ * ‖wholeSpaceHeatCoordinate hν ht v j‖ from norm_smul _ _]
    exact mul_le_mul_of_nonneg_left (hv ▸ hc) (norm_nonneg c)

/-- Positive-time heat smoothing from solenoidal L² into the physical H¹
carrier, with the squared coordinate bounds summed in its native norm. -/
theorem exists_wholeSpaceHeatH1Sigma_of_solenoidal
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (u : SpatialL2) (hu : Solenoidal u) :
    ∃ w : PhysicalH1Sigma, w.val 0 = realWholeSpaceHeat hν.le ht.le u ∧
      ‖w‖ ^ 2 ≤ ‖u‖ ^ 2 + 3 *
        (‖(2 * Real.pi * Complex.I : ℂ)‖ *
          ((Real.sqrt (4 * Real.pi ^ 2 * ν * t))⁻¹ * ‖u‖)) ^ 2 := by
  obtain ⟨G, hG, hb⟩ := exists_spatialWeakGradient_realWholeSpaceHeat hν ht u
  let w := physicalH1SigmaOfWeakGradient _ G hG (solenoidal_realWholeSpaceHeat hν.le ht.le hu)
  refine ⟨w, rfl, ?_⟩
  rw [physicalH1Sigma_norm_sq]
  simp only [w, physicalH1SigmaOfWeakGradient_velocity, physicalH1SigmaOfWeakGradient_gradient]
  apply add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_realWholeSpaceHeat_le hν.le ht.le u) 2)
  rw [Fin.sum_univ_three]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (hb 0) 2,
    pow_le_pow_left₀ (norm_nonneg _) (hb 1) 2, pow_le_pow_left₀ (norm_nonneg _) (hb 2) 2]

private theorem heat_gradient_normalization (ν t z : ℝ) :
    ‖(2 * Real.pi * Complex.I : ℂ)‖ * ((Real.sqrt (4 * Real.pi ^ 2 * ν * t))⁻¹ * z) =
      (Real.sqrt (ν * t))⁻¹ * z := by
  have hp := Real.pi_pos
  have hs : Real.sqrt (4 * Real.pi ^ 2 * ν * t) = (2 * Real.pi) * Real.sqrt (ν * t) := by
    rw [show 4 * Real.pi ^ 2 * ν * t = (2 * Real.pi) ^ 2 * (ν * t) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hn : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_I, mul_one, norm_mul]
    norm_num [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  rw [hs, hn, mul_inv]
  calc
    _ = ((2 * Real.pi) * (2 * Real.pi)⁻¹) * ((Real.sqrt (ν * t))⁻¹ * z) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (by positivity : (2 * Real.pi) ≠ 0), one_mul]

/-- At positive time the real heat evolution maps L² into L³ with
the quarter-power loss from the three-dimensional Sobolev estimate. -/
theorem realWholeSpaceHeat_L3_bound
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (v : SpatialL2) :
    let w := realWholeSpaceHeat hν.le ht.le v
    let C : ℝ := SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2
    MemLp (⇑w) 3 volume ∧ (eLpNorm w 3 volume).toReal ≤
      Real.sqrt (3 * C) * (ν * t) ^ (-(1 / 4) : ℝ) * ‖v‖ := by
  let w := realWholeSpaceHeat hν.le ht.le v
  let C : ℝ≥0 := SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2
  obtain ⟨G, hG, hb⟩ := exists_spatialWeakGradient_realWholeSpaceHeat hν ht v
  simp only [heat_gradient_normalization] at hb
  have h := physical_eLpNorm_three_le_of_weak_gradient hG
  have hbfin : ‖w‖ₑ ^ (1 / 2 : ℝ) *
      ((C : ℝ≥0∞) * ∑ j, ‖G j‖ₑ) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) enorm_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.sum_ne_top.mpr fun _ _ => enorm_ne_top)))
  have hfin : eLpNorm w 3 volume < ⊤ := lt_of_le_of_lt h hbfin.lt_top
  refine ⟨⟨Lp.aestronglyMeasurable w, hfin⟩, ?_⟩
  have hreal := ENNReal.toReal_mono hbfin h
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal, toReal_enorm,
    ENNReal.toReal_sum (fun j _ => enorm_ne_top), ← Real.sqrt_eq_rpow] at hreal
  have hsum : (∑ j, ‖G j‖) ≤ 3 * ((Real.sqrt (ν * t))⁻¹ * ‖v‖) := by
    rw [Fin.sum_univ_three]
    linarith only [hb 0, hb 1, hb 2]
  have hprod : 0 ≤ ν * t := mul_nonneg hν.le ht.le
  have hpow : Real.sqrt ((Real.sqrt (ν * t))⁻¹) = (ν * t) ^ (-(1 / 4) : ℝ) := by
    rw [Real.sqrt_inv, Real.rpow_neg hprod, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hprod]
    norm_num
  apply hreal.trans
  calc
    _ ≤ Real.sqrt ‖v‖ * Real.sqrt ((C : ℝ) * (3 * ((Real.sqrt (ν * t))⁻¹ * ‖v‖))) := by
      gcongr
      exact norm_realWholeSpaceHeat_le hν.le ht.le v
    _ = _ := by
      rw [show (C : ℝ) * (3 * ((Real.sqrt (ν * t))⁻¹ * ‖v‖)) =
        (3 * C) * ((Real.sqrt (ν * t))⁻¹ * ‖v‖) by ring,
        Real.sqrt_mul (by positivity : 0 ≤ (3 * C : ℝ)),
        Real.sqrt_mul (by positivity : 0 ≤ (Real.sqrt (ν * t))⁻¹), hpow]
      change _ = Real.sqrt (3 * (C : ℝ)) * (ν * t) ^ (-(1 / 4) : ℝ) * ‖v‖
      conv_rhs => rw [← Real.sq_sqrt (norm_nonneg v)]
      ring

/-- On the selected restart datum the heat flow controls each actual
weak derivative in L³ at every positive elapsed time. -/
theorem SafeH1Restart.heat_gradient_L3_bound
    {S ν t : ℝ} {a : SpatialL2} {u : Velocity} {G : WeakGradient}
    (r : SafeH1Restart S ν a u G) (hν : 0 < ν) (ht : 0 < t) (j : Fin 3) :
    let w := (wholeSpaceHeatH1Sigma hν.le ht.le r.datum).val j.succ
    let C : ℝ := SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2
    MemLp (⇑w) 3 volume ∧ (eLpNorm w 3 volume).toReal ≤
      Real.sqrt (3 * C) * (ν * t) ^ (-(1 / 4) : ℝ) * ‖G r.time j‖ := by
  simpa only [wholeSpaceHeatH1Sigma, physicalH1SigmaOfWeakGradient_gradient, r.datum_gradient]
    using realWholeSpaceHeat_L3_bound hν ht (G r.time j)

/-- Splitting the heat evolution at half time gives an integrable
three-quarter-power gradient bound for arbitrary L² forcing. -/
theorem exists_spatialWeakGradient_realWholeSpaceHeat_L3
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (v : SpatialL2) :
    let C : ℝ := SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2
    ∃ G : Fin 3 → SpatialL2, SpatialWeakGradient (realWholeSpaceHeat hν.le ht.le v) G ∧
      ∀ j, MemLp (⇑(G j)) 3 volume ∧ (eLpNorm (G j) 3 volume).toReal ≤
        Real.sqrt (3 * C) * (ν * (t / 2)) ^ (-(3 / 4) : ℝ) * ‖v‖ := by
  let s := t / 2
  have hs : 0 < s := half_pos ht
  have hτ : 0 < ν * s := mul_pos hν hs
  obtain ⟨F, hF, hb⟩ := exists_spatialWeakGradient_realWholeSpaceHeat hν hs v
  simp only [heat_gradient_normalization] at hb
  refine ⟨fun j => realWholeSpaceHeat hν.le hs.le (F j), ?_, ?_⟩
  · have hg := spatialWeakGradient_realWholeSpaceHeat hν.le hs.le hF
    rw [← realWholeSpaceHeat_add] at hg
    convert hg using 1 <;> simp [s, add_halves]
  · intro j
    obtain ⟨hm, hj⟩ := realWholeSpaceHeat_L3_bound hν hs (F j)
    refine ⟨hm, hj.trans ?_⟩
    let c : ℝ := Real.sqrt (3 * (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 : ℝ))
    change c * (ν * s) ^ (-(1 / 4) : ℝ) * ‖F j‖ ≤ c * (ν * s) ^ (-(3 / 4) : ℝ) * ‖v‖
    have hc : 0 ≤ c := Real.sqrt_nonneg _
    apply (mul_le_mul_of_nonneg_left (hb j) (by positivity :
      0 ≤ c * (ν * s) ^ (-(1 / 4) : ℝ))).trans_eq
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hτ.le]
    rw [show -(3 / 4 : ℝ) = -(1 / 4) + -(1 / 2) by ring, Real.rpow_add hτ]
    ring

/-- A positive-time bound in the integrable kernel form used for the
Duhamel integral. -/
theorem exists_wholeSpaceHeatH1Sigma_kernel_bound
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (u : SpatialL2) (hu : Solenoidal u) :
    ∃ w : PhysicalH1Sigma, w.val 0 = realWholeSpaceHeat hν.le ht.le u ∧
      ‖w‖ ≤ (1 + 3 * (Real.sqrt (ν * t))⁻¹) * ‖u‖ := by
  obtain ⟨w, hw, hb⟩ := exists_wholeSpaceHeatH1Sigma_of_solenoidal hν ht u hu
  rw [heat_gradient_normalization] at hb
  refine ⟨w, hw, (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hb.trans ?_)⟩
  let k := (Real.sqrt (ν * t))⁻¹
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hu0 := norm_nonneg u
  change ‖u‖ ^ 2 + 3 * (k * ‖u‖) ^ 2 ≤ ((1 + 3 * k) * ‖u‖) ^ 2
  have hz : 0 ≤ k * ‖u‖ := mul_nonneg hk hu0
  nlinarith only [mul_nonneg hu0 hz, sq_nonneg (k * ‖u‖)]

open LerayMultiplier LerayH1 in
/-- The Leray-projected heat operator sends arbitrary real L² forcing
into the native solenoidal H¹ carrier at positive times. -/
theorem exists_projectedWholeSpaceHeatCLM
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    ∃ A : SpatialL2 →L[ℝ] PhysicalH1Sigma,
      (∀ u, (A u).val 0 = realWholeSpaceHeat hν.le ht.le (realLeray u)) ∧
      ∀ u, ‖A u‖ ≤ (1 + 3 * (Real.sqrt (ν * t))⁻¹) * ‖u‖ := by
  choose F hF using fun u : SpatialL2 =>
    exists_wholeSpaceHeatH1Sigma_kernel_bound hν ht (realLeray u) (solenoidal_realLeray u)
  let T := (realWholeSpaceHeatCLM hν.le ht.le).comp realLerayCLM
  have hvel (u : SpatialL2) : (F u).val 0 = T u := (hF u).1
  let L : SpatialL2 →ₗ[ℝ] PhysicalH1Sigma :=
    { toFun := F
      map_add' := by
        intro u v
        apply physicalH1Sigma_velocity_injective
        change (F (u + v)).val 0 = (F u).val 0 + (F v).val 0
        rw [hvel, hvel, hvel, map_add]
      map_smul' := by
        intro c u
        apply physicalH1Sigma_velocity_injective
        change (F (c • u)).val 0 = c • (F u).val 0
        rw [hvel, hvel, map_smul] }
  have hb (u : SpatialL2) : ‖L u‖ ≤ (1 + 3 * (Real.sqrt (ν * t))⁻¹) * ‖u‖ := by
    exact (hF u).2.trans (mul_le_mul_of_nonneg_left (norm_realLeray_le u) (by positivity))
  exact ⟨L.mkContinuous _ hb, (fun u => (hF u).1), hb⟩

/-- Time-indexed heat operator for the Duhamel forcing. Its value at and
before the integration endpoint is set to zero. -/
noncomputable def projectedWholeSpaceHeatKernel {ν : ℝ} (hν : 0 < ν)
    (t : ℝ) : SpatialL2 →L[ℝ] PhysicalH1Sigma :=
  if ht : 0 < t then (exists_projectedWholeSpaceHeatCLM hν ht).choose else 0

open LerayMultiplier in
theorem projectedWholeSpaceHeatKernel_velocity
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (u : SpatialL2) :
    (projectedWholeSpaceHeatKernel hν t u).val 0 =
      realWholeSpaceHeat hν.le ht.le (realLeray u) := by
  rw [projectedWholeSpaceHeatKernel, dif_pos ht]
  exact (exists_projectedWholeSpaceHeatCLM hν ht).choose_spec.1 u

open LerayMultiplier LerayH1 in
/-- The L³ estimate for the actual gradient coordinate of the projected
H¹ heat kernel, with the time dependence factored out. -/
theorem projectedWholeSpaceHeatKernel_gradient_L3
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (v : SpatialL2) (j : Fin 3) :
    let g := (projectedWholeSpaceHeatKernel hν t v).val j.succ
    let C : ℝ := SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2
    MemLp (⇑g) 3 volume ∧ (eLpNorm g 3 volume).toReal ≤
      (Real.sqrt (3 * C) * (ν / 2) ^ (-(3 / 4) : ℝ)) * t ^ (-(3 / 4) : ℝ) * ‖v‖ := by
  obtain ⟨G, hG, hb⟩ := exists_spatialWeakGradient_realWholeSpaceHeat_L3 hν ht (realLeray v)
  have hg := physicalH1Sigma_weakGradient (projectedWholeSpaceHeatKernel hν t v)
  rw [projectedWholeSpaceHeatKernel_velocity hν ht] at hg
  have he := congrFun (spatialWeakGradient_unique hg hG) j
  dsimp only at he ⊢
  rw [he]
  refine ⟨(hb j).1, (hb j).2.trans ?_⟩
  rw [show ν * (t / 2) = ν / 2 * t by ring, Real.mul_rpow (by positivity) ht.le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_realLeray_le v) (by positivity)

theorem norm_projectedWholeSpaceHeatKernel_le
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    ‖projectedWholeSpaceHeatKernel hν t‖ ≤ 1 + 3 * (Real.sqrt (ν * t))⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [projectedWholeSpaceHeatKernel, dif_pos ht]
  exact (exists_projectedWholeSpaceHeatCLM hν ht).choose_spec.2 u

open LerayMultiplier in
/-- Factor the smoothing kernel at a fixed positive time, with the
remaining evolution acting on the physical L² velocity. -/
theorem projectedWholeSpaceHeatKernel_factor
    {ν s t : ℝ} (hν : 0 < ν) (hs : 0 < s) (ht : 0 ≤ t) (u : SpatialL2) :
    projectedWholeSpaceHeatKernel hν (s + t) u =
      projectedWholeSpaceHeatKernel hν s (realWholeSpaceHeat hν.le ht (realLeray u)) := by
  apply physicalH1Sigma_velocity_injective
  change (projectedWholeSpaceHeatKernel hν (s + t) u).val 0 =
    (projectedWholeSpaceHeatKernel hν s (realWholeSpaceHeat hν.le ht (realLeray u))).val 0
  rw [projectedWholeSpaceHeatKernel_velocity hν (add_pos_of_pos_of_nonneg hs ht),
    projectedWholeSpaceHeatKernel_velocity hν hs]
  rw [(LeraySolenoidal.realLeray_eq_self_iff_solenoidal _).mpr
    (solenoidal_realWholeSpaceHeat hν.le ht (LerayH1.solenoidal_realLeray u))]
  exact realWholeSpaceHeat_add hν.le hs.le ht _

open LerayMultiplier in
/-- Positive-time continuity in physical L² lifts to continuity of the
projected forcing kernel in H¹ by factoring out a fixed positive time. -/
theorem continuousOn_projectedWholeSpaceHeatKernel_of_velocity
    {ν : ℝ} (hν : 0 < ν) (u : SpatialL2) (f : ℝ → SpatialL2)
    (hf : ContinuousOn f (Set.Ioi 0))
    (hheat : ∀ t (ht : 0 < t), f t = realWholeSpaceHeat hν.le ht.le (realLeray u)) :
    ContinuousOn (fun t => projectedWholeSpaceHeatKernel hν t u) (Set.Ioi 0) := by
  intro t ht
  let s := t / 2
  have ht0 : 0 < t := ht
  have hs : 0 < s := by dsimp [s]; positivity
  have hst : s < t := by dsimp [s]; linarith
  have hmap : Set.MapsTo (fun r : Real => r - s) (Set.Ioi s) (Set.Ioi 0) := by
    intro r hr
    exact show 0 < r - s from sub_pos.mpr hr
  have hcomp : ContinuousOn (fun r : ℝ => projectedWholeSpaceHeatKernel hν s (f (r - s)))
      (Set.Ioi s) :=
    (projectedWholeSpaceHeatKernel hν s).continuous.continuousOn.comp
      (hf.comp (continuous_id.sub continuous_const).continuousOn hmap)
      (fun _ _ => Set.mem_univ _)
  have heq (r : ℝ) (hr : r ∈ Set.Ioi s) :
      projectedWholeSpaceHeatKernel hν s (f (r - s)) =
        projectedWholeSpaceHeatKernel hν r u := by
    have hr' : 0 < r - s := sub_pos.mpr hr
    rw [hheat _ hr', ← projectedWholeSpaceHeatKernel_factor hν hs hr'.le u]
    rw [show s + (r - s) = r by ring]
  exact ((hcomp.congr (fun r hr => (heq r hr).symm)).continuousAt
    (Ioi_mem_nhds hst)).continuousWithinAt

/-- The projected kernel is strongly continuous in the physical solenoidal
H¹ norm for positive elapsed time. -/
theorem continuousOn_projectedWholeSpaceHeatKernel
    {ν : ℝ} (hν : 0 < ν) (u : SpatialL2) :
    ContinuousOn (fun t => projectedWholeSpaceHeatKernel hν t u) (Set.Ioi 0) := by
  let v := LerayMultiplier.realLeray u
  let f := fun t : ℝ => realWholeSpaceHeat hν.le (le_max_right t 0) v
  apply continuousOn_projectedWholeSpaceHeatKernel_of_velocity hν u f
  · let T := Lp.fourierTransformₗᵢ Space QFA.Endpoints.Agmon.ComplexVector
    exact (RealFourier.realPartL2CLM.continuous.comp (T.symm.continuous.comp
      (continuous_wholeSpaceHeatFourier hν.le
        (𝓕 (QFA.Endpoints.Representation.complexifyL2 v))))).continuousOn
  · intro t ht
    dsimp [f]
    simp only [max_eq_left ht.le, v]

/-- The normalized Duhamel time kernel is integrable at the origin and
has an explicit integral on every nonnegative time interval. -/
theorem wholeSpaceHeat_kernel_integral {ν T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun s : ℝ => 1 + (3 * (Real.sqrt ν)⁻¹) * s ^ (-(1 / 2) : ℝ))
      volume 0 T ∧
    (∫ s in (0 : ℝ)..T, 1 + (3 * (Real.sqrt ν)⁻¹) * s ^ (-(1 / 2) : ℝ)) =
      T + 6 * (Real.sqrt ν)⁻¹ * Real.sqrt T := by
  have hp : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2) : ℝ)) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 T := intervalIntegrable_const
  refine ⟨hc.add (hp.const_mul _), ?_⟩
  rw [intervalIntegral.integral_add hc (hp.const_mul _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
  have hh : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [hh, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  simp only [sub_zero, smul_eq_mul, mul_one, Real.sqrt_zero]
  ring

/-- Strong continuity persists when the L² forcing also varies with elapsed time. -/
theorem continuousOn_projectedWholeSpaceHeatKernel_apply
    {ν : ℝ} (hν : 0 < ν) {s : Set ℝ} (hs : s ⊆ Set.Ioi 0)
    {f : ℝ → SpatialL2} (hf : ContinuousOn f s) :
    ContinuousOn (fun r => projectedWholeSpaceHeatKernel hν r (f r)) s := by
  intro t ht
  let K := projectedWholeSpaceHeatKernel hν
  let b := fun r : ℝ => 1 + 3 * (Real.sqrt (ν * r))⁻¹
  have ht0 : 0 < t := hs ht
  have hb : ContinuousAt b t := by
    dsimp [b]
    fun_prop (disch := positivity)
  have hz : Tendsto (fun r => ‖f r - f t‖) (𝓝[s] t) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hf t ht)
  have hsmall : Tendsto (fun r => K r (f r - f t)) (𝓝[s] t) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun r => b r * ‖f r - f t‖)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact ((K r).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (norm_projectedWholeSpaceHeatKernel_le hν (hs hr)) (norm_nonneg _))
    · simpa only [mul_zero] using hb.continuousWithinAt.tendsto.mul hz
  have hfixed := (continuousOn_projectedWholeSpaceHeatKernel hν (f t)).mono hs t ht
  change Tendsto (fun r => K r (f r)) (𝓝[s] t) (𝓝 (K t (f t)))
  simpa only [K, map_sub, sub_add_cancel, zero_add] using hsmall.add hfixed.tendsto

/-- Duhamel forcing in elapsed-time coordinates. A bounded continuous L²
forcing gives a Bochner integral in solenoidal H¹ with an explicit horizon bound. -/
theorem projectedWholeSpaceHeat_duhamel_bound
    {ν T M : ℝ} (hν : 0 < ν) (hT : 0 ≤ T) {f : ℝ → SpatialL2}
    (hf : ContinuousOn f (Set.Ioc 0 T)) (hM : ∀ s ∈ Set.Ioc 0 T, ‖f s‖ ≤ M) :
    IntervalIntegrable (fun s => projectedWholeSpaceHeatKernel hν s (f s)) volume 0 T ∧
    ‖∫ s in (0 : ℝ)..T, projectedWholeSpaceHeatKernel hν s (f s)‖ ≤
      (T + 6 * (Real.sqrt ν)⁻¹ * Real.sqrt T) * M := by
  let b := fun s : ℝ => 1 + (3 * (Real.sqrt ν)⁻¹) * s ^ (-(1 / 2) : ℝ)
  obtain ⟨hb, hi⟩ := wholeSpaceHeat_kernel_integral (ν := ν) hT
  have hmajor : IntervalIntegrable (fun s => b s * M) volume 0 T := hb.mul_const M
  have hle (s : ℝ) (hs : s ∈ Set.Ioc 0 T) :
      ‖projectedWholeSpaceHeatKernel hν s (f s)‖ ≤ b s * M := by
    have hop := norm_projectedWholeSpaceHeatKernel_le hν hs.1
    have he : b s = 1 + 3 * (Real.sqrt (ν * s))⁻¹ := by
      dsimp [b]
      rw [Real.sqrt_mul hν.le, mul_inv, Real.rpow_neg hs.1.le, ← Real.sqrt_eq_rpow]
      ring
    rw [he]
    exact ((projectedWholeSpaceHeatKernel hν s).le_opNorm _).trans
      (mul_le_mul hop (hM s hs) (norm_nonneg _) (by positivity))
  constructor
  · apply hmajor.mono_fun'
    · rw [Set.uIoc_of_le hT]
      exact (continuousOn_projectedWholeSpaceHeatKernel_apply hν (fun _ hx => hx.1) hf
        ).aestronglyMeasurable_of_isSeparable measurableSet_Ioc (.of_separableSpace _)
    · rw [Set.uIoc_of_le hT]
      exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hle)
  · have h := intervalIntegral.norm_integral_le_of_norm_le hT (Eventually.of_forall hle) hmajor
    simpa only [intervalIntegral.integral_mul_const, b, hi] using h

/-- Scaling the two endpoint singularities in a Duhamel convolution isolates
a finite constant on the unit interval. -/
theorem duhamel_power_integral {T p q : ℝ} (hT : 0 < T) (hp : -1 < p) (hq : -1 < q) :
    IntervalIntegrable (fun r : ℝ => r ^ p * (T - r) ^ q) volume 0 T ∧
    (∫ r in (0 : ℝ)..T, r ^ p * (T - r) ^ q) =
      T ^ (1 + p + q) * ∫ z in (0 : ℝ)..1, z ^ p * (1 - z) ^ q := by
  constructor
  · have hh : 0 < T / 2 := half_pos hT
    have hh' : T / 2 ≤ T := by linarith
    have h₁ : IntervalIntegrable (fun r : ℝ => r ^ p) volume 0 (T / 2) :=
      intervalIntegral.intervalIntegrable_rpow' hp
    have h₂ : IntervalIntegrable (fun r : ℝ => r ^ q) volume 0 (T / 2) :=
      intervalIntegral.intervalIntegrable_rpow' hq
    have hr : IntervalIntegrable (fun r : ℝ => (T - r) ^ q) volume (T / 2) T := by
      simpa only [sub_zero, show T - T / 2 = T / 2 by ring] using (h₂.comp_sub_left T).symm
    apply (h₁.mul_continuousOn ?_).trans (hr.continuousOn_mul ?_)
    · apply (continuous_const.sub continuous_id).continuousOn.rpow_const
      intro r hr
      rw [Set.uIcc_of_le hh.le] at hr
      exact Or.inl (by change T - r ≠ 0; linarith [hr.2])
    · apply continuousOn_id.rpow_const
      intro r hr
      rw [Set.uIcc_of_le hh'] at hr
      exact Or.inl (ne_of_gt (hh.trans_le hr.1))
  · let f := fun z : ℝ => z ^ p * (1 - z) ^ q
    have he (r : ℝ) (hr : r ∈ Set.Ioo 0 T) :
        r ^ p * (T - r) ^ q = (T ^ p * T ^ q) * f (r / T) := by
      have hz := (div_pos hr.1 hT).le
      have hz' : 0 ≤ 1 - r / T := sub_nonneg.mpr ((div_le_one hT).mpr hr.2.le)
      have h₁ : T * (r / T) = r := by field_simp
      have h₂ : T * (1 - r / T) = T - r := by rw [mul_sub, mul_one, h₁]
      calc
        _ = (T * (r / T)) ^ p * (T * (1 - r / T)) ^ q := by rw [h₁, h₂]
        _ = _ := by rw [Real.mul_rpow hT.le hz, Real.mul_rpow hT.le hz']; dsimp [f]; ring
    rw [intervalIntegral.integral_congr_Ioo_of_le hT.le he,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div f hT.ne',
      zero_div, div_self hT.ne', smul_eq_mul, Real.rpow_add hT, Real.rpow_add hT, Real.rpow_one]
    ring

private theorem duhamel_integrable_of_majorant {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} (hT : 0 ≤ T) {g : ℝ → E} {b : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ioo 0 T)) (hb : IntervalIntegrable b volume 0 T)
    (hle : ∀ r ∈ Set.Ioo 0 T, ‖g r‖ ≤ b r) :
    IntervalIntegrable g volume 0 T ∧ ‖∫ r in (0 : ℝ)..T, g r‖ ≤ ∫ r in (0 : ℝ)..T, b r := by
  have ha : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Set.Ioc 0 T → ‖g r‖ ≤ b r := by
    filter_upwards [volume.ae_ne T] with r hr h
    exact hle r ⟨h.1, lt_of_le_of_ne h.2 hr⟩
  refine ⟨hb.mono_fun' ?_ ?_, intervalIntegral.norm_integral_le_of_norm_le hT ha hb⟩
  · rw [Set.uIoc_of_le hT, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hg.aestronglyMeasurable_of_isSeparable measurableSet_Ioo (.of_separableSpace _)
  · rw [Set.uIoc_of_le hT]
    exact (ae_restrict_iff' measurableSet_Ioc).mpr ha

/-- Duhamel acting on a physical L² force allowed to grow like the inverse
quarter power of time since restart. The H¹ bound vanishes at the restart. -/
theorem projectedWholeSpaceHeat_weighted_duhamel
    {ν T M : ℝ} (hν : 0 < ν) (hT : 0 < T) {f : ℝ → SpatialL2}
    (hf : ContinuousOn f (Set.Ioo 0 T))
    (hM : ∀ s ∈ Set.Ioo 0 T, ‖f s‖ ≤ M * s ^ (-(1 / 4) : ℝ)) :
    let B := fun p : ℝ => ∫ z in (0 : ℝ)..1, z ^ p * (1 - z) ^ (-(1 / 4) : ℝ)
    let g := fun r => projectedWholeSpaceHeatKernel hν r (f (T - r))
    IntervalIntegrable g volume 0 T ∧ ‖∫ r in (0 : ℝ)..T, g r‖ ≤
      M * (T ^ (3 / 4 : ℝ) * B 0 +
        (3 * (Real.sqrt ν)⁻¹) * T ^ (1 / 4 : ℝ) * B (-(1 / 2))) := by
  let c := 3 * (Real.sqrt ν)⁻¹
  let w := fun (p r : ℝ) => r ^ p * (T - r) ^ (-(1 / 4) : ℝ)
  obtain ⟨h₀, e₀⟩ := duhamel_power_integral (T := T) (p := 0) (q := -(1/4)) hT
    (by norm_num) (by norm_num)
  obtain ⟨h₁, e₁⟩ := duhamel_power_integral (T := T) (p := -(1/2)) (q := -(1/4)) hT
    (by norm_num) (by norm_num)
  change IntervalIntegrable (w 0) volume 0 T at h₀
  change IntervalIntegrable (w (-(1/2))) volume 0 T at h₁
  let b := fun r => M * (w 0 r + c * w (-(1/2)) r)
  have hb : IntervalIntegrable b volume 0 T := (h₀.add (h₁.const_mul c)).const_mul M
  have hmap : Set.MapsTo (fun r : ℝ => T - r) (Set.Ioo 0 T) (Set.Ioo 0 T) := by
    intro r hr
    exact ⟨sub_pos.mpr hr.2, sub_lt_self _ hr.1⟩
  have hc := continuousOn_projectedWholeSpaceHeatKernel_apply hν (fun _ hx => hx.1)
    (hf.comp (continuous_const.sub continuous_id).continuousOn hmap)
  have hle (r : ℝ) (hr : r ∈ Set.Ioo 0 T) :
      ‖projectedWholeSpaceHeatKernel hν r (f (T - r))‖ ≤ b r := by
    have hk := norm_projectedWholeSpaceHeatKernel_le hν hr.1
    have h := ((projectedWholeSpaceHeatKernel hν r).le_opNorm _).trans
      (mul_le_mul hk (hM _ (hmap hr)) (norm_nonneg _) (by positivity))
    apply h.trans_eq
    dsimp [b, w, c]
    rw [Real.sqrt_mul hν.le, mul_inv, Real.rpow_neg hr.1.le, ← Real.sqrt_eq_rpow,
      Real.rpow_zero]
    ring
  obtain ⟨hg, hnorm⟩ := duhamel_integrable_of_majorant hT.le hc hb hle
  refine ⟨hg, hnorm.trans_eq ?_⟩
  dsimp only [b]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h₀ (h₁.const_mul c),
    intervalIntegral.integral_const_mul]
  dsimp only [w]
  rw [e₀, e₁]
  rw [show (1 : ℝ) + 0 + -(1 / 4) = 3 / 4 by norm_num,
    show (1 : ℝ) + -(1 / 2) + -(1 / 4) = 1 / 4 by norm_num]
  dsimp only [c]
  ring

section Convection

local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

private noncomputable def liftSpatialL2Map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (A : E →L[ℝ] SpatialL2) {C : ℝ}
    (h : ∀ v, MemLp (⇑(A v)) p volume ∧ (eLpNorm (A v) p volume).toReal ≤ C * ‖v‖) :
    E →L[ℝ] Lp Space p (volume : Measure Space) := by
  let m (v : E) := (h v).1
  let F (v : E) := (m v).toLp _
  let L : E →ₗ[ℝ] Lp Space p (volume : Measure Space) :=
    { toFun := F
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [(m (u + v)).coeFn_toLp, (m u).coeFn_toLp, (m v).coeFn_toLp,
          Lp.coeFn_add (F u) (F v), Lp.coeFn_add (A u) (A v)] with x hs hu hv hx hA
        change F (u + v) x = _
        rw [show F (u + v) x = A (u + v) x from hs, map_add, hA, hx, Pi.add_apply]
        exact congrArg₂ (· + ·) hu.symm hv.symm
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [(m (c • u)).coeFn_toLp, (m u).coeFn_toLp,
          Lp.coeFn_smul c (F u), Lp.coeFn_smul c (A u)] with x hs hu hx hA
        change F (c • u) x = (c • F u) x
        rw [show F (c • u) x = A (c • u) x from hs, map_smul, hA, hx, Pi.smul_apply]
        exact congrArg (c • ·) hu.symm }
  apply L.mkContinuous C
  intro v
  change ‖F v‖ ≤ _
  rw [Lp.norm_def, eLpNorm_congr_ae (m v).coeFn_toLp]
  exact (h v).2

/-- The spatial derivative of the positive-time projected heat kernel as an
actual L³-valued continuous linear map. Its L³ output represents the
same field as the weak derivative in the physical H¹ graph. -/
noncomputable def projectedHeatGradientL3 {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (j : Fin 3) :
    SpatialL2 →L[ℝ] Lp Space 3 (volume : Measure Space) := by
  let D : PhysicalH1Sigma →L[ℝ] SpatialL2 :=
    (PiLp.proj 2 (fun _ : Fin 4 => SpatialL2) j.succ).comp physicalH1SigmaGraph.toSubmodule.subtypeL
  let A := D.comp (projectedWholeSpaceHeatKernel hν t)
  exact liftSpatialL2Map A (fun v => projectedWholeSpaceHeatKernel_gradient_L3 hν ht v j)

theorem projectedHeatGradientL3_ae {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (j : Fin 3)
    (v : SpatialL2) : ⇑(projectedHeatGradientL3 hν ht j v) =ᵐ[volume]
      (projectedWholeSpaceHeatKernel hν t v).val j.succ :=
  (projectedWholeSpaceHeatKernel_gradient_L3 hν ht v j).1.coeFn_toLp

theorem projectedHeatGradientL3_factor {ν s t : ℝ} (hν : 0 < ν)
    (hs : 0 < s) (ht : 0 < t) (j : Fin 3) (v : SpatialL2) :
    projectedHeatGradientL3 hν (add_pos hs ht) j v =
      projectedHeatGradientL3 hν hs j ((projectedWholeSpaceHeatKernel hν t v).val 0) := by
  apply Lp.ext
  filter_upwards [projectedHeatGradientL3_ae hν (add_pos hs ht) j v,
    projectedHeatGradientL3_ae hν hs j ((projectedWholeSpaceHeatKernel hν t v).val 0)]
    with x hx hy
  rw [hx, hy, projectedWholeSpaceHeatKernel_velocity hν ht,
    projectedWholeSpaceHeatKernel_factor hν hs ht.le]

/-- The derivative kernel, extended by zero at nonpositive elapsed times. -/
noncomputable def projectedHeatGradientKernel {ν : ℝ} (hν : 0 < ν) (j : Fin 3) (t : ℝ) :
    SpatialL2 →L[ℝ] Lp Space 3 (volume : Measure Space) :=
  if ht : 0 < t then projectedHeatGradientL3 hν ht j else 0

theorem continuousOn_projectedHeatGradientKernel_apply {ν T : ℝ} (hν : 0 < ν)
    (j : Fin 3) {f : ℝ → SpatialL2} (hf : ContinuousOn f (Set.Ioo 0 T)) :
    ContinuousOn (fun r => projectedHeatGradientKernel hν j r (f r)) (Set.Ioo 0 T) := by
  intro t ht
  let s := t / 2
  have hs : 0 < s := half_pos ht.1
  have hst : s < t := half_lt_self ht.1
  have hshift : Set.MapsTo (fun z : ℝ => z + s) (Set.Ioo 0 (T - s)) (Set.Ioo 0 T) :=
    fun z hz => ⟨add_pos hz.1 hs, by linarith [hz.2]⟩
  have hf' := hf.comp (continuous_id.add continuous_const).continuousOn hshift
  have hheat := continuousOn_projectedWholeSpaceHeatKernel_apply hν (fun _ hx => hx.1) hf'
  have hback : Set.MapsTo (fun r : ℝ => r - s) (Set.Ioo s T) (Set.Ioo 0 (T - s)) :=
    fun r hr => ⟨sub_pos.mpr hr.1, sub_lt_sub_right hr.2 s⟩
  have hg : ContinuousOn (fun r : ℝ => projectedWholeSpaceHeatKernel hν (r - s) (f r))
      (Set.Ioo s T) := by
    simpa only [Function.comp_def, Pi.sub_apply, Pi.add_apply, id_eq, sub_add_cancel]
      using hheat.comp (continuous_id.sub continuous_const).continuousOn hback
  let V : PhysicalH1Sigma →L[ℝ] SpatialL2 :=
    (PiLp.proj 2 (fun _ : Fin 4 => SpatialL2) 0).comp physicalH1SigmaGraph.toSubmodule.subtypeL
  have he (r : ℝ) (hr : r ∈ Set.Ioo s T) :
      projectedHeatGradientKernel hν j r (f r) =
        projectedHeatGradientL3 hν hs j ((projectedWholeSpaceHeatKernel hν (r - s) (f r)).val 0) := by
    have hrs := sub_pos.mpr hr.1
    have h := projectedHeatGradientL3_factor hν hs hrs j (f r)
    rw [projectedHeatGradientKernel, dif_pos (hs.trans hr.1)]
    simpa only [show s + (r - s) = r by ring] using h
  have hc := (((projectedHeatGradientL3 hν hs j).comp V).continuous.comp_continuousOn hg)
  exact ((hc.congr he).continuousAt (Ioo_mem_nhds hst ht.2)).continuousWithinAt

/-- The derivative-kernel convolution is Bochner integrable in L³.
The bound is uniform in the positive horizon, hence acquires a factor
of T^(1/4) in the restart norm. -/
theorem projectedHeatGradient_weighted_duhamel {ν T M : ℝ} (hν : 0 < ν)
    (hT : 0 < T) (j : Fin 3) {f : ℝ → SpatialL2} (hf : ContinuousOn f (Set.Ioo 0 T))
    (hM : ∀ s ∈ Set.Ioo 0 T, ‖f s‖ ≤ M * s ^ (-(1 / 4) : ℝ)) :
    let C : ℝ := SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2
    let A := Real.sqrt (3 * C) * (ν / 2) ^ (-(3 / 4) : ℝ)
    let g := fun r => projectedHeatGradientKernel hν j r (f (T - r))
    IntervalIntegrable g volume 0 T ∧ ‖∫ r in (0 : ℝ)..T, g r‖ ≤
      (A * M) * ∫ z in (0 : ℝ)..1, z ^ (-(3 / 4) : ℝ) * (1 - z) ^ (-(1 / 4) : ℝ) := by
  let A := Real.sqrt (3 * (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 : ℝ)) *
    (ν / 2) ^ (-(3 / 4) : ℝ)
  let w := fun r : ℝ => r ^ (-(3 / 4) : ℝ) * (T - r) ^ (-(1 / 4) : ℝ)
  obtain ⟨hb, hi⟩ := duhamel_power_integral (T := T) (p := -(3/4)) (q := -(1/4)) hT
    (by norm_num) (by norm_num)
  change IntervalIntegrable w volume 0 T at hb
  have hmap : Set.MapsTo (fun r : ℝ => T - r) (Set.Ioo 0 T) (Set.Ioo 0 T) :=
    fun r hr => ⟨sub_pos.mpr hr.2, sub_lt_self _ hr.1⟩
  have hc := continuousOn_projectedHeatGradientKernel_apply hν j
    (hf.comp (continuous_const.sub continuous_id).continuousOn hmap)
  have hle (r : ℝ) (hr : r ∈ Set.Ioo 0 T) :
      ‖projectedHeatGradientKernel hν j r (f (T - r))‖ ≤ (A * M) * w r := by
    rw [projectedHeatGradientKernel, dif_pos hr.1, Lp.norm_def,
      eLpNorm_congr_ae (projectedHeatGradientL3_ae hν hr.1 j _)]
    apply (projectedWholeSpaceHeatKernel_gradient_L3 hν hr.1 _ j).2.trans
    have hA : 0 ≤ A := by dsimp [A]; positivity
    apply (mul_le_mul_of_nonneg_left (hM _ (hmap hr))
      (mul_nonneg hA (Real.rpow_nonneg hr.1.le (-(3 / 4) : ℝ)))).trans_eq
    dsimp [w]
    ring
  obtain ⟨hg, hn⟩ := duhamel_integrable_of_majorant hT.le hc (hb.const_mul (A * M)) hle
  refine ⟨hg, hn.trans_eq ?_⟩
  rw [intervalIntegral.integral_const_mul]
  dsimp only [w]
  rw [hi, show (1 : ℝ) + -(3 / 4) + -(1 / 4) = 0 by norm_num, Real.rpow_zero, one_mul]

/-- Equality of the physical representatives in L² and L³ is a closed
linear condition, since both norm topologies imply convergence in measure. -/
private def sameFieldL2L3 : Submodule ℝ (SpatialL2 × Lp Space 3 (volume : Measure Space)) where
  carrier := {z | ⇑z.1 =ᵐ[volume] ⇑z.2}
  zero_mem' := (Lp.coeFn_zero _ _ _).trans (Lp.coeFn_zero _ _ _).symm
  add_mem' := by
    intro x y hx hy
    change ⇑x.1 =ᵐ[volume] ⇑x.2 at hx
    change ⇑y.1 =ᵐ[volume] ⇑y.2 at hy
    exact (Lp.coeFn_add x.1 y.1).trans ((hx.add hy).trans (Lp.coeFn_add x.2 y.2).symm)
  smul_mem' := by
    intro c x hx
    change ⇑x.1 =ᵐ[volume] ⇑x.2 at hx
    exact (Lp.coeFn_smul c x.1).trans ((hx.const_smul c).trans (Lp.coeFn_smul c x.2).symm)

private theorem sameFieldL2L3_closed : IsClosed (sameFieldL2L3 : Set (SpatialL2 × Lp Space 3 (volume : Measure Space))) := by
  apply IsSeqClosed.isClosed
  intro u z hu hz
  have hfst : Tendsto (fun n => (u n).1) atTop (𝓝 z.1) :=
    (continuous_fst.tendsto z).comp hz
  have hsnd : Tendsto (fun n => (u n).2) atTop (𝓝 z.2) :=
    (continuous_snd.tendsto z).comp hz
  have h₂ := tendstoInMeasure_of_tendsto_Lp hfst
  have h₃ := tendstoInMeasure_of_tendsto_Lp hsnd
  exact tendstoInMeasure_ae_unique (h₂.congr_left fun n => hu n) h₃

private theorem integral_sameFieldL2L3 {T : ℝ} (hT : 0 < T)
    {u : ℝ → SpatialL2} {v : ℝ → Lp Space 3 (volume : Measure Space)}
    (hu : IntervalIntegrable u volume 0 T) (hv : IntervalIntegrable v volume 0 T)
    (he : ∀ r ∈ Set.Ioc 0 T, ⇑(u r) =ᵐ[volume] ⇑(v r)) :
    ⇑(∫ r in (0 : ℝ)..T, u r) =ᵐ[volume] ⇑(∫ r in (0 : ℝ)..T, v r) := by
  let I := Set.Ioc 0 T
  have hpos : volume I ≠ 0 := by
    simp [I, Real.volume_Ioc, ENNReal.ofReal_ne_zero_iff, hT]
  have hfinite : volume I ≠ ⊤ := by simp [I, Real.volume_Ioc]
  have hreal : volume.real I ≠ 0 := (ENNReal.toReal_pos hpos hfinite).ne'
  have ha : ∀ᵐ r ∂volume.restrict I, (u r, v r) ∈ sameFieldL2L3 :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall he)
  have h := sameFieldL2L3.convex.set_average_mem sameFieldL2L3_closed hpos hfinite ha
    (hu.1.prodMk hv.1)
  have hm := sameFieldL2L3.smul_mem (volume.real I) h
  rw [setAverage_eq, smul_inv_smul₀ hreal, integral_pair hu.1 hv.1] at hm
  rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
  exact hm

/-- After integration the L³ derivative convolution still represents
the weak derivative of the same physical H¹ Duhamel field. -/
theorem projectedHeatGradient_weighted_duhamel_ae {ν T M : ℝ} (hν : 0 < ν)
    (hT : 0 < T) (j : Fin 3) {f : ℝ → SpatialL2} (hf : ContinuousOn f (Set.Ioo 0 T))
    (hM : ∀ s ∈ Set.Ioo 0 T, ‖f s‖ ≤ M * s ^ (-(1 / 4) : ℝ)) :
    ⇑((∫ r in (0 : ℝ)..T, projectedWholeSpaceHeatKernel hν r (f (T - r))).val j.succ) =ᵐ[volume]
      ⇑(∫ r in (0 : ℝ)..T, projectedHeatGradientKernel hν j r (f (T - r))) := by
  let D : PhysicalH1Sigma →L[ℝ] SpatialL2 :=
    (PiLp.proj 2 (fun _ : Fin 4 => SpatialL2) j.succ).comp physicalH1SigmaGraph.toSubmodule.subtypeL
  let k := fun r => projectedWholeSpaceHeatKernel hν r (f (T - r))
  have hk := (projectedWholeSpaceHeat_weighted_duhamel hν hT hf hM).1
  have hd : IntervalIntegrable (fun r => D (k r)) volume 0 T :=
    ⟨D.integrable_comp hk.1, D.integrable_comp hk.2⟩
  have he := integral_sameFieldL2L3 hT hd (projectedHeatGradient_weighted_duhamel hν hT j hf hM).1
    (fun r hr => by
      rw [projectedHeatGradientKernel, dif_pos hr.1]
      exact (projectedHeatGradientL3_ae hν hr.1 j _).symm)
  change ⇑(D (∫ r in (0 : ℝ)..T, k r)) =ᵐ[volume] _
  rw [intervalIntegral.integral_of_le hT.le, ← D.integral_comp_comm hk.1]
  simpa only [intervalIntegral.integral_of_le hT.le] using he

private theorem convection_holder_exponents : ENNReal.HolderTriple 6 3 2 := by
  have h : Real.HolderTriple (6 : ℝ) 3 2 := by constructor <;> norm_num
  simpa using h.ennrealOfReal

/-- A coordinate of the physical convection is continuous bilinear from
velocity in L⁶ and a differentiated velocity in L³ into physical L². -/
noncomputable def convectionCoordinate (j : Fin 3) :
    Lp Space 6 (volume : Measure Space) →L[ℝ]
      Lp Space 3 (volume : Measure Space) →L[ℝ] SpatialL2 := by
  letI := convection_holder_exponents
  let B : Space →L[ℝ] Space →L[ℝ] Space :=
    (ContinuousLinearMap.lsmul ℝ ℝ).comp (innerSL ℝ (coordinateVector j))
  exact B.holderL volume 6 3 2

theorem norm_convectionCoordinate_le_one (j : Fin 3) : ‖convectionCoordinate j‖ ≤ 1 := by
  letI := convection_holder_exponents
  let A : ℝ →L[ℝ] Space →L[ℝ] Space := ContinuousLinearMap.lsmul ℝ ℝ
  let B := A.comp (innerSL ℝ (coordinateVector j))
  change ‖B.holderL volume 6 3 2‖ ≤ 1
  apply B.norm_holderL_le.trans
  apply (A.opNorm_comp_le (innerSL ℝ (coordinateVector j))).trans
  have hn : ‖coordinateVector j‖ = 1 := by
    change ‖EuclideanSpace.single j (1 : ℝ)‖ = 1
    simp
  rw [innerSL_apply_norm, hn, mul_one]
  exact ContinuousLinearMap.opNorm_lsmul_le

theorem convectionCoordinate_ae (j : Fin 3) (u : Lp Space 6 (volume : Measure Space))
    (g : Lp Space 3 (volume : Measure Space)) :
    ⇑(convectionCoordinate j u g) =ᵐ[volume] fun x =>
      inner ℝ (u x) (coordinateVector j) • g x := by
  letI := convection_holder_exponents
  let B : Space →L[ℝ] Space →L[ℝ] Space :=
    (ContinuousLinearMap.lsmul ℝ ℝ).comp (innerSL ℝ (coordinateVector j))
  filter_upwards [B.coeFn_holder (r := 2) u g] with x hx
  change B.holder 2 u g x = _
  rw [hx]
  change inner ℝ (coordinateVector j) (u x) • g x = _
  rw [real_inner_comm]

/-- Apply the projected Duhamel estimate to the bilinear convection of
time-dependent physical L⁶ and L³ inputs, given in elapsed-time coordinates. -/
theorem wholeSpaceHeat_convection_duhamel_bound
    {ν T M : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (u : ℝ → Lp Space 6 (volume : Measure Space))
    (g : Fin 3 → ℝ → Lp Space 3 (volume : Measure Space))
    (hu : ContinuousOn u (Set.Ioc 0 T)) (hg : ∀ j, ContinuousOn (g j) (Set.Ioc 0 T))
    (hM : ∀ s ∈ Set.Ioc 0 T,
      (∑ j, ‖u s‖ * ‖g j s‖) ≤ M) :
    let N := fun s => ∑ j, convectionCoordinate j (u s) (g j s)
    IntervalIntegrable (fun s => projectedWholeSpaceHeatKernel hν s (N s)) volume 0 T ∧
    ‖∫ s in (0 : ℝ)..T, projectedWholeSpaceHeatKernel hν s (N s)‖ ≤
      (T + 6 * (Real.sqrt ν)⁻¹ * Real.sqrt T) * M := by
  apply projectedWholeSpaceHeat_duhamel_bound hν hT
  · exact continuousOn_finsetSum _ fun j _ =>
      ((convectionCoordinate j).continuous.comp_continuousOn hu).clm_apply (hg j)
  · intro s hs
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ =>
      calc
        ‖convectionCoordinate j (u s) (g j s)‖ ≤ _ :=
          (convectionCoordinate j).le_opNorm₂ (u s) (g j s)
        _ ≤ ‖u s‖ * ‖g j s‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_of_le_one_left (norm_nonneg _) (norm_convectionCoordinate_le_one j)
      ).trans (hM s hs))

private theorem physicalH1Sigma_L6_bound (v : PhysicalH1Sigma) :
    let C : ℝ := SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2
    MemLp (⇑(v.val 0)) 6 volume ∧ (eLpNorm (v.val 0) 6 volume).toReal ≤
      (3 * C) * ‖v‖ := by
  let C := SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2
  have h := physical_eLpNorm_six_le_of_weak_gradient (physicalH1Sigma_weakGradient v)
  have hfin : (C : ℝ≥0∞) * ∑ j : Fin 3, ‖v.val j.succ‖ₑ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.sum_ne_top.mpr fun _ _ => enorm_ne_top)
  refine ⟨⟨Lp.aestronglyMeasurable _, lt_of_le_of_lt h hfin.lt_top⟩, ?_⟩
  have hb := ENNReal.toReal_mono hfin h
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_sum (fun j _ => enorm_ne_top),
    toReal_enorm] at hb
  have hj (j : Fin 3) : ‖v.val j.succ‖ ≤ ‖v‖ := PiLp.norm_apply_le v.val j.succ
  apply hb.trans
  change (C : ℝ) * (∑ j : Fin 3, ‖v.val j.succ‖) ≤ 3 * C * ‖v‖
  calc
    _ ≤ (C : ℝ) * (3 * ‖v‖) := by
      apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
      rw [Fin.sum_univ_three]
      linarith only [hj 0, hj 1, hj 2]
    _ = _ := by ring

/-- Sobolev embedding of the physical solenoidal graph in L⁶, acting on
the actual velocity representative. -/
noncomputable def physicalH1SigmaL6 : PhysicalH1Sigma →L[ℝ] Lp Space 6 (volume : Measure Space) :=
  liftSpatialL2Map ((PiLp.proj 2 (fun _ : Fin 4 => SpatialL2) 0).comp
    physicalH1SigmaGraph.toSubmodule.subtypeL) physicalH1Sigma_L6_bound

theorem physicalH1SigmaL6_ae (v : PhysicalH1Sigma) :
    ⇑(physicalH1SigmaL6 v) =ᵐ[volume] v.val 0 :=
  (physicalH1Sigma_L6_bound v).1.coeFn_toLp

/-- Restart paths have a physical H¹ trace at zero and bounded continuous
quarter-power-weighted L³ gradients on the positive part of the window. -/
abbrev RestartPathAmbient (T : ℝ) :=
  BoundedContinuousFunction (Set.Icc (0 : ℝ) T) PhysicalH1Sigma ×
    (Fin 3 → BoundedContinuousFunction (Set.Ioc (0 : ℝ) T) (Lp Space 3 (volume : Measure Space)))

private noncomputable def restartPathCoordinate {T : ℝ} (t : Set.Ioc (0 : ℝ) T) (j : Fin 3) :
    RestartPathAmbient T →L[ℝ] (SpatialL2 × Lp Space 3 (volume : Measure Space)) := by
  let d : PhysicalH1Sigma →L[ℝ] SpatialL2 := (PiLp.proj 2 (fun _ : Fin 4 => SpatialL2)
    j.succ).comp physicalH1SigmaGraph.toSubmodule.subtypeL
  let t₀ : Set.Icc (0 : ℝ) T := ⟨t.val, t.property.1.le, t.property.2⟩
  let U : RestartPathAmbient T →L[ℝ] SpatialL2 := (d.comp (BoundedContinuousFunction.evalCLM ℝ t₀)).comp
    (ContinuousLinearMap.fst ℝ _ _)
  let G : RestartPathAmbient T →L[ℝ] Lp Space 3 (volume : Measure Space) :=
    ((BoundedContinuousFunction.evalCLM ℝ t).comp
    (ContinuousLinearMap.proj (R := ℝ) j)).comp (ContinuousLinearMap.snd ℝ _ _)
  exact ((t.val ^ (1 / 4 : ℝ)) • U).prod G

/-- At each positive time the stored L³ component is the weighted physical
weak derivative of the same velocity. -/
noncomputable def restartPathGraph (T : ℝ) : ClosedSubmodule ℝ (RestartPathAmbient T) :=
  ⨅ t : Set.Ioc (0 : ℝ) T, ⨅ j : Fin 3,
    (⟨sameFieldL2L3, sameFieldL2L3_closed⟩ : ClosedSubmodule ℝ _).comap
      (restartPathCoordinate t j)

noncomputable abbrev PhysicalRestartPath (T : ℝ) := (restartPathGraph T).toSubmodule

instance physicalRestartPathComplete (T : ℝ) : CompleteSpace (PhysicalRestartPath T) :=
  (restartPathGraph T).isClosed.isComplete.completeSpace_coe

theorem restartPath_compatible {T : ℝ} (x : PhysicalRestartPath T)
    (t : Set.Ioc (0 : ℝ) T) (j : Fin 3) :
    let t₀ : Set.Icc (0 : ℝ) T := ⟨t.val, t.property.1.le, t.property.2⟩
    ⇑(t.val ^ (1 / 4 : ℝ) • (x.val.1 t₀).val j.succ) =ᵐ[volume] ⇑(x.val.2 j t) := by
  have hx : x.val ∈ restartPathGraph T := x.property
  simp only [restartPathGraph, ClosedSubmodule.mem_iInf, ClosedSubmodule.mem_comap] at hx
  exact hx t j

end Convection

/-- The selected restart bounds the fourth power of the coefficient of a
nonlinear term, leaving a positive margin for dissipation. -/
theorem SafeH1Restart.absorb_fourth_power_bound
    {S ν : ℝ} {a : SpatialL2} {u : Velocity} {G : WeakGradient}
    (r : SafeH1Restart S ν a u G) (hS : 0 < S) (hν : 0 < ν)
    {c : ℝ}
    (hbound : c ^ 4 ≤ S ^ 6 * velocityEnergy (u r.time) * gradientEnergy (G r.time)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ D N : ℝ, N ≤ c * D →
      N + ε * D ≤ ν * D := by
  have hp := r.small_product
  unfold productThreshold at hp
  have hpow : c ^ 4 < ν ^ 4 := by
    calc
      c ^ 4 ≤ S ^ 6 * velocityEnergy (u r.time) * gradientEnergy (G r.time) := hbound
      _ = (velocityEnergy (u r.time) * gradientEnergy (G r.time)) * S ^ 6 := by ring
      _ < ν ^ 4 := (lt_div_iff₀ (pow_pos hS 6)).mp hp
  have hc : c < ν := by
    by_contra! hle
    exact (not_le_of_gt hpow) (pow_le_pow_left₀ hν.le hle 4)
  refine ⟨ν - c, sub_pos.mpr hc, ?_⟩
  intro D N hN
  nlinarith only [hN]

/-- The coefficient obtained by interpolating the velocity between L²
and L⁶ and applying Sobolev once more to its derivative. Its fourth
power is the quantity used in the safe restart threshold. -/
theorem interpolated_convection_coefficient_pow_four
    {S E D : ℝ} (hS : 0 ≤ S) (hE : 0 ≤ E) (hD : 0 ≤ D) :
    (S * Real.sqrt (S * Real.sqrt E * Real.sqrt D)) ^ 4 = S ^ 6 * E * D := by
  have hn : 0 ≤ S * Real.sqrt E * Real.sqrt D := by positivity
  calc
    _ = S ^ 4 * (Real.sqrt (S * Real.sqrt E * Real.sqrt D) ^ 2) ^ 2 := by ring
    _ = _ := by
      rw [Real.sq_sqrt hn]
      simp only [mul_pow, Real.sq_sqrt hE, Real.sq_sqrt hD]
      ring

/-- The admissible energy product leaves a positive viscous margin for
the interpolated convection coefficient. -/
theorem SafeH1Restart.absorb_interpolated_convection
    {S ν : ℝ} {a : SpatialL2} {u : Velocity} {G : WeakGradient}
    (r : SafeH1Restart S ν a u G) (hS : 0 < S) (hν : 0 < ν)
    {D N : ℝ}
    (hN : N ≤ (S * Real.sqrt (S * Real.sqrt (velocityEnergy (u r.time)) *
      Real.sqrt (gradientEnergy (G r.time)))) * D) :
    ∃ ε : ℝ, 0 < ε ∧ N + ε * D ≤ ν * D := by
  have hE : 0 ≤ velocityEnergy (u r.time) := by unfold velocityEnergy; positivity
  have hpow := interpolated_convection_coefficient_pow_four hS.le hE
    (gradientEnergy_nonneg (G r.time))
  obtain ⟨ε, hε, hb⟩ := r.absorb_fourth_power_bound hS hν hpow.le
  exact ⟨ε, hε, hb D N hN⟩

/-- A nonnegative coefficient for the Laplacian-based convection bound,
expressed in the real energy variables. -/
theorem convection_coefficient_pow_four_le
    {C E D : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (hD : 0 ≤ D) :
    (3 * C * Real.sqrt (C * Real.sqrt E * Real.sqrt (3 * D))) ^ 4 ≤
      (3 * C) ^ 6 * E * D := by
  have hD' : 0 ≤ 3 * D := by positivity
  have hn : 0 ≤ C * Real.sqrt E * Real.sqrt (3 * D) := by positivity
  calc
    _ = (3 * C) ^ 4 * (Real.sqrt (C * Real.sqrt E * Real.sqrt (3 * D)) ^ 2) ^ 2 := by ring
    _ = 243 * (C ^ 6 * E * D) := by
      rw [Real.sq_sqrt hn]
      simp only [mul_pow, Real.sq_sqrt hE, Real.sq_sqrt hD']
      ring
    _ ≤ 729 * (C ^ 6 * E * D) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

/-- Absorb the coefficient of the physical Laplacian estimate using the
safe threshold with the enlarged Sobolev constant. -/
theorem SafeH1Restart.absorb_laplacian_convection_coefficient
    {C ν : ℝ} {a : SpatialL2} {u : Velocity} {G : WeakGradient}
    (r : SafeH1Restart (3 * C) ν a u G) (hC : 0 < C) (hν : 0 < ν)
    {D N : ℝ}
    (hN : N ≤ (3 * C * Real.sqrt (C * Real.sqrt (velocityEnergy (u r.time)) *
      Real.sqrt (3 * gradientEnergy (G r.time)))) * D) :
    ∃ ε : ℝ, 0 < ε ∧ N + ε * D ≤ ν * D := by
  have hE : 0 ≤ velocityEnergy (u r.time) := by unfold velocityEnergy; positivity
  obtain ⟨ε, hε, hb⟩ := r.absorb_fourth_power_bound (by positivity) hν
    (convection_coefficient_pow_four_le hC.le hE (gradientEnergy_nonneg (G r.time)))
  exact ⟨ε, hε, hb D N hN⟩

/-- At the selected restart, the physical convection pairing is absorbed
by viscosity whenever the trace also has square-integrable second derivatives. -/
theorem SafeH1Restart.absorb_physical_laplacian_pairing
    {ν : ℝ} {a : SpatialL2} {u : Velocity} {G : WeakGradient}
    (hν : 0 < ν)
    (hC : 0 < (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 : ℝ))
    (r : SafeH1Restart
      (3 * (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 : ℝ)) ν a u G)
    {H : Fin 3 → Fin 3 → SpatialL2}
    (hG : SpatialWeakGradient (u r.time) (G r.time))
    (hH : ∀ j, SpatialWeakGradient (G r.time j) (H j)) :
    let D : SpatialL2 := ∑ j : Fin 3, H j j
    ∃ ε : ℝ, 0 < ε ∧
      |∫ x : Space, inner ℝ
          (∑ j : Fin 3, inner ℝ (u r.time x) (coordinateVector j) • G r.time j x)
          (D x)| + ε * ‖D‖ ^ 2 ≤ ν * ‖D‖ ^ 2 := by
  dsimp only
  exact r.absorb_laplacian_convection_coefficient hC hν
    (physical_convection_laplacian_pairing_le hG hH)

/-- For a strong evolution whose kinetic energy and enstrophy are bounded
by their restart values, the selected trace supplies one viscous margin
valid throughout the evolution. -/
theorem SafeH1Restart.uniform_enstrophy_margin
    {C ν : ℝ} {a : SpatialL2} {u : Velocity} {G : WeakGradient}
    (r : SafeH1Restart (3 * C) ν a u G) (hC : 0 < C) (hν : 0 < ν) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ E D L N : ℝ,
      0 ≤ E → E ≤ velocityEnergy (u r.time) →
      0 ≤ D → D ≤ gradientEnergy (G r.time) → 0 ≤ L →
      N ≤ (3 * C * Real.sqrt (C * Real.sqrt E * Real.sqrt (3 * D))) * L →
      N + ε * L ≤ ν * L := by
  have he : 0 ≤ velocityEnergy (u r.time) := by unfold velocityEnergy; positivity
  obtain ⟨ε, hε, hb⟩ := r.absorb_fourth_power_bound (by positivity) hν
    (convection_coefficient_pow_four_le hC.le he (gradientEnergy_nonneg (G r.time)))
  refine ⟨ε, hε, ?_⟩
  intro E D L N hE he' hD hd' hL hN
  apply hb L N
  refine hN.trans ?_
  gcongr

/-- A continuous enstrophy profile cannot cross a strict barrier when its
derivative is nonpositive throughout the region below the barrier. -/
theorem antitoneOn_of_deriv_nonpos_below_barrier
    {y d : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b) (ha : y a < B)
    (hy : ContinuousOn y (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt y (d t) t)
    (hdec : ∀ t ∈ Set.Ioo a b, y t < B → d t ≤ 0) :
    AntitoneOn y (Set.Icc a b) := by
  have anti (r : ℝ) (hr : r ≤ b)
      (hbelow : ∀ t ∈ Set.Ioo a r, y t < B) : AntitoneOn y (Set.Icc a r) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a r)
      (hy.mono (Set.Icc_subset_Icc le_rfl hr)) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t ⟨ht.1, ht.2.trans_le hr⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht' : t ∈ Set.Ioo a b := ⟨ht.1, ht.2.trans_le hr⟩
      rw [(hderiv t ht').deriv]
      exact hdec t ht' (hbelow t ht)
  let A := Set.Icc a b ∩ y ⁻¹' Set.Ici B
  have hclosed : IsClosed A := hy.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hcompact : IsCompact A := isCompact_Icc.of_isClosed_subset hclosed Set.inter_subset_left
  have hempty : ¬ A.Nonempty := by
    intro hn
    obtain ⟨r, hr, hmin⟩ := hcompact.exists_isMinOn hn continuous_id.continuousOn
    have hr' : r ∈ Set.Icc a b := hr.1
    have hrB : B ≤ y r := hr.2
    have hbelow (t : ℝ) (ht : t ∈ Set.Ioo a r) : y t < B := by
      by_contra! hBt
      have htA : t ∈ A := ⟨⟨ht.1.le, ht.2.le.trans hr'.2⟩, hBt⟩
      exact (not_le_of_gt ht.2) (hmin htA)
    have hle := anti r hr'.2 hbelow
      (show a ∈ Set.Icc a r from ⟨le_rfl, hr'.1⟩)
      (show r ∈ Set.Icc a r from ⟨hr'.1, le_rfl⟩) hr'.1
    exact (not_le_of_gt ha) (hrB.trans hle)
  exact anti b le_rfl fun t ht =>
    lt_of_not_ge fun hBt => hempty ⟨t, ⟨ht.1.le, ht.2.le⟩, hBt⟩

/-- The strong enstrophy inequality and the kinetic energy bound propagate
the subcritical restart enstrophy throughout the interval. -/
theorem antitoneOn_enstrophy_of_laplacian_inequality
    {E D L d : ℝ → ℝ} {a b C ν : ℝ} (hab : a ≤ b) (hC : 0 < C) (hν : 0 < ν)
    (hsmall : E a * D a < productThreshold (3 * C) ν)
    (hEa : 0 ≤ E a) (hD : ContinuousOn D (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt D (d t) t)
    (henergy : ∀ t ∈ Set.Ioo a b, 0 ≤ E t ∧ E t ≤ E a)
    (hpositive : ∀ t ∈ Set.Ioo a b, 0 ≤ D t ∧ 0 ≤ L t)
    (hineq : ∀ t ∈ Set.Ioo a b,
      d t + ν * L t ≤
        (3 * C * Real.sqrt (C * Real.sqrt (E t) * Real.sqrt (3 * D t))) * L t) :
    AntitoneOn D (Set.Icc a b) := by
  obtain ⟨B, hB, hEB⟩ : ∃ B, D a < B ∧ E a * B < productThreshold (3 * C) ν := by
    rcases hEa.eq_or_lt with he | he
    · refine ⟨D a + 1, lt_add_one _, ?_⟩
      simpa only [← he, zero_mul] using productThreshold_pos (by positivity : 0 < 3 * C) hν
    · have hlt : D a < productThreshold (3 * C) ν / E a :=
        (lt_div_iff₀ he).mpr (by simpa only [mul_comm] using hsmall)
      obtain ⟨B, h₁, h₂⟩ := exists_between hlt
      exact ⟨B, h₁, by simpa only [mul_comm] using (lt_div_iff₀ he).mp h₂⟩
  apply antitoneOn_of_deriv_nonpos_below_barrier hab hB hD hderiv
  intro t ht htB
  obtain ⟨he, he'⟩ := henergy t ht
  obtain ⟨hd, hL⟩ := hpositive t ht
  have hp : E t * D t < productThreshold (3 * C) ν :=
    lt_of_le_of_lt (mul_le_mul he' htB.le hd hEa) hEB
  have hpow := convection_coefficient_pow_four_le hC.le he hd
  have hpow' : (3 * C * Real.sqrt (C * Real.sqrt (E t) * Real.sqrt (3 * D t))) ^ 4 < ν ^ 4 := by
    unfold productThreshold at hp
    apply hpow.trans_lt
    rw [mul_assoc, mul_comm ((3 * C) ^ 6)]
    exact (lt_div_iff₀ (by positivity)).mp hp
  have hc : 3 * C * Real.sqrt (C * Real.sqrt (E t) * Real.sqrt (3 * D t)) < ν := by
    by_contra! hle
    exact (not_le_of_gt hpow') (pow_le_pow_left₀ hν.le hle 4)
  have hmul := mul_le_mul_of_nonneg_right hc.le hL
  linarith only [hineq t ht, hmul]

/-- Integrate a pointwise enstrophy dissipation inequality through the
closed interval, including the initial trace. -/
theorem enstrophy_integral_bound_of_differential
    {D d L : ℝ → ℝ} {a b ε : ℝ} (hab : a ≤ b)
    (hD : ContinuousOn D (Set.Icc a b))
    (hi : IntervalIntegrable L volume a b) (hL : ContinuousOn L (Set.Ioo a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt D (2 * d t) t)
    (hbalance : ∀ t ∈ Set.Ioo a b, d t + ε * L t ≤ 0) :
    ∀ t ∈ Set.Icc a b, D t + (2 * ε) * (∫ s in a..t, L s) ≤ D a := by
  let P (t : ℝ) := ∫ s in a..t, L s
  have hc : ContinuousOn P (Set.Icc a b) := by
    simpa only [Set.uIcc_of_le hab] using
      (intervalIntegral.continuousOn_primitive_interval' hi
        (Set.left_mem_uIcc : a ∈ Set.uIcc a b))
  have hd (t : ℝ) (ht : t ∈ Set.Ioo a b) : HasDerivAt P (L t) t := by
    have hit : IntervalIntegrable L volume a t := hi.mono_set (by
      rw [Set.uIcc_of_le ht.1.le, Set.uIcc_of_le hab]
      exact Set.Icc_subset_Icc le_rfl ht.2.le)
    have hm : StronglyMeasurableAtFilter L (𝓝 t) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hL t ht
    exact intervalIntegral.integral_hasDerivAt_right hit hm
      (hL.continuousAt (Ioo_mem_nhds ht.1 ht.2))
  have hQ (t : ℝ) (ht : t ∈ Set.Ioo a b) :
      HasDerivAt (fun x => D x + (2 * ε) * P x) (2 * d t + (2 * ε) * L t) t :=
    (hderiv t ht).add ((hd t ht).const_mul (2 * ε))
  have hanti : AntitoneOn (fun t => D t + (2 * ε) * P t) (Set.Icc a b) := by
    have hQc : ContinuousOn (fun t => D t + (2 * ε) * P t) (Set.Icc a b) :=
      hD.add (continuousOn_const.mul hc)
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hQc
    · intro t ht
      rw [interior_Icc] at ht
      exact (hQ t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hQ t ht).deriv]
      linarith only [hbalance t ht]
  intro t ht
  simpa only [P, intervalIntegral.integral_same, mul_zero, add_zero] using
    hanti (show a ∈ Set.Icc a b from ⟨le_rfl, hab⟩) ht ht.1

/-- Propagate the enstrophy bound on an interval where the physical
strong balance and the kinetic energy bound hold from the restart. -/
theorem SafeH1Restart.enstrophy_dissipation_of_physical_balance
    {ν : ℝ} {a : SpatialL2} {u : Velocity} {G : WeakGradient}
    (hν : 0 < ν)
    (hC : 0 < (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 : ℝ))
    (r : SafeH1Restart
      (3 * (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 : ℝ)) ν a u G)
    {T : ℝ} (hT : r.time ≤ T)
    {v : Velocity} {K : WeakGradient} {H : ℝ → Fin 3 → Fin 3 → SpatialL2} {d : ℝ → ℝ}
    (hv : v r.time = u r.time) (hK : K r.time = G r.time)
    (henergy : ∀ t ∈ Set.Ioo r.time T, velocityEnergy (v t) ≤ velocityEnergy (v r.time))
    (hcont : ContinuousOn (fun t => gradientEnergy (K t)) (Set.Icc r.time T))
    (hderiv : ∀ t ∈ Set.Ioo r.time T, HasDerivAt (fun s => gradientEnergy (K s)) (2 * d t) t)
    (hgrad : ∀ t ∈ Set.Ioo r.time T, SpatialWeakGradient (v t) (K t))
    (hhess : ∀ t ∈ Set.Ioo r.time T, ∀ j, SpatialWeakGradient (K t j) (H t j))
    (hbalance : ∀ t ∈ Set.Ioo r.time T,
      let L : SpatialL2 := ∑ j : Fin 3, H t j j
      d t + ν * ‖L‖ ^ 2 ≤
        ∫ x : Space, inner ℝ
          (∑ j : Fin 3, inner ℝ (v t x) (coordinateVector j) • K t j x) (L x)) :
    AntitoneOn (fun t => gradientEnergy (K t)) (Set.Icc r.time T) ∧
      ∃ ε : ℝ, 0 < ε ∧
        (∀ t ∈ Set.Ioo r.time T, d t + ε * ‖∑ j : Fin 3, H t j j‖ ^ 2 ≤ 0) ∧
        (let L (t : ℝ) : ℝ := ‖∑ j : Fin 3, H t j j‖ ^ 2
         IntervalIntegrable L volume r.time T → ContinuousOn L (Set.Ioo r.time T) →
         ∀ t ∈ Set.Icc r.time T,
           gradientEnergy (K t) + (2 * ε) * (∫ s in r.time..t, L s) ≤
             gradientEnergy (G r.time)) := by
  let C : ℝ := SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2
  let L (t : ℝ) : ℝ := ‖∑ j : Fin 3, H t j j‖ ^ 2
  have he (t : ℝ) : 0 ≤ velocityEnergy (v t) := by unfold velocityEnergy; positivity
  have hp (t : ℝ) (ht : t ∈ Set.Ioo r.time T) :
      d t + ν * L t ≤
        (3 * C * Real.sqrt (C * Real.sqrt (velocityEnergy (v t)) *
          Real.sqrt (3 * gradientEnergy (K t)))) * L t := by
    exact (hbalance t ht).trans ((le_abs_self _).trans
      (physical_convection_laplacian_pairing_le (hgrad t ht) (hhess t ht)))
  have ha : AntitoneOn (fun t => gradientEnergy (K t)) (Set.Icc r.time T) := by
    refine antitoneOn_enstrophy_of_laplacian_inequality
      (E := fun t => velocityEnergy (v t)) (L := fun t => 2 * L t)
      hT hC hν (by simpa only [hv, hK] using r.small_product)
      (he _) hcont hderiv (fun t ht => ⟨he t, henergy t ht⟩) ?_ ?_
    · intro t _
      exact ⟨gradientEnergy_nonneg (K t), by dsimp [L]; positivity⟩
    · intro t ht
      linarith only [hp t ht]
  obtain ⟨ε, hε, hm⟩ := r.uniform_enstrophy_margin hC hν
  have hd : ∀ t ∈ Set.Ioo r.time T, d t + ε * L t ≤ 0 := by
    intro t ht
    have hD := ha (show r.time ∈ Set.Icc r.time T from ⟨le_rfl, hT⟩)
      (show t ∈ Set.Icc r.time T from ⟨ht.1.le, ht.2.le⟩) ht.1.le
    have hh := hm (velocityEnergy (v t)) (gradientEnergy (K t)) (L t) (d t + ν * L t)
      (he t) (by simpa only [hv] using henergy t ht)
      (gradientEnergy_nonneg _) (by simpa only [hK] using hD)
      (by dsimp [L]; positivity) (hp t ht)
    linarith only [hh]
  refine ⟨ha, ε, hε, hd, ?_⟩
  dsimp only
  intro hi hL t ht
  simpa only [hK] using enstrophy_integral_bound_of_differential
    hT hcont hi hL hderiv hd t ht

/-- The integrated enstrophy inequality and the kinetic energy bound control
the actual solenoidal H¹ norm and the accumulated Laplacian dissipation. -/
theorem SafeH1Restart.physicalH1_budget_of_differential
    {S ν : ℝ} {a : SpatialL2} {u : Velocity} {G : WeakGradient}
    (r : SafeH1Restart S ν a u G) {T ε : ℝ} (hT : r.time ≤ T)
    {v : Velocity} {K : WeakGradient} {d L : ℝ → ℝ}
    (htrace : K r.time = G r.time)
    (henergy : ∀ t ∈ Set.Icc r.time T, velocityEnergy (v t) ≤ velocityEnergy (u r.time))
    (hcont : ContinuousOn (fun t => gradientEnergy (K t)) (Set.Icc r.time T))
    (hi : IntervalIntegrable L volume r.time T) (hL : ContinuousOn L (Set.Ioo r.time T))
    (hderiv : ∀ t ∈ Set.Ioo r.time T, HasDerivAt (fun s => gradientEnergy (K s)) (2 * d t) t)
    (hbalance : ∀ t ∈ Set.Ioo r.time T, d t + ε * L t ≤ 0) :
    ∀ t ∈ Set.Icc r.time T, ∀ (hg : SpatialWeakGradient (v t) (K t)) (hs : Solenoidal (v t)),
      ‖physicalH1SigmaOfWeakGradient (v t) (K t) hg hs‖ ^ 2 +
        (2 * ε) * (∫ s in r.time..t, L s) ≤ ‖r.datum‖ ^ 2 := by
  intro t ht hg hs
  have hb := enstrophy_integral_bound_of_differential hT hcont hi hL hderiv hbalance t ht
  rw [htrace] at hb
  rw [r.datum_norm_sq, physicalH1Sigma_norm_sq]
  simp only [physicalH1SigmaOfWeakGradient_velocity, physicalH1SigmaOfWeakGradient_gradient]
  have he := henergy t ht
  simp only [velocityEnergy, gradientEnergy] at hb he ⊢
  linarith only [hb, he]

/-- On the whole space, the exact safe H1 restart gives a datum-uniform
cutoff for all original Leray--Hopf trajectories, provided the strong
continuation result propagates the requested tail conclusions from that restart. -/
theorem conditional_tail_after_safe_h1_restart
    {S ν : ℝ} {a : SpatialL2}
    (hS : 0 < S) (hν : 0 < ν) (ha : a ≠ 0)
    (Tail : Velocity → WeakGradient → ℝ → Prop)
    (hexists : ∃ u G, LerayHopf ν a u G)
    (hcontinue : ∀ u G, LerayHopf ν a u G →
      ∀ r : SafeH1Restart S ν a u G, ∀ t, r.time < t → Tail u G t) :
    (∃ u G, LerayHopf ν a u G) ∧
      ∀ u G, LerayHopf ν a u G → ∀ t, safeCutoff S ‖a‖ ν < t → Tail u G t := by
  refine ⟨hexists, ?_⟩
  intro u G h t ht
  obtain ⟨r⟩ := h.exists_safe_h1_restart hS hν ha
  exact hcontinue u G h r t (r.time_lt_cutoff.trans ht)

/-- Once a whole-space trajectory reaches zero at an admissible energy
start, the subsequent velocity and accumulated dissipation vanish. -/
theorem EnergyStart.zero_tail_of_zero_trace
    {ν s : ℝ} {u : Velocity} {G : WeakGradient}
    (hν : 0 < ν) (hstart : EnergyStart ν u G s) (hs : u s = 0)
    {t : ℝ} (ht : s ≤ t) :
    u t = 0 ∧ (∫ r in s..t, gradientEnergy (G r)) = 0 := by
  have hd : 0 ≤ ∫ r in s..t, gradientEnergy (G r) :=
    intervalIntegral.integral_nonneg_of_forall ht (fun r => gradientEnergy_nonneg (G r))
  have hprod : 0 ≤ 2 * ν * (∫ r in s..t, gradientEnergy (G r)) :=
    mul_nonneg (by positivity) hd
  have hbound : ‖u t‖ ^ 2 + 2 * ν * (∫ r in s..t, gradientEnergy (G r)) ≤ 0 := by
    simpa [hs, velocityEnergy] using hstart t ht
  have hn : ‖u t‖ = 0 := by nlinarith
  refine ⟨norm_eq_zero.mp hn, le_antisymm ?_ hd⟩
  apply nonpos_of_mul_nonpos_right _ (show 0 < 2 * ν by positivity)
  simpa [hn] using hbound

/-- A zero whole-space datum has zero velocity and zero accumulated
dissipation. Every Leray--Hopf future from a nonnegative restart trace
agrees with the original velocity at all nonnegative shifted times. -/
theorem LerayHopf.zero_datum_tail
    {ν : ℝ} {u : Velocity} {G : WeakGradient}
    (h : LerayHopf ν 0 u G) (hν : 0 < ν) :
    (∀ t : ℝ, 0 ≤ t → u t = 0 ∧ (∫ r in (0 : ℝ)..t, gradientEnergy (G r)) = 0) ∧
    ∀ δ : ℝ, 0 ≤ δ → ∀ v H, LerayHopf ν (u δ) v H →
      ∀ t : ℝ, 0 ≤ t → v t = u (δ + t) := by
  have htail (t : Real) (ht : 0 <= t) := h.energyStart_zero.zero_tail_of_zero_trace hν h.initial ht
  refine ⟨htail, ?_⟩
  intro δ hδ v H hv t ht
  rw [(htail _ (add_nonneg hδ ht)).1]
  exact hv.eq_zero_of_initial_eq_zero hν.le (htail _ hδ).1 ht

/-- Energy equality from any nonnegative restart time for an original
whole-space Leray--Hopf trajectory with zero initial datum. -/
theorem LerayHopf.zero_datum_restart_energy_equality
    {ν : ℝ} {u : Velocity} {G : WeakGradient}
    (h : LerayHopf ν 0 u G) (hν : 0 < ν)
    {δ t : ℝ} (hδ : 0 ≤ δ) (ht : δ ≤ t) :
    velocityEnergy (u t) + 2 * ν * (∫ r in δ..t, gradientEnergy (G r)) =
      velocityEnergy (u δ) := by
  have ht0 : 0 ≤ t := hδ.trans ht
  have hint : ∀ r : ℝ, 0 ≤ r →
      IntervalIntegrable (fun s => gradientEnergy (G s)) volume 0 r := by
    intro r hr
    rcases hr.eq_or_lt with heq | hpos
    · subst r
      exact IntervalIntegrable.refl
    · exact h.energyProfile.gradientEnergy_intervalIntegrable hpos
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hint δ hδ) ((hint δ hδ).symm.trans (hint t ht0))
  obtain ⟨huδ, hdissδ⟩ := (h.zero_datum_tail hν).1 δ hδ
  obtain ⟨hut, hdisst⟩ := (h.zero_datum_tail hν).1 t ht0
  have hdiss : (∫ r in δ..t, gradientEnergy (G r)) = 0 := by
    simpa [hdissδ, hdisst] using hadd
  simp [hut, huδ, hdiss]

/-- The zero whole-space datum admits the zero velocity and weak gradient
in the physical Leray--Hopf class. -/
theorem lerayHopf_zero (ν : ℝ) :
    LerayHopf ν 0 (fun _ => 0) (fun _ _ => 0) := by
  have hz : (fun x : Space => (0 : SpatialL2) x) =ᵐ[volume] fun _ => (0 : Space) :=
    Lp.coeFn_zero Space 2 (volume : Measure Space)
  have htime (φ : MomentumTest) (t : ℝ) :
      momentumTimeIntegrand (fun _ => 0) φ t =ᵐ[volume] fun _ => (0 : ℝ) := by
    filter_upwards [hz] with x hx
    simp [momentumTimeIntegrand, hx]
  have hconv (φ : MomentumTest) (t : ℝ) :
      momentumConvectionIntegrand (fun _ => 0) φ t =ᵐ[volume] fun _ => (0 : ℝ) := by
    filter_upwards [hz] with x hx
    simp [momentumConvectionIntegrand, hx]
  have hdiss (φ : MomentumTest) (t : ℝ) :
      momentumDissipationIntegrand (fun _ _ => 0) φ t =ᵐ[volume] fun _ => (0 : ℝ) := by
    filter_upwards [hz] with x hx
    simp [momentumDissipationIntegrand, hx]
  have itime (φ : MomentumTest) (t : ℝ) :
      (∫ x : Space, momentumTimeIntegrand (fun _ => 0) φ t x) = 0 := by
    simpa using integral_congr_ae (htime φ t)
  have iconv (φ : MomentumTest) (t : ℝ) :
      (∫ x : Space, momentumConvectionIntegrand (fun _ => 0) φ t x) = 0 := by
    simpa using integral_congr_ae (hconv φ t)
  have idiss (φ : MomentumTest) (t : ℝ) :
      (∫ x : Space, momentumDissipationIntegrand (fun _ _ => 0) φ t x) = 0 := by
    simpa using integral_congr_ae (hdiss φ t)
  refine {
    momentum := ?_
    initial := rfl
    solenoidal := ?_
    velocity_aestronglyMeasurable := ?_
    gradient_memLp := ?_
    spatial_weak_gradient := ?_
    weak_continuity := ?_
    energy_initial := ?_
    energy_starts := ?_
  }
  · refine ⟨?_, ?_, ?_⟩
    · intro φ t _
      exact ⟨(by simp : Integrable (fun _ : Space => (0 : ℝ))).congr (htime φ t).symm,
        (by simp : Integrable (fun _ : Space => (0 : ℝ))).congr (hconv φ t).symm,
        (by simp : Integrable (fun _ : Space => (0 : ℝ))).congr (hdiss φ t).symm⟩
    · intro φ
      simp only [itime, iconv, idiss]
      simp
    · intro φ
      simp [itime, iconv, idiss]
  · intro _ _ ψ _ _
    have h : (fun x : Space => inner ℝ ((0 : SpatialL2) x) (scalarGradient ψ x))
        =ᵐ[volume] fun _ => (0 : ℝ) := by
      filter_upwards [hz] with x hx
      simp [hx]
    exact ⟨(by simp : Integrable (fun _ : Space => (0 : ℝ))).congr h.symm,
      by simpa using integral_congr_ae h⟩
  · intro R _
    exact aestronglyMeasurable_const
  · intro R _ j
    exact MemLp.zero
  · intro R _
    filter_upwards with t
    intro j ψ _ _
    have ha : (fun x : Space => fderiv ℝ ψ x (coordinateVector j) • ((0 : SpatialL2) x))
        =ᵐ[volume] fun _ => (0 : Space) := by
      filter_upwards [hz] with x hx
      simp [hx]
    have hb : (fun x : Space => ψ x • ((0 : SpatialL2) x))
        =ᵐ[volume] fun _ => (0 : Space) := by
      filter_upwards [hz] with x hx
      simp [hx]
    simp [integral_congr_ae ha, integral_congr_ae hb]
  · intro b
    simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Set.Ici 0))
  · intro t ht
    simp [velocityEnergy, gradientEnergy]
  · intro R _
    filter_upwards with s
    intro t ht
    simp [velocityEnergy, gradientEnergy]

/-- Weak continuity upgrades almost-everywhere comparison on a nontrivial
restart interval to equality of the original physical L2 velocities, including
both endpoints. It suffices to compare scalar pairings with a fixed test vector. -/
theorem LerayHopf.eqOn_Icc_of_ae_eq
    {ν : ℝ} {a b : SpatialL2} {u v : Velocity} {G H : WeakGradient}
    (hu : LerayHopf ν a u G) (hv : LerayHopf ν b v H)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (hmatch : u =ᵐ[volume.restrict (Set.Icc s t)] v) :
    Set.EqOn u v (Set.Icc s t) := by
  intro r hr
  let z : SpatialL2 := u r - v r
  have hpair : (fun q => inner ℝ (u q) z) =ᵐ[volume.restrict (Set.Icc s t)]
      (fun q => inner ℝ (v q) z) :=
    hmatch.mono (fun q hq => congrArg (fun w : SpatialL2 => inner ℝ w z) hq)
  have hsubset : Set.Icc s t ⊆ Set.Ici (0 : ℝ) :=
    fun _ hq => hs.trans hq.1
  have heq : inner ℝ (u r) z = inner ℝ (v r) z :=
    (Measure.eqOn_Icc_of_ae_eq volume hst.ne hpair
      ((hu.weak_continuity z).mono hsubset) ((hv.weak_continuity z).mono hsubset)) hr
  have hz : inner ℝ z z = 0 := by
    change inner ℝ (u r - v r) z = 0
    rw [inner_sub_left, heq, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

/-- Almost-everywhere weak--strong agreement on a future half-line
gives equality at every time, including the initial restart trace. -/
theorem LerayHopf.eqOn_Ici_of_ae_eq
    {ν : ℝ} {a b : SpatialL2} {u v : Velocity} {G H : WeakGradient}
    (hu : LerayHopf ν a u G) (hv : LerayHopf ν b v H)
    {s : ℝ} (hs : 0 ≤ s)
    (hmatch : u =ᵐ[volume.restrict (Set.Ici s)] v) :
    Set.EqOn u v (Set.Ici s) := by
  intro t ht
  have hst : s < t + 1 := lt_of_le_of_lt ht (lt_add_one t)
  have hsub : Set.Icc s (t + 1) ⊆ Set.Ici s := fun _ h => h.1
  have hlocal : u =ᵐ[volume.restrict (Set.Icc s (t + 1))] v :=
    ae_mono (Measure.restrict_mono_set volume hsub) hmatch
  exact hu.eqOn_Icc_of_ae_eq hv hs hst hlocal ⟨ht, (lt_add_one t).le⟩


/-- A cross-energy lower bound meeting the sum of the two kinetic energies
forces agreement on the entire future, including the restart trace. -/
theorem LerayHopf.eqOn_Ici_of_ae_cross_energy_bound
    {ν : ℝ} {a b : SpatialL2} {u v : Velocity} {G H : WeakGradient}
    (hu : LerayHopf ν a u G) (hv : LerayHopf ν b v H)
    {s : ℝ} (hs : 0 ≤ s)
    (hcross : ∀ᵐ t ∂(volume.restrict (Set.Ici s)),
      velocityEnergy (u t) + velocityEnergy (v t) ≤ 2 * inner ℝ (u t) (v t)) :
    Set.EqOn u v (Set.Ici s) := by
  apply hu.eqOn_Ici_of_ae_eq hv hs
  filter_upwards [hcross] with t ht
  have hsq := norm_sub_sq_real (u t) (v t)
  have hz : ‖u t - v t‖ ^ 2 = 0 := by
    unfold velocityEnergy at ht
    nlinarith [sq_nonneg ‖u t - v t‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))


/-- Apply the comparison on the shifted Leray--Hopf path and recover
pointwise agreement in the original time variable. -/
theorem SafeH1Restart.eq_reference_of_ae_cross_energy_bound
    {S ν : ℝ} {a : SpatialL2} {u v : Velocity} {G H : WeakGradient}
    (r : SafeH1Restart S ν a u G) (hv : LerayHopf ν (u r.time) v H)
    (hcross : ∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))),
      velocityEnergy (u (t + r.time)) + velocityEnergy (v t) ≤
        2 * inner ℝ (u (t + r.time)) (v t)) :
    ∀ t, r.time ≤ t → u t = v (t - r.time) := by
  have hmatch := r.shifted_leray_hopf.eqOn_Ici_of_ae_cross_energy_bound hv le_rfl hcross
  intro t ht
  have heq := hmatch (show t - r.time ∈ Set.Ici (0 : ℝ) from sub_nonneg.mpr ht)
  change u (t - r.time + r.time) = v (t - r.time) at heq
  simpa only [sub_add_cancel] using heq

end MethbokeAddon.QuasiFeffermanA
