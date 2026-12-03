import Spine.Bridges.M9_8_RelativeEquation
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # M9.8 · Spatial fluxes of the physical relative equation on compact tests -/

namespace AttackOnStokes.Bridges.M9_8

noncomputable section

open Set MeasureTheory PeriodicClassical
open scoped ContDiff InnerProductSpace Topology

variable {k : ℕ}

private theorem smooth_dir {f : XY k → ℝ} (hf : ContDiff ℝ ∞ f) (v : XY k) :
    ContDiff ℝ ∞ (fun z => fderiv ℝ f z v) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- Integration by parts for finitely many directional derivatives on the
physical product. The coefficients have zero summed directional derivative.
The cutoff supplies all the compact supports needed for integration. -/
private theorem integrate_transport_rows {ι : Type*} [Fintype ι] (v : ι → XY k)
    (a : ι → XY k → ℝ) (ha : ∀ i, ContDiff ℝ ∞ (a i))
    {ψ f : XY k → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hf : ContDiff ℝ ∞ f)
    (hdiv : ∀ z, ∑ i, fderiv ℝ (a i) z (v i) = 0) :
    ∫ z, ψ z * ∑ i, a i z * fderiv ℝ f z (v i) ∂(volume.prod volume) =
      -∫ z, f z * ∑ i, a i z * fderiv ℝ ψ z (v i) ∂(volume.prod volume) := by
  let μ : Measure (XY k) := volume.prod volume
  let b (i : ι) (z : XY k) := ψ z * a i z
  have hb (i : ι) : ContDiff ℝ ∞ (b i) := hψ.mul (ha i)
  have hc' (i : ι) : HasCompactSupport (b i) := hc.mul_right
  have hL (i : ι) : Integrable (fun z => b i z * fderiv ℝ f z (v i)) μ :=
    ((hb i).continuous.mul (smooth_dir hf (v i)).continuous).integrable_of_hasCompactSupport
      (hc' i).mul_right
  have hR (i : ι) : Integrable (fun z => fderiv ℝ (b i) z (v i) * f z) μ :=
    ((smooth_dir (hb i) (v i)).continuous.mul hf.continuous).integrable_of_hasCompactSupport
      ((hc' i).fderiv_apply ℝ (v i)).mul_right
  have hparts (i : ι) : ∫ z, b i z * fderiv ℝ f z (v i) ∂μ =
      -∫ z, fderiv ℝ (b i) z (v i) * f z ∂μ :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hR i) (hL i)
      (((hb i).continuous.mul hf.continuous).integrable_of_hasCompactSupport (hc' i).mul_right)
      (fun z _ => (hb i).differentiable (by simp) z)
      (fun z _ => hf.differentiable (by simp) z)
  have hder (i : ι) (z : XY k) : fderiv ℝ (b i) z (v i) =
      ψ z * fderiv ℝ (a i) z (v i) + a i z * fderiv ℝ ψ z (v i) := by
    change fderiv ℝ (fun z => ψ z * a i z) z (v i) = _
    rw [fderiv_fun_mul (hψ.differentiable (by simp) z) ((ha i).differentiable (by simp) z)]
    rfl
  calc
    _ = ∫ z, ∑ i, b i z * fderiv ℝ f z (v i) ∂μ := by simp [μ, b, Finset.mul_sum, mul_assoc]
    _ = ∑ i, ∫ z, b i z * fderiv ℝ f z (v i) ∂μ :=
      integral_finsetSum _ (fun i _ => hL i)
    _ = -∑ i, ∫ z, fderiv ℝ (b i) z (v i) * f z ∂μ := by simp_rw [hparts, Finset.sum_neg_distrib]
    _ = -(∫ z, ∑ i, fderiv ℝ (b i) z (v i) * f z ∂μ) := by
      rw [integral_finsetSum _ (fun i _ => hR i)]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with z
      simp only [hder, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hdiv, mul_zero,
        zero_add, mul_comm (f z)]

private abbrev ProductIndex (k : ℕ) := Fin 3 ⊕ Fin (k+1)

private def axis : ProductIndex k → XY k :=
  Sum.elim (fun i => (coordinateVector i,0)) (fun j => (0,coordinateVector j))

private def coord : ProductIndex k → XY k →L[ℝ] ℝ :=
  Sum.elim (fun i => (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ X (Y k)))
    (fun j => (EuclideanSpace.proj j).comp (ContinuousLinearMap.snd ℝ X (Y k)))

private theorem sum_axes (w : XY k) : ∑ i, coord i w • axis i = w := by
  rw [Fintype.sum_sum_type]
  let L := ContinuousLinearMap.inl ℝ X (Y k)
  let R := ContinuousLinearMap.inr ℝ X (Y k)
  calc
    _ = L (∑ i, w.1 i • coordinateVector i) + R (∑ j, w.2 j • coordinateVector j) := by
      simp only [map_sum, map_smul]
      rfl
    _ = w := by simp [L,R,sum_coordinates]

private theorem sum_dir (f : XY k → ℝ) (z w : XY k) :
    ∑ i, coord i w * fderiv ℝ f z (axis i) = fderiv ℝ f z w := by
  conv_rhs => rw [← sum_axes w]
  simp only [map_sum, map_smul, smul_eq_mul]

private theorem partial_x {f : XY k → ℝ} (hf : ContDiff ℝ ∞ f) (z : XY k) (v : X) :
    fderiv ℝ f z (v,0) = fderiv ℝ (fun x => f (x,z.2)) z.1 v := by
  have H := (hf.differentiable (by simp) z).hasFDerivAt.comp z.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)
  exact (congrArg (fun L : X →L[ℝ] ℝ => L v) H.fderiv).symm

private theorem partial_y {f : XY k → ℝ} (hf : ContDiff ℝ ∞ f) (z : XY k) (v : Y k) :
    fderiv ℝ f z (0,v) = fderiv ℝ (fun y => f (z.1,y)) z.2 v := by
  have H := (hf.differentiable (by simp) z).hasFDerivAt.comp z.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
  exact (congrArg (fun L : Y k →L[ℝ] ℝ => L v) H.fderiv).symm

private theorem sum_dir_components {U : VF k} {t : ℝ} (hu : ContDiff ℝ ∞ (fun z => U (t,z)))
    (z : XY k) :
    ∑ i, fderiv ℝ (fun y => coord i (U (t,y))) z (axis i) = divergence U t z.1 z.2 := by
  rw [Fintype.sum_sum_type]
  unfold divergence
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have hs := (coord (Sum.inl i : ProductIndex k)).contDiff.comp hu
    exact (partial_x hs z (coordinateVector i)).trans
      (fderiv_component (hu.fst.comp (contDiff_id.prodMk contDiff_const)) i z.1 (coordinateVector i))
  · apply Finset.sum_congr rfl
    intro i _
    have hs := (coord (Sum.inr i : ProductIndex k)).contDiff.comp hu
    exact (partial_y hs z (coordinateVector i)).trans
      (fderiv_component (hu.snd.comp (contDiff_const.prodMk contDiff_id)) i z.2 (coordinateVector i))

/-- The compact spatial test moves the full derivative along a physical
solenoidal velocity onto the cutoff. The measure is the physical product
volume and the scalar and velocity may grow at infinity. -/
theorem cutoff_transport {U : VF k} {t : ℝ} (hu : ContDiff ℝ ∞ (fun z => U (t,z)))
    (hdiv : ∀ z : XY k, divergence U t z.1 z.2 = 0)
    {ψ f : XY k → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hf : ContDiff ℝ ∞ f) :
    ∫ z, ψ z * fderiv ℝ f z (U (t,z)) ∂(volume.prod volume) =
      -∫ z, f z * fderiv ℝ ψ z (U (t,z)) ∂(volume.prod volume) := by
  have H := integrate_transport_rows axis (fun i z => coord i (U (t,z)))
    (fun i => (coord i).contDiff.comp hu) hψ hc hf
    (fun z => (sum_dir_components hu z).trans (hdiv z))
  simpa only [sum_dir] using H

private theorem pressure_pair (P : XY k → ℝ) (hp : ContDiff ℝ ∞ P) (z w : XY k) :
    ⟪w.1, grad (fun x => P (x,z.2)) z.1⟫_ℝ +
      ⟪w.2, grad (fun y => P (z.1,y)) z.2⟫_ℝ = fderiv ℝ P z w := by
  calc
    _ = fderiv ℝ (fun x => P (x,z.2)) z.1 w.1 +
        fderiv ℝ (fun y => P (z.1,y)) z.2 w.2 := by
      exact congrArg₂ (· + ·)
        (inner_pressureGradient (fun a : ℝ × X => P (a.2,z.2)) 0 z.1 w.1)
        (inner_pressureGradient (fun a : ℝ × Y k => P (z.1,a.2)) 0 z.2 w.2)
    _ = _ := by rw [← partial_x hp, ← partial_y hp, ← map_add]; simp

/-- Pressure work on a spatial cutoff equals the flux of pressure through its
transition. Both gradient blocks pair with the physical velocity. -/
theorem cutoff_pressure_work {U : VF k} {t : ℝ} (hu : ContDiff ℝ ∞ (fun z => U (t,z)))
    (hdiv : ∀ z : XY k, divergence U t z.1 z.2 = 0) {P ψ : XY k → ℝ}
    (hp : ContDiff ℝ ∞ P) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (∫ z, ψ z * (⟪(U (t,z)).1, grad (fun x => P (x,z.2)) z.1⟫_ℝ +
      ⟪(U (t,z)).2, grad (fun y => P (z.1,y)) z.2⟫_ℝ) ∂(volume.prod volume)) =
      -∫ z, P z * fderiv ℝ ψ z (U (t,z)) ∂(volume.prod volume) := by
  simp_rw [pressure_pair P hp]
  exact cutoff_transport hu hdiv hψ hc hp

private theorem divergence_relative {A B C : VF k} {t : ℝ}
    (ha : ContDiff ℝ ∞ (fun z => A (t,z))) (hb : ContDiff ℝ ∞ (fun z => B (t,z)))
    (hc : ContDiff ℝ ∞ (fun z => C (t,z))) (z : XY k) :
    divergence (A+B-C) t z.1 z.2 = divergence A t z.1 z.2 + divergence B t z.1 z.2 -
      divergence C t z.1 z.2 := by
  have hw : ContDiff ℝ ∞ (fun z => (A+B-C) (t,z)) := (ha.add hb).sub hc
  rw [← sum_dir_components hw, ← sum_dir_components ha, ← sum_dir_components hb,
    ← sum_dir_components hc, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let a := fun z : XY k => coord i (A (t,z))
  let b := fun z : XY k => coord i (B (t,z))
  let c := fun z : XY k => coord i (C (t,z))
  have da : DifferentiableAt ℝ a z := ((coord i).contDiff.comp ha).differentiable (by simp) z
  have db : DifferentiableAt ℝ b z := ((coord i).contDiff.comp hb).differentiable (by simp) z
  have dc : DifferentiableAt ℝ c z := ((coord i).contDiff.comp hc).differentiable (by simp) z
  have H (y : XY k) : coord i ((A+B-C) (t,y)) = a y + b y - c y := by
    simp [a,b,c,Pi.add_apply,Pi.sub_apply]
  simp_rw [H]
  exact congrArg (fun L : XY k →L[ℝ] ℝ => L (axis i))
    (((da.hasFDerivAt.add db.hasFDerivAt).sub dc.hasFDerivAt).fderiv)

private theorem relative_velocity_slice {ν : ℝ} {u f : Velocity 2} {p : Pressure 2} {K : Set X}
    (hsource : M9_4R.sourceData ν ⟨u,p,f,K⟩) {χ : Y k → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {c : Correction k} (hc : allowed c) {G : VF k} (v : Competitor ν G) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ContDiff ℝ ∞ (fun z : XY k => (localized χ u + c.h - v.v) (t,z)) ∧
      ∀ z : XY k, divergence (localized χ u + c.h - v.v) t z.1 z.2 = 0 := by
  have hh : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le,ht.2⟩
  have hu : ContDiff ℝ ∞ (fun x : X => u (t,x)) := hsource.1.velocity_smooth.comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun _ => ⟨hh,trivial⟩)
  have hy : ContDiff ℝ ∞ (fun z : XY k => χ z.2) := hχ.comp contDiff_snd
  have hL : ContDiff ℝ ∞ (fun z => localized χ u (t,z)) :=
    (hy.smul (hu.comp contDiff_fst)).prodMk contDiff_const
  have hC : ContDiff ℝ ∞ (fun z => c.h (t,z)) := hc.1.comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht,trivial⟩)
  have hV : ContDiff ℝ ∞ (fun z => v.v (t,z)) := v.velocity_smooth.comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht.1.le,trivial⟩)
  refine ⟨(hL.add hC).sub hV,?_⟩
  intro z
  have hbase : spatialDivergence u t z.1 = 0 := hsource.1.divergence_free t hh z.1
  have hL0 : divergence (localized χ u) t z.1 z.2 = 0 :=
    (localized_divergence χ hu z.1 z.2).trans (by rw [hbase, mul_zero])
  have hC0 := hc.2.2.1 t ht z.1 z.2
  have hV0 := v.divergence_free t ht.1.le z
  exact (divergence_relative (A := localized χ u) (B := c.h) (C := v.v) hL hC hV z).trans
    ((congrArg₂ (· - ·) (congrArg₂ (· + ·) hL0 hC0) hV0).trans (by norm_num))

private theorem relative_pressure_slice {ν : ℝ} {u f : Velocity 2} {p : Pressure 2} {K : Set X}
    (hsource : M9_4R.sourceData ν ⟨u,p,f,K⟩) {χ : Y k → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {c : Correction k} (hc : allowed c) {G : VF k} (v : Competitor ν G) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ContDiff ℝ ∞ (fun z : XY k => (localizedPressure χ p + c.q - v.q) (t,z)) := by
  have hp : ContDiff ℝ ∞ (fun x : X => p (t,x)) := hsource.1.pressure_smooth.comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun _ => ⟨⟨ht.1.le,ht.2⟩,trivial⟩)
  have hCP : ContDiff ℝ ∞ (fun z => c.q (t,z)) := hc.2.1.comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht,trivial⟩)
  have hVP : ContDiff ℝ ∞ (fun z => v.q (t,z)) := v.pressure_smooth.comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht.1.le,trivial⟩)
  have hLP : ContDiff ℝ ∞ (fun z => localizedPressure χ p (t,z)) :=
    (hχ.comp contDiff_snd).mul (hp.comp contDiff_fst)
  exact (hLP.add hCP).sub hVP

/-- For the corrected lift and an actual competitor the difference is
solenoidal. Consequently the whole pressure work is confined to the region
where the cutoff varies. The test can be placed on any spatial scale. -/
theorem corrected_pressure_work {ν : ℝ} {u f : Velocity 2} {p : Pressure 2} {K : Set X}
    (hsource : M9_4R.sourceData ν ⟨u,p,f,K⟩) {χ : Y k → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {c : Correction k} (hc : allowed c) {G : VF k} (v : Competitor ν G)
    {t : ℝ} (ht : t ∈ Ioo 0 1) {ψ : XY k → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    let W := localized χ u + c.h - v.v
    let P := fun z : XY k => (localizedPressure χ p + c.q - v.q) (t,z)
    (∫ z, ψ z * (⟪(W (t,z)).1, grad (fun x => P (x,z.2)) z.1⟫_ℝ +
      ⟪(W (t,z)).2, grad (fun y => P (z.1,y)) z.2⟫_ℝ) ∂(volume.prod volume)) =
      -∫ z, P z * fderiv ℝ ψ z (W (t,z)) ∂(volume.prod volume) := by
  obtain ⟨hW,hdiv⟩ := relative_velocity_slice hsource hχ hc v ht
  exact cutoff_pressure_work (U := localized χ u + c.h - v.v) (t := t) (ψ := ψ)
    (P := fun z => (localizedPressure χ p + c.q - v.q) (t,z)) hW hdiv
    (relative_pressure_slice hsource hχ hc v ht) hψ hs

/-- A pressure gauge can be chosen separately on each time slice. For cutoffs
with vanishing gradient bound, the tested pressure work tends to zero if the
normalized pressure times the speed is integrable. -/
theorem pressure_work_tendsto_zero {U : VF k} {t : ℝ} (hu : ContDiff ℝ ∞ (fun z => U (t,z)))
    (hdiv : ∀ z : XY k, divergence U t z.1 z.2 = 0) {P : XY k → ℝ} (hp : ContDiff ℝ ∞ P)
    (c : ℝ) (hi : Integrable (fun z => |P z - c| * ‖U (t,z)‖) (volume.prod volume))
    (ψ : ℕ → XY k → ℝ) (hψ : ∀ n, ContDiff ℝ ∞ (ψ n)) (hc : ∀ n, HasCompactSupport (ψ n))
    {b : ℕ → ℝ} (hb : Filter.Tendsto b Filter.atTop (𝓝 0)) (hbound : ∀ n z, ‖fderiv ℝ (ψ n) z‖ ≤ b n) :
    Filter.Tendsto (fun n => ∫ z, ψ n z * (⟪(U (t,z)).1, grad (fun x => P (x,z.2)) z.1⟫_ℝ +
      ⟪(U (t,z)).2, grad (fun y => P (z.1,y)) z.2⟫_ℝ) ∂(volume.prod volume)) Filter.atTop (𝓝 0) := by
  let μ : Measure (XY k) := volume.prod volume
  let I := ∫ z, |P z - c| * ‖U (t,z)‖ ∂μ
  have heq (n : ℕ) :
      (∫ z, ψ n z * fderiv ℝ P z (U (t,z)) ∂μ) =
      -(∫ z, (P z - c) * fderiv ℝ (ψ n) z (U (t,z)) ∂μ) := by
    simpa only [fderiv_sub_const] using
      (cutoff_transport hu hdiv (hψ n) (hc n) (hp.sub contDiff_const) (f := fun z => P z - c))
  have hnorm (n : ℕ) :
      ‖∫ z, (P z - c) * fderiv ℝ (ψ n) z (U (t,z)) ∂μ‖ ≤ b n * I := by
    have H (z : XY k) : ‖(P z - c) * fderiv ℝ (ψ n) z (U (t,z))‖ ≤
        b n * (|P z - c| * ‖U (t,z)‖) := by
      rw [norm_mul, Real.norm_eq_abs (P z - c)]
      calc
        _ ≤ |P z - c| * (b n * ‖U (t,z)‖) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact ((fderiv ℝ (ψ n) z).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hbound n z) (norm_nonneg _))
        _ = _ := by ring
    simpa only [integral_const_mul, I] using
      norm_integral_le_of_norm_le (hi.const_mul (b n)) (Filter.Eventually.of_forall H)
  have lim : Filter.Tendsto (fun n => ∫ z, (P z - c) * fderiv ℝ (ψ n) z (U (t,z)) ∂μ)
      Filter.atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) hnorm (by simpa using hb.mul_const I))
  simp_rw [pressure_pair P hp]
  simpa only [← heq, neg_zero] using lim.neg

private theorem memLp_pair_of_energy {A : XY k → XY k} (hA : Continuous A)
    (hi : Integrable (fun z => ‖(A z).1‖^2 + ‖(A z).2‖^2) (volume.prod volume)) :
    MemLp A 2 (volume.prod volume) := by
  apply (memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable).2
  apply hi.mono' (hA.norm.pow 2).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun z => ?_
  change ‖‖A z‖ ^ 2‖ ≤ ‖(A z).1‖ ^ 2 + ‖(A z).2‖ ^ 2
  rw [Real.norm_of_nonneg (sq_nonneg _), Prod.norm_def]
  rcases le_total ‖(A z).1‖ ‖(A z).2‖ with h | h
  · rw [max_eq_right h]
    linarith [sq_nonneg ‖(A z).1‖]
  · rw [max_eq_left h]
    linarith [sq_nonneg ‖(A z).2‖]

private theorem relative_velocity_memLp {ν : ℝ} {u f : Velocity 2} {p : Pressure 2} {K : Set X}
    (hsource : M9_4R.sourceData ν ⟨u,p,f,K⟩) {χ : Y k → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ) {c : Correction k} (hc : allowed c) {G : VF k} (v : Competitor ν G)
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    MemLp (fun z : XY k => (localized χ u + c.h - v.v) (t,z)) 2 (volume.prod volume) := by
  have hh : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le,ht.2⟩
  have hu : Continuous (fun x : X => u (t,x)) := hsource.1.velocity_smooth.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨hh,trivial⟩)
  have hL : Continuous (fun z : XY k => localized χ u (t,z)) :=
    ((hχ.continuous.comp continuous_snd).smul (hu.comp continuous_fst)).prodMk continuous_const
  have hC : Continuous (fun z : XY k => c.h (t,z)) := hc.1.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,trivial⟩)
  have hV : Continuous (fun z : XY k => v.v (t,z)) := v.velocity_smooth.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨ht.1.le,trivial⟩)
  obtain ⟨_,_,hseed⟩ := hsource.1.energy_bounded
  obtain ⟨_,hcompetitor⟩ := v.finite_energy
  have hA := memLp_pair_of_energy hL (localized_integrable hχ hs ((hseed t hh).1))
  have hB := memLp_pair_of_energy hC (hc.2.2.2.1 t ht)
  have hD := memLp_pair_of_energy hV ((hcompetitor t ht.1.le).2)
  exact (hA.add hB).sub hD

/-- For the physical corrected lift and competitor, square integrability of
the pressure difference after subtraction of a spatial constant suffices to
eliminate the pressure work at spatial infinity. All velocity integrability
comes from the registered seed, correction and competitor energy bounds. -/
theorem corrected_pressure_work_tendsto_zero {ν : ℝ} {u f : Velocity 2} {p : Pressure 2} {K : Set X}
    (hsource : M9_4R.sourceData ν ⟨u,p,f,K⟩) {χ : Y k → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ) {c : Correction k} (hc : allowed c) {G : VF k} (v : Competitor ν G)
    {t : ℝ} (ht : t ∈ Ioo 0 1) (p₀ : ℝ)
    (hP₂ : MemLp (fun z : XY k => (localizedPressure χ p + c.q - v.q) (t,z) - p₀) 2 (volume.prod volume))
    (ψ : ℕ → XY k → ℝ) (hψ : ∀ n, ContDiff ℝ ∞ (ψ n)) (hcomp : ∀ n, HasCompactSupport (ψ n))
    {b : ℕ → ℝ} (hb : Filter.Tendsto b Filter.atTop (𝓝 0)) (hbound : ∀ n z, ‖fderiv ℝ (ψ n) z‖ ≤ b n) :
    let W := localized χ u + c.h - v.v
    let P := fun z : XY k => (localizedPressure χ p + c.q - v.q) (t,z)
    Filter.Tendsto (fun n => ∫ z, ψ n z * (⟪(W (t,z)).1, grad (fun x => P (x,z.2)) z.1⟫_ℝ +
      ⟪(W (t,z)).2, grad (fun y => P (z.1,y)) z.2⟫_ℝ) ∂(volume.prod volume)) Filter.atTop (𝓝 0) := by
  let W : VF k := localized χ u + c.h - v.v
  let P (z : XY k) := (localizedPressure χ p + c.q - v.q) (t,z)
  have hW₂ := relative_velocity_memLp hsource hχ hs hc v ht
  have hi : Integrable (fun z => |P z-p₀| * ‖W (t,z)‖) (volume.prod volume) := by
    simpa only [P, W, Pi.mul_def, Real.norm_eq_abs] using hP₂.norm.integrable_mul hW₂.norm
  obtain ⟨hW,hdiv⟩ := relative_velocity_slice hsource hχ hc v ht
  exact pressure_work_tendsto_zero (U := W) (P := P) hW hdiv
    (relative_pressure_slice hsource hχ hc v ht) p₀ hi ψ hψ hcomp hb hbound

end

end AttackOnStokes.Bridges.M9_8
