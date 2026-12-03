import WeakMomentum
import PlanarEnstrophy
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

namespace D1Transfer.PlanarTests
open ModifiedNSE MeasureTheory Filter Set Complex
open scoped ContDiff Topology Convolution
private abbrev X := Euclidean.Space 2
private abbrev Field := Euclidean.Field 2
private noncomputable abbrev H := Lp X 2 (volume : Measure X)

private noncomputable abbrev L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
private noncomputable abbrev e (i : Fin 2) := Euclidean.basis i
private abbrev coord (i : Fin 2) : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
private noncomputable abbrev chart := Complex.orthonormalBasisOneI.repr
private noncomputable def D (j : Fin 2) (g : X → ℝ) (x : X) := fderiv ℝ g x (e j)
private noncomputable abbrev vol := (volume : Measure X)

private theorem test_bound {u : X → ℝ} (hu : MemLp u 2 vol) {g : X → ℝ} (hg : Continuous g)
    (kg : HasCompactSupport g) (x : X) :
    |(u ⋆[L,vol] g) x| ≤ ‖hu.toLp u‖ * ‖(hg.memLp_of_hasCompactSupport kg (p := 2) (μ := vol)).toLp g‖ := by
  let G := hg.memLp_of_hasCompactSupport kg (p := 2) (μ := vol)
  have mp : MeasurePreserving (fun y : X => x-y) vol vol := by
    simpa [Function.comp_def,sub_eq_add_neg] using (measurePreserving_add_left vol x).comp (Measure.measurePreserving_neg vol)
  have G' := G.comp_measurePreserving mp
  have eq : inner ℝ (hu.toLp u) (G'.toLp _) = (u ⋆[L,vol] g) x := by
    rw [L2.inner_def,convolution_def]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp,G'.coeFn_toLp] with y hy hy'
    change inner ℝ (hu.toLp _ y) (G'.toLp _ y) = _
    rw [hy,hy']
    simp [L,mul_comm]
  rw [← eq,← Real.norm_eq_abs]
  have bd := norm_inner_le_norm (𝕜 := ℝ) (hu.toLp _) (G'.toLp _)
  simpa only [Lp.norm_toLp,eLpNorm_comp_measurePreserving G.1 mp] using bd

private theorem decays {u : X → ℝ} (hu : MemLp u 2 vol) {g : X → ℝ} (hg : Continuous g)
    (kg : HasCompactSupport g) :
    Tendsto (fun n : ℕ => (u ⋆[L,vol] g) (chart (n:ℂ))) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := kg.exists_bound_of_continuousOn (continuous_id (X := X)).continuousOn
  let S (n : ℕ) := {y : X | (n:ℝ)-M ≤ ‖y‖}
  have meas (n : ℕ) : MeasurableSet (S n) := (isClosed_le continuous_const continuous_norm).measurableSet
  let a (n : ℕ) := (hu.indicator (meas n)).toLp _
  have small : Tendsto (fun n => ‖a n‖^2) atTop (𝓝 0) := by
    let F (n : ℕ) := (S n).indicator (fun y => ‖u y‖^2)
    have hI := (memLp_two_iff_integrable_sq_norm hu.1).mp hu
    have H := tendsto_integral_filter_of_dominated_convergence (fun y => ‖u y‖^2)
      (Eventually.of_forall (fun n => hI.aestronglyMeasurable.indicator (meas n)))
      (Eventually.of_forall (fun n => ae_of_all vol (fun y => show ‖F n y‖ ≤ ‖u y‖^2 by
        by_cases hy : y ∈ S n <;> simp [F,hy,Real.norm_eq_abs]; positivity)))
      hI (ae_of_all vol (fun y => show Tendsto (fun n => F n y) atTop (𝓝 0) by
        apply tendsto_const_nhds.congr'
        filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)) (eventually_gt_atTop (‖y‖+M))] with n hn
        change ‖y‖+M < (n:ℝ) at hn
        have hn' : y ∉ S n := by dsimp [S]; linarith
        simp [F,hn']))
    simp only [integral_zero] at H
    apply H.congr
    intro n
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hu.indicator (meas n)).coeFn_toLp] with y hy
    rw [show a n y = _ from hy,real_inner_self_eq_norm_sq]
    by_cases h : y ∈ S n <;> simp [h]
  have ns : Tendsto (fun n => ‖a n‖) atTop (𝓝 0) := by simpa using small.sqrt
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Real.norm_eq_abs]
  apply squeeze_zero (fun n => abs_nonneg _) _ (by simpa using ns.mul_const ‖(hg.memLp_of_hasCompactSupport kg (p := 2) (μ := vol)).toLp g‖)
  intro n
  have eq : (u ⋆[L,vol] g) (chart (n:ℂ)) = ((S n).indicator u ⋆[L,vol] g) (chart (n:ℂ)) := by
    apply integral_congr_ae <| ae_of_all vol (fun y => ?_)
    by_cases h : y ∈ S n
    · simp [h]
    · have hnot : chart (n:ℂ)-y ∉ tsupport g := by
        intro hy
        have h1 := hM _ hy
        have h2 := norm_sub_norm_le (chart (n:ℂ)) y
        simp only [LinearIsometryEquiv.norm_map,Complex.norm_natCast,id_eq] at h1 h2
        apply h
        dsimp [S]
        linarith
      simp [h,image_eq_zero_of_notMem_tsupport hnot]
  rw [eq]
  simpa only [a,Lp.norm_toLp] using test_bound (hu.indicator (meas n)) hg kg (chart (n:ℂ))

private noncomputable def rot : X →L[ℝ] X :=
  (ContinuousLinearMap.toSpanSingleton ℝ (e 0)).comp (coord 1) -
  (ContinuousLinearMap.toSpanSingleton ℝ (e 1)).comp (coord 0)

private theorem rot_zero (v : X) : rot v 0 = v 1 := by
  simp [rot,e,coord,Euclidean.basis,PiLp.sub_apply,PiLp.smul_apply]
private theorem rot_one (v : X) : rot v 1 = -v 0 := by
  simp [rot,e,coord,Euclidean.basis,PiLp.sub_apply,PiLp.smul_apply]

private theorem grad_smooth {ψ : X → ℝ} (h : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (Euclidean.gradient ψ) := by
  apply (PiLp.contDiff_toLp (p := 2) (𝕜 := ℝ)).comp
  exact contDiff_pi.mpr fun i => (h.fderiv_right (by simp)).clm_apply (contDiff_const (c := e i))

private theorem rot_test {ψ : X → ℝ} (h : ContDiff ℝ ∞ ψ) (k : HasCompactSupport ψ) :
    ContDiff ℝ ∞ (rot ∘ Euclidean.gradient ψ) ∧ HasCompactSupport (rot ∘ Euclidean.gradient ψ) ∧
    ∀ x, Euclidean.divergence (rot ∘ Euclidean.gradient ψ) x = 0 := by
  have sm := rot.contDiff.comp (grad_smooth h)
  refine ⟨sm,?_,?_⟩
  · have kg : HasCompactSupport (Euclidean.gradient ψ) := (k.fderiv (𝕜 := ℝ)).comp_left
      (g := fun M : X →L[ℝ] ℝ => WithLp.toLp 2 (fun i : Fin 2 => M (e i))) rfl
    exact kg.comp_left (map_zero rot)
  intro x
  let V := rot ∘ Euclidean.gradient ψ
  have deriv (i : Fin 2) : fderiv ℝ (fun y => V y i) x = (coord i).comp (fderiv ℝ V x) :=
    ((coord i).hasFDerivAt.comp x ((sm.differentiable (by simp) x).hasFDerivAt)).fderiv
  have h0 : (fun y => V y 0) = D 1 ψ := funext (fun y => rot_zero _)
  have h1 : (fun y => V y 1) = -(D 0 ψ) := funext (fun y => rot_one _)
  have cd : ContDiff ℝ ∞ (D 0 ψ) := (h.fderiv_right (by simp)).clm_apply (contDiff_const (c := e 0))
  change (∑ i : Fin 2, (fderiv ℝ V x (e i)) i) = 0
  rw [Fin.sum_univ_two]
  change ((coord 0).comp (fderiv ℝ V x)) (e 0) + ((coord 1).comp (fderiv ℝ V x)) (e 1) = 0
  rw [← deriv,← deriv,h0,h1,((cd.differentiable (by simp) x).hasFDerivAt.neg).fderiv]
  change fderiv ℝ (D 1 ψ) x (e 0) + -(fderiv ℝ (D 0 ψ) x (e 1)) = 0
  rw [show fderiv ℝ (D 1 ψ) x (e 0) = fderiv ℝ (D 0 ψ) x (e 1) from
    directional_derivatives_commute h.contDiffAt _ _]
  abel

private def Invisible (u : Field) : Prop :=
  (∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∫ y, inner ℝ (u y) (Euclidean.gradient ψ y)) = 0) ∧
  ∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ y, Euclidean.divergence φ y = 0) →
    (∫ y, inner ℝ (u y) (φ y)) = 0

private theorem cr_integrals {u : Field} (hu : MemLp u 2 vol) (hz : Invisible u)
    {g : X → ℝ} (hg : ContDiff ℝ ∞ g) (kg : HasCompactSupport g) (x : X) :
    let A (i j : Fin 2) := ((fun y => u y i) ⋆[L,vol] D j g) x
    A 0 0 + A 1 1 = 0 ∧ A 0 1 - A 1 0 = 0 := by
  let ψ (y : X) := g (x-y)
  have sm : ContDiff ℝ ∞ ψ := hg.comp (contDiff_const.sub contDiff_id)
  have ks : HasCompactSupport ψ := kg.comp_homeomorph (Homeomorph.subLeft x)
  obtain ⟨smooth,compa,div⟩ := rot_test sm ks
  have grad (y : X) (j : Fin 2) : Euclidean.gradient ψ y j = -D j g (x-y) := by
    change fderiv ℝ ψ y (e j) = _
    rw [show fderiv ℝ ψ y = _ from (((hg.differentiable (by simp) _).hasFDerivAt).comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))).fderiv]
    simp [D]
  let Z (i j : Fin 2) (y : X) := u y i * D j g (x-y)
  have int (i j : Fin 2) : Integrable (Z i j) vol :=
    (kg.fderiv_apply ℝ (e j)).convolutionExists_right L
      (((coord i).comp_memLp' hu).locallyIntegrable (by norm_num))
      (((hg.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply (contDiff_const (c := e j))).continuous) x
  have hdiv := hz.1 ψ sm ks
  have hcurl := hz.2 _ smooth compa div
  have EQ (y : X) : inner ℝ (u y) (Euclidean.gradient ψ y) = -(Z 0 0 y + Z 1 1 y) := by
    simp [PiLp.inner_apply,Fin.sum_univ_two,grad,Z,mul_comm]
  have EQ' (y : X) : inner ℝ (u y) ((rot ∘ Euclidean.gradient ψ) y) = -(Z 0 1 y - Z 1 0 y) := by
    simp [PiLp.inner_apply,Fin.sum_univ_two,Function.comp_apply,rot_zero,rot_one,grad,Z,mul_comm]; ring
  simp only [EQ,integral_neg,integral_add (int 0 0) (int 1 1),neg_eq_zero] at hdiv
  simp only [EQ',integral_neg,integral_sub (int 0 1) (int 1 0),neg_eq_zero] at hcurl
  exact ⟨hdiv,hcurl⟩

private theorem convolved_zero {u : Field} (hu : MemLp u 2 vol) (hz : Invisible u)
    {g : X → ℝ} (hg : ContDiff ℝ ∞ g) (kg : HasCompactSupport g) :
    ∀ i : Fin 2, ((fun y => u y i) ⋆[L,vol] g) 0 = 0 := by
  let v (i : Fin 2) (y : X) := u y i
  have mem (i : Fin 2) : MemLp (v i) 2 vol := (coord i).comp_memLp' hu
  let F (i : Fin 2) := (v i ⋆[L,vol] g)
  let dF (i : Fin 2) (x : X) := (v i ⋆[L.precompR X,vol] fderiv ℝ g) x
  have fd (i : Fin 2) (x : X) : HasFDerivAt (F i) (dF i x) x :=
    kg.hasFDerivAt_convolution_right L ((mem i).locallyIntegrable (by norm_num)) (hg.of_le (by simp)) x
  have ev (i j : Fin 2) (x : X) : dF i x (e j) = (v i ⋆[L,vol] D j g) x :=
    convolution_precompR_apply L ((mem i).locallyIntegrable (by norm_num)) (kg.fderiv ℝ)
      (hg.continuous_fderiv (by simp)) x (e j)
  let P (z : ℂ) : ℂ := Complex.equivRealProdCLM.symm (F 0 (chart z), - F 1 (chart z))
  have axial0 : chart 1 = e 0 := by
    ext i; fin_cases i <;> simp [chart,Complex.orthonormalBasisOneI_repr_apply,e,Euclidean.basis]
  have axial1 : chart I = e 1 := by
    ext i; fin_cases i <;> simp [chart,Complex.orthonormalBasisOneI_repr_apply,e,Euclidean.basis]
  have analytic : Differentiable ℂ P := by
    intro z
    have H := Complex.equivRealProdCLM.symm.hasFDerivAt.comp z
      (((fd 0 _).prodMk (fd 1 _).neg).comp z chart.toContinuousLinearEquiv.hasFDerivAt)
    change DifferentiableAt ℂ (fun z => Complex.equivRealProdCLM.symm (F 0 (chart z), - F 1 (chart z))) z
    apply (H.complexOfReal_hasFDerivAt ?_).differentiableAt
    obtain ⟨hd,hc⟩ := cr_integrals hu hz hg kg (chart z)
    change Complex.equivRealProdCLM.symm (dF 0 _ (chart I),-(dF 1 _ (chart I))) =
      I • Complex.equivRealProdCLM.symm (dF 0 _ (chart 1),-(dF 1 _ (chart 1)))
    rw [axial0,axial1,ev,ev,ev,ev]
    apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply,Complex.mul_re,Complex.mul_im,v] at * <;> linarith
  let B (i : Fin 2) := ‖(mem i).toLp _‖ * ‖(hg.continuous.memLp_of_hasCompactSupport kg (p := 2) (μ := vol)).toLp g‖
  have bd : Bornology.IsBounded (range P) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨B 0+B 1,?_⟩
    rintro _ ⟨z,rfl⟩
    have a := test_bound (mem 0) hg.continuous kg (chart z)
    have b := test_bound (mem 1) hg.continuous kg (chart z)
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by simpa [P,Complex.equivRealProdCLM_symm_apply,F,B] using add_le_add a b)
  have c := analytic.apply_eq_apply_of_bounded bd
  have lim : Tendsto (fun n : ℕ => P (n:ℂ)) atTop (𝓝 0) := by
    have T := (Complex.equivRealProdCLM.symm.continuous.tendsto (0,0)).comp
      ((decays (mem 0) hg.continuous kg).prodMk_nhds (by simpa only [neg_zero] using (decays (mem 1) hg.continuous kg).neg))
    simpa [P,F,Complex.equivRealProdCLM_symm_apply,Function.comp_def] using T
  have zero : P 0 = 0 := tendsto_nhds_unique tendsto_const_nhds (lim.congr fun (n : ℕ) => c (n:ℂ) 0)
  intro i
  fin_cases i
  · simpa [P,F,v,Complex.equivRealProdCLM_symm_apply] using congrArg Complex.re zero
  · simpa [P,F,v,Complex.equivRealProdCLM_symm_apply] using congrArg Complex.im zero

/-- Compact solenoidal tests separate distributionally divergence-free planar L² fields. -/
theorem eq_of_solenoidal_tests {u w : H}
    (gu : ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∫ y, inner ℝ (u y) (Euclidean.gradient ψ y)) = 0)
    (gw : ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∫ y, inner ℝ (w y) (Euclidean.gradient ψ y)) = 0)
    (tests : ∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ y, Euclidean.divergence φ y = 0) →
      (∫ y, inner ℝ (u y) (φ y)) = ∫ y, inner ℝ (w y) (φ y)) : u = w := by
  let V (y : X) := u y - w y
  have mem : MemLp V 2 vol := (Lp.memLp u).sub (Lp.memLp w)
  have diff {φ : Field} (m : MemLp φ 2 vol) : (∫ y, inner ℝ (V y) (φ y)) =
      (∫ y, inner ℝ (u y) (φ y)) - ∫ y, inner ℝ (w y) (φ y) := by
    have int (v : H) : Integrable (fun y => inner ℝ (v y) (φ y)) vol :=
      (L2.integrable_inner (𝕜 := ℝ) v (m.toLp _)).congr (m.coeFn_toLp.mono fun y hy => by dsimp only; rw [hy])
    simp only [V,inner_sub_left,integral_sub (int u) (int w)]
  have invisible : Invisible V := by
    constructor
    · intro ψ sm ks
      have kg : HasCompactSupport (Euclidean.gradient ψ) := (ks.fderiv (𝕜 := ℝ)).comp_left
        (g := fun M : X →L[ℝ] ℝ => WithLp.toLp 2 (fun i : Fin 2 => M (e i))) rfl
      rw [diff ((grad_smooth sm).continuous.memLp_of_hasCompactSupport kg),gu ψ sm ks,gw ψ sm ks,sub_self]
    · intro φ sm ks div
      rw [diff (sm.continuous.memLp_of_hasCompactSupport ks),tests φ sm ks div,sub_self]
  have zero (i : Fin 2) : ∀ᵐ y ∂vol, V y i = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (((coord i).comp_memLp' mem).locallyIntegrable (by norm_num))
    intro ψ sm ks
    have C := convolved_zero mem invisible (g := fun y => ψ (-y)) (sm.comp contDiff_neg)
      (ks.comp_homeomorph (Homeomorph.neg X)) i
    simpa [convolution_def,L,smul_eq_mul,mul_comm] using C
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr zero] with y hy
  ext i
  exact sub_eq_zero.mp (show u y i-w y i = 0 from hy i)

#print axioms eq_of_solenoidal_tests
end D1Transfer.PlanarTests