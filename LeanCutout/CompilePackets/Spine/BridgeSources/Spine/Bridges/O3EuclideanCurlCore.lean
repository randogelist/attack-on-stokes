import Spine.Bridges.DimensionalEnergyPath
import QFALC005.Density
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# O3.4: dimensional compact solenoidal curl core

Port of the historical QFACompactCurlTests construction from Fin 3
to arbitrary finite dimension. Each elementary antisymmetric curl is
divergence-free by symmetry of the second derivative. Compact
Schwartz approximation of the potentials preserves the divergence
constraint exactly. The result uses the native physical test and dx.

Source candidate only; native verification remains pending.
-/
namespace AttackOnStokes.Bridges.O3EuclideanCurlCore
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace LineDeriv
open D3_QFB.EnergyPath

noncomputable section
set_option autoImplicit false

variable {d : ℕ}

def coordinateVector (j : Fin d) : Vec d := EuclideanSpace.single j 1

private noncomputable def D (j : Fin d) (p : SchwartzMap (Vec d) ℝ) : SchwartzMap (Vec d) ℝ :=
  LineDeriv.lineDerivOp (coordinateVector j) p

private theorem D_apply (j : Fin d) (p : SchwartzMap (Vec d) ℝ) (x : (Vec d)) :
    D j p x = fderiv ℝ p x (coordinateVector j) :=
  SchwartzMap.lineDerivOp_apply_eq_fderiv (coordinateVector j) p x

/-- An elementary curl contributes the j derivative of a potential to
component i and the negative i derivative to component j. -/
noncomputable def mode (i j : Fin d) (p : SchwartzMap (Vec d) ℝ) : SchwartzMap (Vec d) (Vec d) :=
  (D j p).postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (coordinateVector i)) -
    (D i p).postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (coordinateVector j))

private theorem mode_apply (i j : Fin d) (p : SchwartzMap (Vec d) ℝ) (x : (Vec d)) :
    mode i j p x = D j p x • coordinateVector i - D i p x • coordinateVector j := rfl

private theorem smooth_mixed (p : SchwartzMap (Vec d) ℝ) (x : (Vec d)) (i j : Fin d) :
    D i (D j p) x = D j (D i p) x := by
  rw [D_apply, D_apply, funext (D_apply i p), funext (D_apply j p)]
  have hd : ContDiff ℝ ∞ (fderiv ℝ p) := (p.smooth ⊤).fderiv_right (by simp)
  rw [fderiv_clm_apply (hd.differentiable (by simp) x) (differentiableAt_const (coordinateVector i)),
    fderiv_clm_apply (hd.differentiable (by simp) x) (differentiableAt_const (coordinateVector j))]
  simp only [fderiv_const_apply, add_apply, zero_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.map_zero, zero_add]
  exact ((p.smooth 2).contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

theorem mode_divergence (i j : Fin d) (p : SchwartzMap (Vec d) ℝ) (x : (Vec d)) :
    (∑ l, (fderiv ℝ (mode i j p) x (coordinateVector l)) l) = 0 := by
  have coeff (l : Fin d) : fderiv ℝ (mode i j p) x (coordinateVector l) =
      D l (D j p) x • coordinateVector i - D l (D i p) x • coordinateVector j := by
    have hc (j : Fin d) := ((D j p).smooth 1).differentiable one_ne_zero x
    have hf := ((hc j).hasFDerivAt.smul_const (coordinateVector i)).sub
      ((hc i).hasFDerivAt.smul_const (coordinateVector j))
    exact congrArg (fun L : (Vec d) →L[ℝ] (Vec d) => L (coordinateVector l)) hf.fderiv
  simp_rw [coeff]
  simp [PiLp.sub_apply, PiLp.smul_apply, coordinateVector, mul_ite, Finset.sum_sub_distrib]
  rw [smooth_mixed p x i j,sub_self]

theorem mode_compact {i j : Fin d} {p : SchwartzMap (Vec d) ℝ}
    (hp : HasCompactSupport (p : (Vec d) → ℝ)) : HasCompactSupport (mode i j p : (Vec d) → (Vec d)) := by
  have hd (j) : HasCompactSupport (D j p : (Vec d) → ℝ) := by
    rw [funext (D_apply j p)]
    exact hp.fderiv_apply ℝ (coordinateVector j)
  exact ((hd j).smul_right (f' := fun _ => coordinateVector i)).sub
    ((hd i).smul_right (f' := fun _ => coordinateVector j))

theorem continuous_mode (i j : Fin d) : Continuous (mode i j) :=
  ((SchwartzMap.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (coordinateVector i))).continuous.comp
    (LineDeriv.continuous_lineDerivOp (coordinateVector j))).sub
  ((SchwartzMap.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (coordinateVector j))).continuous.comp
    (LineDeriv.continuous_lineDerivOp (coordinateVector i)))


/-- The actual directional derivative of a smooth physical field. -/
theorem dx_eq_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Vec d → F) (hf : ContDiff ℝ ∞ f) (i : Fin d) (x : Vec d) :
    dx (euclidean d) f i x = fderiv ℝ f x (coordinateVector i) := by
  let e := coordinateVector i
  have h : HasDerivAt (fun r : ℝ => x+r • e) e 0 := by
    simpa only [zero_add] using (hasDerivAt_const (0:ℝ) x).add
      ((hasDerivAt_id (0:ℝ)).smul_const e)
  have H := (hf.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq h (by simp)
  simpa only [dx,euclidean,Function.comp_def,coordinateVector,e] using H.deriv

/-- Finite sums of compact antisymmetric curl modes are native
spatial tests with exactly zero pointwise divergence. -/
theorem finite_test {J : Type*} [Fintype J] (i j : J → Fin d)
    (p : J → SchwartzMap (Vec d) ℝ)
    (hp : ∀ a, HasCompactSupport (p a : Vec d → ℝ)) :
    test (euclidean d) (fun x => ∑ a,mode (i a) (j a) (p a) x) ∧
      ∀ x : Vec d, (∑ l : Fin d,
        dx (euclidean d) (fun y => ∑ a,mode (i a) (j a) (p a) y) l x l)=0 := by
  classical
  have smooth : ContDiff ℝ ∞ (fun x => ∑ a,mode (i a) (j a) (p a) x) :=
    ContDiff.sum (fun a _ => (mode (i a) (j a) (p a)).smooth ⊤)
  have hc (s : Finset J) :
      HasCompactSupport (fun x => ∑ a ∈ s,mode (i a) (j a) (p a) x) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact HasCompactSupport.zero
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (mode_compact (i:=i a) (j:=j a) (hp a)).add ih
  refine ⟨⟨hc Finset.univ,?_⟩,?_⟩
  · intro x
    exact smooth.comp (contDiff_const.add contDiff_id)
  · intro x
    simp_rw [dx_eq_fderiv _ smooth]
    rw [fderiv_fun_sum (fun a _ =>
      ((mode (i a) (j a) (p a)).smooth 1).differentiable one_ne_zero x)]
    simp only [sum_apply,WithLp.ofLp_sum,Finset.sum_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun a _ => mode_divergence (i a) (j a) (p a) x

/-- Each finite curl sum is the full Schwartz limit of native compact
solenoidal tests. This also supplies convergence in physical H^m
for each fixed finite m by continuity of differentiation and L² readout. -/
theorem exists_test_approximation {J : Type*} [Fintype J] (i j : J → Fin d)
    (p : J → SchwartzMap (Vec d) ℝ) :
    ∃ z : ℕ → SchwartzMap (Vec d) (Vec d),
      (∀ k, test (euclidean d) (z k : Vec d → Vec d) ∧
        ∀ x : Vec d, (∑ l : Fin d,dx (euclidean d) (z k) l x l)=0) ∧
      Tendsto z atTop (𝓝 (∑ a,mode (i a) (j a) (p a))) := by
  classical
  have approx (a : J) := mem_closure_iff_seq_limit.mp
    (SchwartzMap.qfa_dense_hasCompactSupport (p a))
  choose p' hcompact hlim using approx
  let z := fun k => ∑ a,mode (i a) (j a) (p' a k)
  refine ⟨z,?_,?_⟩
  · intro k
    simpa only [z,sum_apply] using finite_test i j (fun a => p' a k) (fun a => hcompact a k)
  · exact tendsto_finsetSum _ (fun a _ =>
      (continuous_mode (i a) (j a)).continuousAt.tendsto.comp (hlim a))

/-- The same compact solenoidal sequence converges in L² and all
first derivative L² readouts. -/
theorem exists_test_H1_approximation {J : Type*} [Fintype J] (i j : J → Fin d)
    (p : J → SchwartzMap (Vec d) ℝ) :
    let v := ∑ a,mode (i a) (j a) (p a)
    ∃ z : ℕ → SchwartzMap (Vec d) (Vec d),
      (∀ k, test (euclidean d) (z k : Vec d → Vec d) ∧
        ∀ x : Vec d, (∑ l : Fin d,dx (euclidean d) (z k) l x l)=0) ∧
      Tendsto (fun k => (z k).toLp 2 volume) atTop (𝓝 (v.toLp 2 volume)) ∧
      ∀ l : Fin d, Tendsto (fun k =>
        (LineDeriv.lineDerivOp (coordinateVector l) (z k)).toLp 2 volume)
        atTop (𝓝 ((LineDeriv.lineDerivOp (coordinateVector l) v).toLp 2 volume)) := by
  intro v
  obtain ⟨z,hz,lim⟩ := exists_test_approximation i j p
  refine ⟨z,hz,SchwartzMap.continuous_toLp.continuousAt.tendsto.comp lim,fun l => ?_⟩
  exact SchwartzMap.continuous_toLp.continuousAt.tendsto.comp
    ((LineDeriv.continuous_lineDerivOp (coordinateVector l)).continuousAt.tendsto.comp lim)

#check @finite_test
#check @exists_test_approximation
#check @exists_test_H1_approximation
end
end AttackOnStokes.Bridges.O3EuclideanCurlCore
