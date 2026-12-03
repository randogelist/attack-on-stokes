import QFASafeH1Restart.RelativeEnergyTests
import QFALC005.Density

/-! Compact solenoidal approximation of curls of Schwartz potentials in
the physical three-dimensional space. -/
namespace MethbokeAddon.QuasiFeffermanA

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace CompactCurl

private noncomputable def D (j : Fin 3) (p : SchwartzMap Space ℝ) : SchwartzMap Space ℝ :=
  LineDeriv.lineDerivOp (coordinateVector j) p

private theorem D_apply (j : Fin 3) (p : SchwartzMap Space ℝ) (x : Space) :
    D j p x = fderiv ℝ p x (coordinateVector j) :=
  SchwartzMap.lineDerivOp_apply_eq_fderiv (coordinateVector j) p x

/-- An elementary curl contributes the j derivative of a potential to
component i and the negative i derivative to component j. -/
noncomputable def mode (i j : Fin 3) (p : SchwartzMap Space ℝ) : SchwartzMap Space Space :=
  (D j p).postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (coordinateVector i)) -
    (D i p).postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (coordinateVector j))

private theorem mode_apply (i j : Fin 3) (p : SchwartzMap Space ℝ) (x : Space) :
    mode i j p x = D j p x • coordinateVector i - D i p x • coordinateVector j := rfl

private theorem smooth_mixed (p : SchwartzMap Space ℝ) (x : Space) (i j : Fin 3) :
    D i (D j p) x = D j (D i p) x := by
  rw [D_apply, D_apply, funext (D_apply i p), funext (D_apply j p)]
  have hd : ContDiff ℝ ∞ (fderiv ℝ p) := (p.smooth ⊤).fderiv_right (by simp)
  rw [fderiv_clm_apply (hd.differentiable (by simp) x) (differentiableAt_const (coordinateVector i)),
    fderiv_clm_apply (hd.differentiable (by simp) x) (differentiableAt_const (coordinateVector j))]
  simp only [fderiv_const_apply, add_apply, zero_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.map_zero, zero_add]
  exact ((p.smooth 2).contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

private theorem mode_divergence (i j : Fin 3) (p : SchwartzMap Space ℝ) (x : Space) :
    (∑ l, (fderiv ℝ (mode i j p) x (coordinateVector l)) l) = 0 := by
  have coeff (l : Fin 3) : fderiv ℝ (mode i j p) x (coordinateVector l) =
      D l (D j p) x • coordinateVector i - D l (D i p) x • coordinateVector j := by
    have hc (j : Fin 3) := ((D j p).smooth 1).differentiable one_ne_zero x
    have hf := ((hc j).hasFDerivAt.smul_const (coordinateVector i)).sub
      ((hc i).hasFDerivAt.smul_const (coordinateVector j))
    exact congrArg (fun L : Space →L[ℝ] Space => L (coordinateVector l)) hf.fderiv
  simp_rw [coeff]
  simp [PiLp.sub_apply, PiLp.smul_apply, coordinateVector, mul_ite, Finset.sum_sub_distrib]
  rw [smooth_mixed p x i j,sub_self]

private theorem mode_compact {i j : Fin 3} {p : SchwartzMap Space ℝ}
    (hp : HasCompactSupport (p : Space → ℝ)) : HasCompactSupport (mode i j p : Space → Space) := by
  have hd (j) : HasCompactSupport (D j p : Space → ℝ) := by
    rw [funext (D_apply j p)]
    exact hp.fderiv_apply ℝ (coordinateVector j)
  exact ((hd j).smul_right (f' := fun _ => coordinateVector i)).sub
    ((hd i).smul_right (f' := fun _ => coordinateVector j))

private theorem continuous_mode (i j : Fin 3) : Continuous (mode i j) :=
  ((SchwartzMap.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (coordinateVector i))).continuous.comp
    (LineDeriv.continuous_lineDerivOp (coordinateVector j))).sub
  ((SchwartzMap.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (coordinateVector j))).continuous.comp
    (LineDeriv.continuous_lineDerivOp (coordinateVector i)))

/-- The spatial momentum test corresponding to a finite sum of compact
Schwartz potentials. -/
noncomputable def test {n : ℕ} (i j : Fin n → Fin 3) (p : Fin n → SchwartzMap Space ℝ)
    (hp : ∀ a, HasCompactSupport (p a : Space → ℝ)) : SpatialMomentumTest where
  value := fun x => ∑ a, mode (i a) (j a) (p a) x
  smooth := ContDiff.sum (fun a _ => (mode (i a) (j a) (p a)).smooth ⊤)
  compact_support := by
    have hc (s : Finset (Fin n)) :
        HasCompactSupport (fun x => ∑ a ∈ s, mode (i a) (j a) (p a) x) := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact HasCompactSupport.zero
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (mode_compact (i := i a) (j := j a) (hp a)).add ih
    exact hc Finset.univ
  solenoidal := by
    intro x
    rw [fderiv_fun_sum (fun a _ => ((mode (i a) (j a) (p a)).smooth 1).differentiable one_ne_zero x)]
    simp only [sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun a _ => mode_divergence (i a) (j a) (p a) x

/-- Every finite sum of curls of physical Schwartz potentials is a Schwartz
limit of genuine compact solenoidal weak momentum tests. The same sequence
therefore approximates all spatial derivatives as well as the velocity. -/
theorem exists_test_approximation {n : ℕ} (i j : Fin n → Fin 3)
    (p : Fin n → SchwartzMap Space ℝ) :
    ∃ (g : ℕ → SchwartzMap Space Space) (f : ℕ → SpatialMomentumTest),
      (∀ k, (g k : Space → Space) = (f k).value) ∧
        Tendsto g atTop (𝓝 (∑ a, mode (i a) (j a) (p a))) := by
  have approx (a : Fin n) := mem_closure_iff_seq_limit.mp (SchwartzMap.qfa_dense_hasCompactSupport (p a))
  choose p' hcompact hlim using approx
  let g := fun k => ∑ a, mode (i a) (j a) (p' a k)
  refine ⟨g,fun k => test i j (fun a => p' a k) (fun a => hcompact a k), ?_, ?_⟩
  · intro k
    funext x
    simp only [g, test, sum_apply]
  · exact tendsto_finsetSum _ (fun a _ => (continuous_mode (i a) (j a)).continuousAt.tendsto.comp (hlim a))

/-- The approximants converge simultaneously in physical L² velocity
and in every physical L² coordinate derivative. -/
theorem exists_test_H1_approximation {n : ℕ} (i j : Fin n → Fin 3)
    (p : Fin n → SchwartzMap Space ℝ) :
    let v := ∑ a, mode (i a) (j a) (p a)
    ∃ (g : ℕ → SchwartzMap Space Space) (f : ℕ → SpatialMomentumTest),
      (∀ k, (g k : Space → Space) = (f k).value) ∧
      Tendsto (fun k => (g k).toLp 2 volume) atTop (𝓝 (v.toLp 2 volume)) ∧
      ∀ l : Fin 3, Tendsto (fun k => (LineDeriv.lineDerivOp (coordinateVector l) (g k)).toLp 2 volume)
        atTop (𝓝 ((LineDeriv.lineDerivOp (coordinateVector l) v).toLp 2 volume)) := by
  intro v
  obtain ⟨g,f,hgf,ht⟩ := exists_test_approximation i j p
  refine ⟨g,f,hgf,SchwartzMap.continuous_toLp.continuousAt.tendsto.comp ht,fun l => ?_⟩
  exact SchwartzMap.continuous_toLp.continuousAt.tendsto.comp
    ((LineDeriv.continuous_lineDerivOp (coordinateVector l)).continuousAt.tendsto.comp ht)

end CompactCurl
end MethbokeAddon.QuasiFeffermanA
