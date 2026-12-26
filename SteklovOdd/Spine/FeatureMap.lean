import Spine.ConeDefs
import Spine.FoldOrder
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A continuous feature curve gives two adjoint maps. Their products
act on continuous profiles and on the finite-dimensional coefficient space. -/

namespace SteklovOdd

open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def featureV (X : C(ℝ, E)) : E →ₗ[ℝ] C(ℝ, ℝ) where
  toFun c := ⟨fun x => inner ℝ c (X x), continuous_const.inner X.continuous⟩
  map_add' c d := by
    apply ContinuousMap.ext
    intro x
    exact inner_add_left c d (X x)
  map_smul' r c := by
    apply ContinuousMap.ext
    intro x
    exact real_inner_smul_left c (X x) r

theorem featureV_apply (X : C(ℝ, E)) (c : E) (x : ℝ) :
    featureV X c x = inner ℝ c (X x) := rfl

theorem isClosed_falling_featureV (X : C(ℝ, E)) :
    IsClosed {c : E | Falling (featureV X c)} := by
  let I := Icc (0 : ℝ) 1
  let P := ⋂ x ∈ I, {c : E | 0 ≤ inner ℝ c (X x)}
  let Q := ⋂ x ∈ I, ⋂ y ∈ I, ⋂ _ : x ≤ y, {c : E | inner ℝ c (X y) ≤ inner ℝ c (X x)}
  have he : {c : E | Falling (featureV X c)} = P ∩ Q := by
    ext c
    simp only [P, Q, I, mem_inter_iff, mem_iInter, mem_ofPred_eq, Falling,
      AntitoneOn, featureV_apply]
  have hc (x : ℝ) : Continuous (fun c : E => inner ℝ c (X x)) :=
    continuous_id.inner continuous_const
  have hp : IsClosed P :=
    isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_le continuous_const (hc x)
  have hq : IsClosed Q :=
    isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_iInter fun y => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_le (hc y) (hc x)
  rw [he]
  exact hp.inter hq

variable [FiniteDimensional ℝ E]

private theorem inner_feature_integral (X : C(ℝ, E)) (c : E) (w : C(ℝ, ℝ)) :
    inner ℝ c (∫ y in (0 : ℝ)..1, w y • X y) = moment (featureV X c) w := by
  let L : E →L[ℝ] ℝ := ⟨innerₗ E c, continuous_const.inner continuous_id⟩
  have hi : IntegrableOn (fun y => w y • X y) (Ioc (0 : ℝ) 1) volume :=
    (w.continuous.smul X.continuous).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h := L.integral_comp_comm hi
  change (∫ y in Ioc (0 : ℝ) 1, inner ℝ c (w y • X y)) =
    inner ℝ c (∫ y in Ioc (0 : ℝ) 1, w y • X y) at h
  rw [moment_apply, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, ← h]
  simp only [featureV_apply, real_inner_smul_right, mul_comm]

noncomputable def featureT (X : C(ℝ, E)) : C(ℝ, ℝ) →ₗ[ℝ] E where
  toFun w := ∫ y in (0 : ℝ)..1, w y • X y
  map_add' u w := by
    apply ext_inner_left ℝ
    intro c
    rw [inner_add_right, inner_feature_integral, inner_feature_integral,
      inner_feature_integral, map_add]
  map_smul' r w := by
    apply ext_inner_left ℝ
    intro c
    rw [real_inner_smul_right, inner_feature_integral, inner_feature_integral,
      map_smul, smul_eq_mul, RingHom.id_apply]

theorem featureT_apply (X : C(ℝ, E)) (w : C(ℝ, ℝ)) :
    featureT X w = ∫ y in (0 : ℝ)..1, w y • X y := rfl

theorem inner_featureT (X : C(ℝ, E)) (c : E) (w : C(ℝ, ℝ)) :
    inner ℝ c (featureT X w) = moment (featureV X c) w :=
  inner_feature_integral X c w

noncomputable def featureA (X : C(ℝ, E)) : C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ) :=
  (featureV X).comp (featureT X)

noncomputable def featureH (X : C(ℝ, E)) : E →ₗ[ℝ] E :=
  (featureT X).comp (featureV X)

theorem featureA_apply (X : C(ℝ, E)) (w : C(ℝ, ℝ)) :
    featureA X w = featureV X (featureT X w) := rfl

theorem featureH_apply (X : C(ℝ, E)) (c : E) :
    featureH X c = featureT X (featureV X c) := rfl

theorem inner_featureH (X : C(ℝ, E)) (c d : E) :
    inner ℝ c (featureH X d) = moment (featureV X c) (featureV X d) :=
  inner_featureT X c (featureV X d)

theorem featureA_symm (X : C(ℝ, E)) (u w : C(ℝ, ℝ)) :
    moment (featureA X u) w = moment u (featureA X w) := by
  rw [moment_comm u, featureA_apply, featureA_apply, ← inner_featureT,
    ← inner_featureT, real_inner_comm]

theorem featureH_symm (X : C(ℝ, E)) (c d : E) :
    inner ℝ (featureH X c) d = inner ℝ c (featureH X d) := by
  rw [real_inner_comm d, inner_featureH, inner_featureH, moment_comm]

theorem featureH_psd (X : C(ℝ, E)) (c : E) : 0 ≤ inner ℝ c (featureH X c) := by
  rw [inner_featureH, moment_apply]
  exact intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => mul_self_nonneg _

theorem featureA_fold (X : C(ℝ, E)) (k : ℝ → ℝ)
    (hk : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      inner ℝ (X x) (X y) = k |x - y| + k |x + y|)
    (w : C(ℝ, ℝ)) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    featureA X w x = foldEval k w x := by
  rw [featureA_apply, featureV_apply, real_inner_comm, inner_featureT, moment_apply, foldEval]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le zero_le_one] at hy
  exact congrArg (· * w y) (hk x hx y hy)

end SteklovOdd
