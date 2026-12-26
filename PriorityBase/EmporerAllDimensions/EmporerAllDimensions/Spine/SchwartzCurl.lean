import Spine.Bridges.DomainFrechetIsomorphism
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Tactic.Linarith

/-!
I02. Fix a distinguished real coordinate j. One scalar Schwartz potential
for each i ≠ j gives a solenoidal Schwartz field with components ∂ⱼFᵢ
off j and −∑ᵢ ∂ᵢFᵢ at j. The potential map is injective. Its range is
exactly the fields whose other components admit Schwartz primitives along j.
No existence of primitives for arbitrary components is asserted.
-/
set_option autoImplicit false

namespace EmporerAllDimensions.SchwartzCurl

noncomputable section

open AttackOnStokes.Bridges.DomainFrechetIsomorphism
open ModifiedNSE.Euclidean
open scoped SchwartzMap BigOperators

variable {d : ℕ}

def direction (i : Fin d) : 𝓢(V d, ℝ) →L[ℝ] 𝓢(V d, ℝ) :=
  (SchwartzMap.evalCLM ℝ (V d) ℝ (basis i)).comp
    (SchwartzMap.fderivCLM ℝ (V d) ℝ)

theorem direction_apply (i : Fin d) (f : 𝓢(V d, ℝ)) (x : V d) :
    direction i f x = fderiv ℝ f x (basis i) := rfl

private theorem mixed_apply (i j : Fin d) (f : 𝓢(V d, ℝ)) (x : V d) :
    direction i (direction j f) x =
      fderiv ℝ (fderiv ℝ f) x (basis i) (basis j) := by
  let L : (V d →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basis j)
  have h₂ : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    (SchwartzMap.fderivCLM ℝ (V d) ℝ f).hasFDerivAt x
  have h := L.hasFDerivAt.comp x h₂
  exact congrArg (fun T : V d →L[ℝ] ℝ => T (basis i)) h.fderiv

theorem direction_comm (i j : Fin d) (f : 𝓢(V d, ℝ)) :
    direction i (direction j f) = direction j (direction i f) := by
  apply DFunLike.ext
  intro x
  rw [mixed_apply, mixed_apply]
  have h₂ : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    (SchwartzMap.fderivCLM ℝ (V d) ℝ f).hasFDerivAt x
  exact second_derivative_symmetric (fun y => f.hasFDerivAt y) h₂ (basis i) (basis j)

private theorem constant_on_axis (j : Fin d) {f : 𝓢(V d, ℝ)} (hf : direction j f = 0)
    (x : V d) (t : ℝ) : f (x + t • basis j) = f x := by
  let path : ℝ → V d := fun s => x + s • basis j
  have hp (s : ℝ) : HasDerivAt path (basis j) s := by
    simpa only [one_smul] using (((hasDerivAt_id' s).smul_const (basis j)).const_add x)
  have hz (s : ℝ) : HasDerivAt (fun r => f (path r)) 0 s := by
    have h := (f.hasFDerivAt (path s)).comp_hasDerivAt s (hp s)
    have h₀ : fderiv ℝ f (path s) (basis j) = 0 :=
      congrArg (fun g : 𝓢(V d, ℝ) => g (path s)) hf
    rw [h₀] at h
    exact h
  have h := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
    (fun s => (hz s).deriv) t 0
  simpa [path] using h

/-- A nonzero constant on any coordinate line violates the first decay bound. -/
theorem eq_zero_of_direction_eq_zero (j : Fin d) {f : 𝓢(V d, ℝ)}
    (hf : direction j f = 0) : f = 0 := by
  apply DFunLike.ext
  intro x
  change f x = 0
  by_contra hn
  have hp : 0 < ‖f x‖ := norm_pos_iff.mpr hn
  let C := SchwartzMap.seminorm ℝ 1 0 f
  obtain ⟨t, ht⟩ := exists_gt (C / ‖f x‖ + ‖x‖)
  have htri : ‖t • basis j‖ ≤ ‖x + t • basis j‖ + ‖x‖ := by
    simpa only [add_sub_cancel_left] using norm_sub_le (x + t • basis j) x
  have hb : ‖basis j‖ = 1 := by simp [basis, EuclideanSpace.single]
  rw [norm_smul, hb, mul_one, Real.norm_eq_abs] at htri
  have hlt : C / ‖f x‖ < ‖x + t • basis j‖ := by linarith [le_abs_self t]
  have hbound := SchwartzMap.norm_pow_mul_le_seminorm ℝ f 1 (x + t • basis j)
  rw [pow_one, constant_on_axis j hf x t] at hbound
  exact (not_lt_of_ge hbound) ((div_lt_iff₀ hp).mp hlt)

theorem direction_injective (j : Fin d) : Function.Injective (direction j) := by
  intro f g h
  apply sub_eq_zero.mp
  apply eq_zero_of_direction_eq_zero j
  rw [map_sub, h, sub_self]

def axis (i : Fin d) : 𝓢(V d, ℝ) →L[ℝ] 𝓢(V d, V d) :=
  SchwartzMap.postcompCLM ((ContinuousLinearMap.id ℝ ℝ).smulRight (basis i))

theorem axis_apply (i : Fin d) (f : 𝓢(V d, ℝ)) (x : V d) :
    axis i f x = f x • basis i := rfl

theorem divergence_axis (i : Fin d) (f : 𝓢(V d, ℝ)) :
    schwartzDivergence d (axis i f) = direction i f := by
  apply DFunLike.ext
  intro x
  rw [schwartzDivergence_apply]
  change (∑ k : Fin d, (fderiv ℝ (fun y => f y • basis i) x (basis k)) k) =
    fderiv ℝ f x (basis i)
  rw [((f.hasFDerivAt x).smul_const (basis i)).fderiv, Finset.sum_eq_single i]
  · change (fderiv ℝ f x (basis i) • basis i) i = _
    simp [basis, EuclideanSpace.single]
  · intro k _ hki
    change (fderiv ℝ f x (basis k) • basis i) k = 0
    simp [basis, EuclideanSpace.single, hki]
  · simp

def skewField (i j : Fin d) : 𝓢(V d, ℝ) →L[ℝ] 𝓢(V d, V d) :=
  (axis i).comp (direction j) - (axis j).comp (direction i)

theorem skewField_mem (i j : Fin d) (f : 𝓢(V d, ℝ)) :
    skewField i j f ∈ solenoidalSchwartz d := by
  change schwartzDivergence d (axis i (direction j f) - axis j (direction i f)) = 0
  rw [map_sub, divergence_axis, divergence_axis, direction_comm i j, sub_self]

/-- A skew pair of derivatives with codomain the native divergence kernel. -/
def curl (i j : Fin d) : 𝓢(V d, ℝ) →L[ℝ] solenoidalSchwartz d :=
  (skewField i j).codRestrict (solenoidalSchwartz d) (skewField_mem i j)

theorem curl_apply (i j : Fin d) (f : 𝓢(V d, ℝ)) (x : V d) :
    (curl i j f).val x = direction j f x • basis i - direction i f x • basis j := rfl

def component (i : Fin d) : solenoidalSchwartz d →L[ℝ] 𝓢(V d, ℝ) :=
  (SchwartzMap.postcompCLM (PiLp.proj 2 (fun _ : Fin d => ℝ) i : V d →L[ℝ] ℝ)).comp
    (solenoidalSchwartz d).subtypeL

theorem component_apply (i : Fin d) (u : solenoidalSchwartz d) (x : V d) :
    component i u x = u.val x i := rfl

private theorem scalar_axis (k i : Fin d) (f : 𝓢(V d, ℝ)) (x : V d) :
    (f x • basis i) k = (if k = i then f else 0) x := by
  by_cases hk : k = i
  · subst k
    simp [basis, EuclideanSpace.single]
  · simp [basis, EuclideanSpace.single, PiLp.single_apply, hk]

theorem component_curl (k i j : Fin d) (f : 𝓢(V d, ℝ)) :
    component k (curl i j f) =
      (if k = i then direction j f else 0) - (if k = j then direction i f else 0) := by
  apply DFunLike.ext
  intro x
  rw [component_apply, curl_apply, PiLp.sub_apply, scalar_axis k i (direction j f) x,
    scalar_axis k j (direction i f) x] <;> rfl

theorem curl_injective {i j : Fin d} (hij : i ≠ j) : Function.Injective (curl i j) := by
  intro f g h
  have he := congrArg (component i) h
  apply direction_injective j
  simpa [component_curl, hij] using he

/-- In a solenoidal Schwartz field the other components determine coordinate j. -/
theorem eq_of_other_components (j : Fin d) {u v : solenoidalSchwartz d}
    (h : ∀ i : Fin d, i ≠ j → component i u = component i v) : u = v := by
  have ha : (u - v).val = axis j (component j (u - v)) := by
    apply DFunLike.ext
    intro x
    apply PiLp.ext
    intro i
    rw [axis_apply]
    by_cases hi : i = j
    · subst i
      simp [basis, EuclideanSpace.single, component_apply]
    · have hz : component i (u - v) = 0 := by rw [map_sub, h i hi, sub_self]
      have hxi : (u - v).val x i = 0 := congrArg (fun g : 𝓢(V d, ℝ) => g x) hz
      rw [hxi]
      simp [basis, EuclideanSpace.single, hi]
  have hz : direction j (component j (u - v)) = 0 := by
    rw [← divergence_axis, ← ha]
    exact (u - v).property
  have hj : component j (u - v) = 0 :=
    direction_injective j (hz.trans (map_zero (direction j)).symm)
  apply sub_eq_zero.mp
  apply Subtype.ext
  change (u - v).val = (0 : 𝓢(V d, V d))
  rw [ha, hj, map_zero]

/-- Base case of the dimension recursion. -/
theorem one_dimensional (u : solenoidalSchwartz 1) : u = 0 := by
  apply eq_of_other_components 0
  intro i hi
  exact (hi (Subsingleton.elim _ _)).elim

abbrev Potentials (j : Fin d) := {i : Fin d // i ≠ j} → 𝓢(V d, ℝ)

def potentialMap (j : Fin d) : Potentials j →L[ℝ] solenoidalSchwartz d :=
  ∑ i : {i : Fin d // i ≠ j}, (curl i.val j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {k : Fin d // k ≠ j} => 𝓢(V d, ℝ)) i)

theorem component_potentialMap (j : Fin d) (F : Potentials j) (i : {k : Fin d // k ≠ j}) :
    component i.val (potentialMap j F) = direction j (F i) := by
  simp only [potentialMap, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, map_sum]
  rw [Finset.sum_eq_single i]
  · simp [component_curl, i.property]
  · intro k _ hk
    have hne : i.val ≠ k.val := fun he => hk (Subtype.ext he.symm)
    simp [component_curl, hne, i.property]
  · simp

theorem distinguished_component (j : Fin d) (F : Potentials j) :
    component j (potentialMap j F) =
      ∑ i : {k : Fin d // k ≠ j}, -(direction i.val (F i)) := by
  simp only [potentialMap, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [component_curl, Ne.symm i.property]

theorem potentialMap_injective (j : Fin d) : Function.Injective (potentialMap j) := by
  intro F G h
  funext i
  apply direction_injective j
  simpa only [component_potentialMap] using congrArg (component i.val) h

/-- The remaining range problem is precisely existence of one-dimensional
Schwartz primitives for the non-distinguished components. -/
theorem mem_range_potentialMap_iff (j : Fin d) (u : solenoidalSchwartz d) :
    u ∈ Set.range (potentialMap j) ↔
      ∀ i : {k : Fin d // k ≠ j}, component i.val u ∈ Set.range (direction j) := by
  constructor
  · rintro ⟨F, rfl⟩ i
    exact ⟨F i, (component_potentialMap j F i).symm⟩
  · intro h
    let F : Potentials j := fun i => Classical.choose (h i)
    refine ⟨F, eq_of_other_components j ?_⟩
    intro i hi
    let k : {k : Fin d // k ≠ j} := ⟨i, hi⟩
    exact (component_potentialMap j F k).trans (Classical.choose_spec (h k))

end

end EmporerAllDimensions.SchwartzCurl
