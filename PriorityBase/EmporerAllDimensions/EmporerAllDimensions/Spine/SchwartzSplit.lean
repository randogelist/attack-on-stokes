import EmporerAllDimensions.Spine.SchwartzCurl
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Algebra.BigOperators.Fin

/-!
Reduce the vector-valued Schwartz problem to a one-coordinate scalar
splitting. In coordinates (t,y) the intended scalar maps are integration
in t, multiplication by a fixed unit-mass Schwartz factor in t, and a
primitive of the part with zero t-integral. Only scalar laws are inputs.
-/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.SchwartzSplit

open AttackOnStokes.Bridges.DomainFrechetIsomorphism
open ModifiedNSE.Euclidean SchwartzCurl
open scoped SchwartzMap BigOperators

abbrev Scalar (d : ℕ) := 𝓢(V d, ℝ)
abbrev Fields (d : ℕ) := solenoidalSchwartz d

structure Slice (d : ℕ) where
  avg : Scalar (d+1) →L[ℝ] Scalar d
  ext : Scalar d →L[ℝ] Scalar (d+1)
  prim : Scalar (d+1) →L[ℝ] Scalar (d+1)
  avg_ext : ∀ f, avg (ext f) = f
  avg_zero : ∀ f, avg (direction 0 f) = 0
  avg_succ : ∀ (i : Fin d) f, avg (direction i.succ f) = direction i (avg f)
  ext_succ : ∀ (i : Fin d) f, direction i.succ (ext f) = ext (direction i f)
  split : ∀ f, ext (avg f) + direction 0 (prim f) = f

variable {d : ℕ}

private def coord (i : Fin d) : 𝓢(V d, V d) →L[ℝ] Scalar d :=
  SchwartzMap.postcompCLM (PiLp.proj 2 (fun _ : Fin d => ℝ) i : V d →L[ℝ] ℝ)

private theorem coord_axis (i j : Fin d) (f : Scalar d) :
    coord i (axis j f) = if i = j then f else 0 := by
  apply DFunLike.ext
  intro x
  change (f x • basis j) i = (if i = j then f else 0) x
  by_cases h : i = j
  · subst i
    simp [basis, EuclideanSpace.single]
  · simp [basis, EuclideanSpace.single, PiLp.single_apply, h]

theorem field_ext {u v : Fields d} (h : ∀ i, component i u = component i v) : u = v := by
  apply Subtype.ext
  apply DFunLike.ext
  intro x
  apply PiLp.ext
  intro i
  exact congrArg (fun f : Scalar d => f x) (h i)

theorem divergence_sum (u : Fields d) : ∑ i, direction i (component i u) = 0 := by
  have he : (∑ i, axis i (component i u)) = u.val := by
    apply DFunLike.ext
    intro x
    apply PiLp.ext
    intro i
    have hc : coord i (∑ j, axis j (component j u)) = component i u := by
      rw [map_sum]
      simp [coord_axis]
    exact congrArg (fun f : Scalar d => f x) hc
  have hz : schwartzDivergence d u.val = 0 := u.property
  have h := (congrArg (schwartzDivergence d) he).trans hz
  simpa only [map_sum, divergence_axis] using h

namespace Slice
variable (s : Slice d)

private def lowerRaw : Fields (d+1) →L[ℝ] 𝓢(V d, V d) :=
  ∑ i : Fin d, (axis i).comp (s.avg.comp (component i.succ))

private theorem lower_mem (u : Fields (d+1)) : s.lowerRaw u ∈ solenoidalSchwartz d := by
  have h := congrArg s.avg (divergence_sum u)
  rw [Fin.sum_univ_succ, map_add, s.avg_zero, zero_add, map_sum, map_zero] at h
  change schwartzDivergence d (s.lowerRaw u) = 0
  simpa only [lowerRaw, sum_apply, ContinuousLinearMap.comp_apply, map_sum,
    divergence_axis, s.avg_succ] using h

def lower : Fields (d+1) →L[ℝ] Fields d :=
  s.lowerRaw.codRestrict (solenoidalSchwartz d) s.lower_mem

theorem lower_component (u : Fields (d+1)) (i : Fin d) :
    component i (s.lower u) = s.avg (component i.succ u) := by
  change coord i (s.lowerRaw u) = _
  simp [lowerRaw, sum_apply, map_sum, coord_axis]

private def liftRaw : Fields d →L[ℝ] 𝓢(V (d+1), V (d+1)) :=
  ∑ i : Fin d, (axis i.succ).comp (s.ext.comp (component i))

private theorem lift_mem (u : Fields d) : s.liftRaw u ∈ solenoidalSchwartz (d+1) := by
  change schwartzDivergence (d+1) (s.liftRaw u) = 0
  simp only [liftRaw, sum_apply, ContinuousLinearMap.comp_apply, map_sum,
    divergence_axis, s.ext_succ]
  rw [← map_sum, divergence_sum, map_zero]

def lift : Fields d →L[ℝ] Fields (d+1) :=
  s.liftRaw.codRestrict (solenoidalSchwartz (d+1)) s.lift_mem

theorem lift_component (u : Fields d) (i : Fin d) :
    component i.succ (s.lift u) = s.ext (component i u) := by
  change coord i.succ (s.liftRaw u) = _
  simp [liftRaw, sum_apply, map_sum, coord_axis]

theorem lower_lift (u : Fields d) : s.lower (s.lift u) = u := by
  apply field_ext
  intro i
  rw [lower_component, lift_component, s.avg_ext]

def curls (d : ℕ) : (Fin d → Scalar (d+1)) →L[ℝ] Fields (d+1) :=
  ∑ i : Fin d, (curl i.succ 0).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => Scalar (d+1)) i)

theorem curls_component (F : Fin d → Scalar (d+1)) (i : Fin d) :
    component i.succ (curls d F) = direction 0 (F i) := by
  simp [curls, sum_apply, map_sum, component_curl]

theorem lower_curls (F : Fin d → Scalar (d+1)) : s.lower (curls d F) = 0 := by
  apply field_ext
  intro i
  rw [lower_component, curls_component, s.avg_zero, map_zero]

def assemble : (Fields d × (Fin d → Scalar (d+1))) →L[ℝ] Fields (d+1) :=
  s.lift.coprod (curls d)

theorem assemble_apply (u : Fields d) (F : Fin d → Scalar (d+1)) :
    s.assemble (u,F) = s.lift u + curls d F := rfl

theorem assemble_injective : Function.Injective s.assemble := by
  rintro ⟨u,F⟩ ⟨v,G⟩ h
  rw [assemble_apply, assemble_apply] at h
  have huv := congrArg s.lower h
  rw [map_add, map_add, lower_lift, lower_lift, lower_curls, lower_curls,
    add_zero, add_zero] at huv
  subst v
  have he := add_left_cancel h
  refine Prod.ext rfl ?_
  funext i
  apply direction_injective (0 : Fin (d+1))
  simpa only [curls_component] using congrArg (component i.succ) he

def analyze : Fields (d+1) →L[ℝ] (Fields d × (Fin d → Scalar (d+1))) :=
  s.lower.prod (ContinuousLinearMap.pi (fun i : Fin d => s.prim.comp (component i.succ)))

theorem reconstruct (u : Fields (d+1)) : s.assemble (s.analyze u) = u := by
  change s.lift (s.lower u) + curls d (fun i => s.prim (component i.succ u)) = u
  apply eq_of_other_components (0 : Fin (d+1))
  intro i
  refine Fin.cases (fun h => (h rfl).elim) (fun j _ => ?_) i
  rw [map_add, lift_component, lower_component, curls_component]
  exact s.split _

def equiv : Fields (d+1) ≃L[ℝ] (Fields d × (Fin d → Scalar (d+1))) :=
  ContinuousLinearEquiv.equivOfInverse s.analyze s.assemble s.reconstruct
    (fun p => s.assemble_injective (s.reconstruct (s.assemble p)))

end Slice
end EmporerAllDimensions.SchwartzSplit
end
