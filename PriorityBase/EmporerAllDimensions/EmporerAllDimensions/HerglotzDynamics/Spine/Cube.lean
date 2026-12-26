import EmporerAllDimensions.HerglotzDynamics.Spine.Matrix
import EmporerAllDimensions.HerglotzDynamics.Spine.Dynamics
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.CompactOpen

/-! Compact-open topology on the actual matrix functions. Joint continuity
of the sum on the cube times the upper half-plane gives the curried map. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics

open Topology
open scoped ComplexConjugate

abbrev Cube := ℕ → Set.Icc (0 : ℝ) 1
abbrev Upper := {z : ℂ // 0 < z.im}
abbrev Profiles := C(Upper, Block)

def coords (a : Cube) (n : ℕ) : ℂ := ((a n).val : ℂ)

theorem coords_bound (a : Cube) (n : ℕ) : ‖coords a n‖ ≤ 1 := by
  rw [coords, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (a n).property.1]
  exact (a n).property.2

theorem cube_mass (a : Cube) : FiniteMass (coords a) := finiteMass_of_unit (coords_bound a)

theorem coords_continuous (n : ℕ) : Continuous (fun a : Cube => coords a n) :=
  Complex.continuous_ofReal.comp (continuous_subtype_val.comp (continuous_apply n))

theorem atom_continuous (i j : Fin 2) : Continuous (fun z : ℂ => atom z i j) := by
  fin_cases i <;> fin_cases j
  · change Continuous (fun _ : ℂ => (1 : ℂ))
    exact continuous_const
  · change Continuous (fun z : ℂ => z)
    exact continuous_id
  · change Continuous (fun z : ℂ => conj z)
    exact Complex.continuous_conj
  · change Continuous (fun z : ℂ => 1 + conj z * z)
    exact continuous_const.add (Complex.continuous_conj.mul continuous_id)

theorem joint_continuous :
    Continuous (fun p : Cube × Upper => transform (coords p.1) p.2.val) := by
  apply continuous_matrix
  intro i j
  let term (n : ℕ) (p : Cube × Upper) :=
    mass (coords p.1) i j n / ((dyad n : ℂ) - p.2.val)
  have hc (n : ℕ) : Continuous (term n) := by
    have hm : Continuous (fun p : Cube × Upper => mass (coords p.1) i j n) :=
      (continuous_const (y := (dyad n : ℂ))).mul ((atom_continuous i j).comp ((coords_continuous n).comp continuous_fst))
    refine hm.div ((continuous_const (y := (dyad n : ℂ))).sub (continuous_subtype_val.comp continuous_snd)) ?_
    intro p
    exact norm_pos_iff.mp (p.2.property.trans_le (cauchy_height (dyad n) p.2.val))
  change Continuous (fun p : Cube × Upper => ∑' n, term n p)
  apply continuous_iff_continuousAt.mpr
  intro p
  let b := p.2.val.im / 2
  let U := {q : Cube × Upper | b < q.2.val.im}
  have hb : 0 < b := half_pos p.2.property
  have ho : IsOpen U := isOpen_lt continuous_const
    (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd))
  have hs : ContinuousOn (fun q => ∑' n, term n q) U := by
    refine continuousOn_tsum (f := term) (fun n => (hc n).continuousOn)
      ((dyad_summable.mul_right 2).div_const b) ?_
    intro n q hq
    change b < q.2.val.im at hq
    exact (cauchy_term_bound (z := q.2.val) (dyad n) (mass (coords q.1) i j n) hb hq.le).trans
      (div_le_div_of_nonneg_right (mass_bound (coords_bound q.1) i j n) hb.le)
  exact hs.continuousAt (ho.mem_nhds (show p ∈ U from half_lt_self p.2.property))

def cubeMap : C(Cube, Profiles) :=
  (⟨fun p : Cube × Upper => transform (coords p.1) p.2.val, joint_continuous⟩ :
    C(Cube × Upper, Block)).curry

theorem cubeMap_apply (a : Cube) (z : Upper) :
    cubeMap a z = transform (coords a) z.val := rfl

theorem cubeMap_injective : Function.Injective cubeMap := by
  intro a b hab
  have he : coords a = coords b := by
    apply transform_injective (cube_mass a) (cube_mass b)
    intro z hz
    exact congrArg (fun F : Profiles => F ⟨z, hz⟩ 0 1) hab
  funext n
  exact Subtype.ext (Complex.ofReal_injective (congrFun he n))

theorem cubeMap_closed : IsClosedEmbedding cubeMap :=
  cubeMap.continuous.isClosedEmbedding cubeMap_injective

/-- Uniformly valid on the entire compact model, including its limit points. -/
def IsProfile (F : Profiles) : Prop :=
  ∃ H : ℂ → Block, StrictHerglotz H ∧ ∀ z : Upper, F z = H z.val

theorem cubeMap_strict (a : Cube) : IsProfile (cubeMap a) :=
  ⟨transform (coords a), transform_strict (cube_mass a), cubeMap_apply a⟩

theorem matrix_embedding (X : Type*) [TopologicalSpace X] [T3Space X]
    [TopologicalSpace.SecondCountableTopology X] :
    ∃ f : X → Profiles, IsEmbedding f ∧ ∀ x, IsProfile (f x) := by
  obtain ⟨b, hb⟩ := cube_embedding X
  exact ⟨cubeMap ∘ b, cubeMap_closed.isEmbedding.comp hb, fun x => cubeMap_strict (b x)⟩

end EmporerAllDimensions.HerglotzDynamics
end
