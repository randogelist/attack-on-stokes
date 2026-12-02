import Mathlib.Algebra.Lie.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Spine.Bridges.M5_1
import Spine.Bridges.FrechetTower
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.MetricSpace.PiNat
namespace AttackOnStokes.Bridges.M5_1
open Set Filter FrechetTower
open scoped Topology ContDiff BigOperators
noncomputable section

section Scale
variable {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    (p : ∀ j, E (j+1) →L[ℝ] E j)

abbrev Indices := (Σ _ : ℕ, Fin 1)

/-- The finite suprema of the Sobolev norms generate exactly the projective
limit topology, including when the inclusion maps have different norms. -/
def levelNorms : SeminormFamily ℝ (coherent p) Indices := fun j =>
  (normSeminorm ℝ (E j.1)).comp (ev p j.1).toLinearMap

theorem sobolevTopology : WithSeminorms (levelNorms p) :=
  (coherent p).subtype.withSeminorms_induced (withSeminorms_pi fun j => norm_withSeminorms ℝ (E j))

def towerSeminorm (n : ℕ) : Seminorm ℝ (coherent p) :=
  ((Encodable.decode (α:=Finset Indices) n).getD ∅).sup (levelNorms p)

theorem towerOpen (U : Set (coherent p)) :
    IsOpen U ↔ ∀ h ∈ U, ∃ n : ℕ, ∃ r > 0, ∀ k, towerSeminorm p n (k-h) < r → k ∈ U := by
  rw [(sobolevTopology p).isOpen_iff_mem_balls]
  constructor
  · intro hn h hh
    obtain ⟨s,r,hr,sub⟩ := hn h hh
    exact ⟨Encodable.encode s,r,hr,fun k hk => sub (by simpa [towerSeminorm,Seminorm.mem_ball] using hk)⟩
  · intro hn h hh
    obtain ⟨n,r,hr,sub⟩ := hn h hh
    exact ⟨(Encodable.decode (α:=Finset Indices) n).getD ∅,r,hr,fun k hk => sub k hk⟩

end Scale

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def smoothScalars (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Submodule ℝ (V → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := (contDiff_const (c:=(0:ℝ)) : ContDiff ℝ ∞ fun _ : V => (0:ℝ))
  add_mem' {f _g} hf hg := (show ContDiff ℝ ∞ f from hf).add hg
  smul_mem' r f hf := (show ContDiff ℝ ∞ f from hf).const_smul r

/-- One spatial derivative on smooth scalar functions. -/
def along {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V → V) (hv : ContDiff ℝ ∞ v) (f : smoothScalars V) : smoothScalars V :=
  ⟨fun x => fderiv ℝ f.val x (v x),((show ContDiff ℝ ∞ f.val from f.property).fderiv_right (m:=∞) (by simp)).clm_apply hv⟩

section Fields
variable {d : ℕ} {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]

/-- A safe Sobolev tower, with physical distributional inclusions and the
bounded one-derivative product furnished by the native safe-order estimates. -/
structure FieldScale (E : ℕ → Type*) [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)] (d : ℕ) where
  down : ∀ j, E (j+1) →L[ℝ] E j
  product : ∀ j, E (j+1) →L[ℝ] E (j+1) →L[ℝ] E j
  compatible : ∀ j (a b : coherent down), down j (product (j+1) (a.1 (j+2)) (b.1 (j+2))) =
    product j (a.1 (j+1)) (b.1 (j+1))
  field : coherent down →ₗ[ℝ] (Space d → Space d)
  separates : Function.Injective field
  smooth : ∀ u, ContDiff ℝ ∞ (field u)
  identifies : ∀ a b (x : Space d), field ⟨fun j => product j (a.1 (j+1)) (b.1 (j+1)),fun j => compatible j a b⟩ x =
    fderiv ℝ (field b) x (field a x)

namespace FieldScale
variable (c : FieldScale E d)
abbrev S := coherent c.down

def advect (u v : c.S) : c.S :=
  ⟨fun j => c.product j (u.1 (j+1)) (v.1 (j+1)),fun j => c.compatible j u v⟩
def bracket (u v : c.S) : c.S := c.advect u v - c.advect v u
def action (u : c.S) := along (c.field u) (c.smooth u)

theorem advect_continuous : Continuous (fun z : c.S × c.S => c.advect z.1 z.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi; intro j
  exact ((c.product j).continuous.comp ((ev c.down (j+1)).continuous.comp continuous_fst)).clm_apply
    ((ev c.down (j+1)).continuous.comp continuous_snd)

theorem bracket_continuous : Continuous (fun z : c.S × c.S => c.bracket z.1 z.2) :=
  c.advect_continuous.sub (c.advect_continuous.comp continuous_swap)

theorem physicalBracket (u v : c.S) : c.field (c.bracket u v) = VectorField.lieBracket ℝ (c.field u) (c.field v) := by
  rw [bracket,map_sub]; funext x; exact congrArg₂ (·-·) (c.identifies u v x) (c.identifies v u x)

theorem commutator (u v : c.S) (f : smoothScalars (Space d)) :
    c.action u (c.action v f) - c.action v (c.action u f) = c.action (c.bracket u v) f := by
  apply Subtype.ext; funext x
  change _ - _ = fderiv ℝ f.val x (c.field (c.bracket u v) x)
  rw [c.physicalBracket]
  exact (VectorField.fderiv_apply_lieBracket (show ContDiff ℝ ∞ f.val from f.property).contDiffAt (by simp; exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
    ((c.smooth v).differentiable (by simp) x) ((c.smooth u).differentiable (by simp) x)).symm

theorem jacobi (u v w : c.S) :
    c.bracket u (c.bracket v w) + c.bracket v (c.bracket w u) + c.bracket w (c.bracket u v) = 0 := by
  apply c.separates
  simp only [map_add,map_zero,c.physicalBracket]
  funext x
  simp only [Pi.add_apply,Pi.zero_apply]
  have J := VectorField.leibniz_identity_lieBracket (𝕜:=ℝ) (x:=x) (by simp; exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top) : minSmoothness ℝ 2 ≤ ∞)
    (c.smooth u).contDiffAt (c.smooth v).contDiffAt (c.smooth w).contDiffAt
  have negUV := VectorField.lieBracket_swap (𝕜:=ℝ) (V:=c.field w) (W:=VectorField.lieBracket ℝ (c.field u) (c.field v)) (x:=x)
  have negUW : VectorField.lieBracket ℝ (c.field w) (c.field u) = -VectorField.lieBracket ℝ (c.field u) (c.field w) :=
    funext fun _ => VectorField.lieBracket_swap
  rw [J,negUV,negUW]
  have negbr (v w : Space d → Space d) (hw : Differentiable ℝ w) :
      VectorField.lieBracket ℝ v (-w) x = -VectorField.lieBracket ℝ v w x := by
    simp [VectorField.lieBracket, fderiv_neg]; abel
  rw [negbr _ _ (((c.smooth u).lieBracket_vectorField (c.smooth w) (m:=∞) (by simp)).differentiable (by simp))]
  abel

end FieldScale
end Fields

section Tests
variable {d : ℕ} {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
namespace FieldScale
variable (c : FieldScale E d)

def shiftPeriodic {V : Type*} (f : Space d → V) : Prop :=
  ∀ (i : Fin d) x, f (x + EuclideanSpace.single i (1:ℝ)) = f x

theorem derivative_shift {φ : Space d → ℝ} (periodic : shiftPeriodic φ) (i : Fin d) (x : Space d) :
    fderiv ℝ φ (x+EuclideanSpace.single i 1) = fderiv ℝ φ x := by
  have eq : (fun y : Space d => φ (y+EuclideanSpace.single i 1)) = φ := funext (periodic i)
  simpa only [fderiv_comp_add_right] using congrArg (fun f => fderiv ℝ f x) eq

def isTest (torus : Bool) (φ : smoothScalars (Space d)) : Prop :=
  if torus then shiftPeriodic φ.val else HasCompactSupport φ.val

theorem testAlong (torus : Bool) (h : c.S) (per : torus = true → shiftPeriodic (c.field h))
    {φ : smoothScalars (Space d)} (hφ : isTest torus φ) : isTest torus (c.action h φ) := by
  cases torus with
  | false =>
    change HasCompactSupport φ.val at hφ
    apply (hφ.fderiv ℝ).mono
    intro x hmem hz
    apply hmem; change fderiv ℝ φ.val x (c.field h x) = 0
    rw [show fderiv ℝ φ.val x = 0 from hz]; rfl
  | true =>
    change shiftPeriodic φ.val at hφ
    intro i x
    change fderiv ℝ φ.val _ (c.field h _) = fderiv ℝ φ.val x (c.field h x)
    rw [derivative_shift hφ,per rfl i]

def component (h : c.S) (i : Fin d) : smoothScalars (Space d) :=
  ⟨fun x => c.field h x i,(EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.comp (c.smooth h)⟩

theorem action_component (h k : c.S) (i : Fin d) (x : Space d) :
    (c.action h (c.component k i)).val x = c.field (c.advect h k) x i := by
  change fderiv ℝ ((EuclideanSpace.proj (𝕜:=ℝ) i) ∘ c.field k) x (c.field h x) = _
  unfold advect
  rw [c.identifies h k x,fderiv_comp _ (EuclideanSpace.proj (𝕜:=ℝ) i).differentiableAt ((c.smooth k).differentiable (by simp) x),
    (EuclideanSpace.proj (𝕜:=ℝ) i).fderiv]; rfl

end FieldScale
end Tests

open MeasureTheory
def cell (d : ℕ) : Set (Space d) :=
  (WithLp.toLp 2 : (Fin d → ℝ) → Space d) '' Icc 0 1

theorem cell_compact (d : ℕ) : IsCompact (cell d) :=
  isCompact_Icc.image (PiLp.continuous_toLp 2 _)

def nativeVolume (d : ℕ) (torus : Bool) : Measure (Space d) :=
  if torus then volume.restrict (cell d) else volume

theorem testGradientLp {d : ℕ} (torus : Bool) (φ : smoothScalars (Space d)) (h : FieldScale.isTest torus φ) :
    MemLp (fderiv ℝ φ.val) 2 (nativeVolume d torus) := by
  have hc := ((show ContDiff ℝ ∞ φ.val from φ.property).fderiv_right (m:=∞) (by simp)).continuous
  cases torus with
  | false => change MemLp _ 2 volume; exact hc.memLp_of_hasCompactSupport ((show HasCompactSupport φ.val from h).fderiv ℝ)
  | true =>
    apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    exact (hc.norm.pow 2).continuousOn.integrableOn_compact (cell_compact d)

theorem constantCovectorLp (d : ℕ) (i : Fin d) : MemLp (fun _ : Space d => EuclideanSpace.proj (𝕜:=ℝ) i) 2 (nativeVolume d true) := by
  apply (memLp_two_iff_integrable_sq_norm continuous_const.aestronglyMeasurable).mpr
  exact continuousOn_const.integrableOn_compact (cell_compact d)

section Realization
variable {d : ℕ} {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
variable (c : FieldScale E d) (torus : Bool)

structure Realization where
  l2 : c.S →L[ℝ] Lp (Space d) 2 (nativeVolume d torus)
  represents : ∀ h, (l2 h : Space d → Space d) =ᵐ[nativeVolume d torus] c.field h
  periodic : torus = true → ∀ h, FieldScale.shiftPeriodic (c.field h)

namespace Realization
variable {c torus} (R : Realization c torus)

def functional (w : Space d → Space d →L[ℝ] ℝ) (hw : MemLp w 2 (nativeVolume d torus)) : c.S →L[ℝ] ℝ :=
  (((ContinuousLinearMap.apply ℝ ℝ (E:=Space d)).lpPairing (nativeVolume d torus) 2 2).flip (hw.toLp w)).comp R.l2

theorem functional_value (w : Space d → Space d →L[ℝ] ℝ) (hw : MemLp w 2 (nativeVolume d torus)) (h : c.S) :
    R.functional w hw h = ∫ x, w x (c.field h x) ∂nativeVolume d torus := by
  change (ContinuousLinearMap.apply ℝ ℝ (E:=Space d)).lpPairing (nativeVolume d torus) 2 2 (R.l2 h) (hw.toLp w) = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae; filter_upwards [R.represents h,hw.coeFn_toLp] with x hx hwx
  rw [hx,hwx]; rfl

include R in
theorem integrable_pair (w : Space d → Space d →L[ℝ] ℝ) (hw : MemLp w 2 (nativeVolume d torus)) (h : c.S) :
    Integrable (fun x => w x (c.field h x)) (nativeVolume d torus) := by
  have hv := (memLp_congr_ae (R.represents h)).mp (Lp.memLp (R.l2 h))
  exact memLp_one_iff_integrable.mp ((ContinuousLinearMap.apply ℝ ℝ (E:=Space d)).memLp_of_bilin 1 hv hw)

/-- Distributional divergence tested on compactly supported smooth functions
in space, or all smooth periodic tests on a torus cell. -/
def flux (φ : smoothScalars (Space d)) (hf : FieldScale.isTest torus φ) :=
  R.functional (fderiv ℝ φ.val) (testGradientLp torus φ hf)

def mean (ht : torus = true) (i : Fin d) : c.S →L[ℝ] ℝ :=
  R.functional (fun _ => EuclideanSpace.proj (𝕜:=ℝ) i) (ht ▸ constantCovectorLp d i)

def solenoidal : Submodule ℝ c.S :=
  (⨅ (φ : smoothScalars (Space d)) (hφ : FieldScale.isTest torus φ), (R.flux φ hφ).ker) ⊓
  (⨅ (ht : torus = true) (i : Fin d), (R.mean ht i).ker)

theorem solenoidal_iff (h : c.S) : h ∈ R.solenoidal ↔
    (∀ φ (hf : FieldScale.isTest torus φ), R.flux φ hf h = 0) ∧ (∀ ht i, R.mean ht i h = 0) := by
  simp [solenoidal,Submodule.mem_inf,Submodule.mem_iInf,LinearMap.mem_ker]

theorem closedSolenoidal : IsClosed (R.solenoidal : Set c.S) := by
  change IsClosed {u | u ∈ R.solenoidal}
  simp_rw [solenoidal_iff]
  change IsClosed ({h | ∀ φ (hf : FieldScale.isTest torus φ), R.flux φ hf h = 0} ∩ {h | ∀ ht i, R.mean ht i h = 0})
  apply IsClosed.inter
  · simp only [Set.ofPred_forall]; exact isClosed_iInter (fun φ => isClosed_iInter fun hf => (R.flux φ hf).isClosed_ker)
  · simp only [Set.ofPred_forall]; exact isClosed_iInter (fun ht => isClosed_iInter fun i => (R.mean ht i).isClosed_ker)

end Realization
end Realization

section LieCore
variable {d : ℕ} {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
variable {c : FieldScale E d} {torus : Bool}
namespace Realization
variable (R : Realization c torus)

theorem flux_value (φ : smoothScalars (Space d)) (hφ : FieldScale.isTest torus φ) (u : c.S) :
    R.flux φ hφ u = ∫ x, (c.action u φ).val x ∂nativeVolume d torus :=
  R.functional_value _ _ _

theorem mean_value (ht : torus = true) (i : Fin d) (u : c.S) :
    R.mean ht i u = ∫ x, c.field u x i ∂nativeVolume d torus := R.functional_value _ _ _

theorem bracket_mem {u v : c.S} (hu : u ∈ R.solenoidal) (hv : v ∈ R.solenoidal) :
    c.bracket u v ∈ R.solenoidal := by
  obtain ⟨solU,_⟩ := (R.solenoidal_iff _).mp hu
  obtain ⟨solV,_⟩ := (R.solenoidal_iff _).mp hv
  apply (R.solenoidal_iff _).mpr
  constructor
  · intro φ hφ
    have tv := c.testAlong torus v (fun ht => R.periodic ht v) hφ
    have tu := c.testAlong torus u (fun ht => R.periodic ht u) hφ
    have I₁ := R.integrable_pair _ (testGradientLp torus _ tv) u
    have I₂ := R.integrable_pair _ (testGradientLp torus _ tu) v
    change Integrable (c.action u (c.action v φ)).val _ at I₁
    change Integrable (c.action v (c.action u φ)).val _ at I₂
    rw [R.flux_value,← c.commutator]
    change (∫ x, (c.action u (c.action v φ)).val x - (c.action v (c.action u φ)).val x ∂_) = _
    rw [integral_sub I₁ I₂,← R.flux_value _ tv,← R.flux_value _ tu,solU,solV,sub_zero]
  · intro ht i
    have ok (h : c.S) : FieldScale.isTest torus (c.component h i) := by
      unfold FieldScale.isTest; rw [if_pos (show torus = true from ht)]
      intro j x; exact congrArg (fun y : Space d => y i) (R.periodic ht h j x)
    have I₁ := R.integrable_pair _ (testGradientLp torus _ (ok v)) u
    have I₂ := R.integrable_pair _ (testGradientLp torus _ (ok u)) v
    change Integrable (c.action u (c.component v i)).val _ at I₁
    change Integrable (c.action v (c.component u i)).val _ at I₂
    rw [R.mean_value]
    calc
      _ = ∫ x, (c.action u (c.component v i)).val x - (c.action v (c.component u i)).val x ∂nativeVolume d torus := by
        apply integral_congr_ae; apply Eventually.of_forall; intro x
        dsimp only
        rw [c.action_component,c.action_component,FieldScale.bracket,map_sub]; rfl
      _ = _ := by rw [integral_sub I₁ I₂,← R.flux_value _ (ok v),← R.flux_value _ (ok u),solU,solV,sub_zero]

def nativeContext : Context c.S (smoothScalars (Space d)) where
  core := R.solenoidal
  derivative k h := c.advect h k
  action := c.action
  seminorm n := towerSeminorm c.down n

local instance productMetric : MetricSpace (∀ j, E j) := PiCountable.metricSpace

/-- On the real H∞ field space the bracket is jointly continuous, preserves
distributional divergence and periodic zero mean, represents the commutator
on smooth scalar tests, and satisfies Jacobi. Its closed solenoidal subspace
inherits the complete Fréchet topology and the same continuous bracket. -/
theorem nativeLieCore [∀ j, CompleteSpace (E j)] :
    conclusion R.nativeContext ∧ CompleteSpace R.solenoidal ∧
      LocallyConvexSpace ℝ R.solenoidal ∧
      Continuous (fun z : R.solenoidal × R.solenoidal =>
        (⟨c.bracket z.1.val z.2.val,R.bracket_mem z.1.property z.2.property⟩ : R.solenoidal)) := by
  refine ⟨⟨⟨inferInstance,?_,?_,towerOpen c.down⟩,
    ⟨c.bracket_continuous,fun _ hu _ hv => R.bracket_mem hu hv⟩,c.commutator,c.jacobi⟩,
    R.closedSolenoidal.completeSpace_coe,inferInstance,?_⟩
  · exact fun n h k => ⟨apply_nonneg _ _,map_add_le_add _ _ _⟩
  · exact fun n r h => (towerSeminorm c.down n).smul' r h
  · apply Continuous.subtype_mk
    exact c.bracket_continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))


theorem oneDerivativeBound (j : ℕ) (u v : c.S) :
    ‖(c.bracket u v).1 j‖ ≤ 2 * ‖c.product j‖ * ‖u.1 (j+1)‖ * ‖v.1 (j+1)‖ := by
  apply (norm_sub_le _ _).trans
  exact ((add_le_add ((c.product j).le_opNorm₂ (u.1 _) (v.1 _))
    ((c.product j).le_opNorm₂ (v.1 _) (u.1 _)))).trans_eq (by ring)

/-- The Lie-ring operations on the actual closed subspace, with the
one-derivative Sobolev bound at each cofinal level. -/
@[instance_reducible] def coreLieRing : LieRing R.solenoidal where
  toAddCommGroup := inferInstance
  bracket u v := ⟨c.bracket u.val v.val,R.bracket_mem u.property v.property⟩
  add_lie u v w := by
    apply Subtype.ext; apply Subtype.ext; funext j
    change c.product j (u.val.1 _ + v.val.1 _) (w.val.1 _) - c.product j (w.val.1 _) (u.val.1 _ + v.val.1 _) = _
    simp only [map_add,add_apply]; dsimp [FieldScale.bracket,FieldScale.advect]; abel
  lie_add u v w := by
    apply Subtype.ext; apply Subtype.ext; funext j
    change c.product j (u.val.1 _) (v.val.1 _ + w.val.1 _) - c.product j (v.val.1 _ + w.val.1 _) (u.val.1 _) = _
    simp only [map_add,add_apply]; dsimp [FieldScale.bracket,FieldScale.advect]; abel
  lie_self u := Subtype.ext (sub_self _)
  leibniz_lie u v w := by
    apply Subtype.ext; apply c.separates; funext x
    change c.field (c.bracket _ (c.bracket _ _)) x = c.field (c.bracket (c.bracket _ _) _ + c.bracket _ (c.bracket _ _)) x
    simp only [map_add,Pi.add_apply,c.physicalBracket]
    exact VectorField.leibniz_identity_lieBracket
      (by simp; exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top) : minSmoothness ℝ 2 ≤ ∞)
      (c.smooth _).contDiffAt (c.smooth _).contDiffAt (c.smooth _).contDiffAt

attribute [local instance] coreLieRing

@[instance_reducible] def coreLieAlgebra : LieAlgebra ℝ R.solenoidal where
  toModule := inferInstance
  lie_smul r u v := by
    apply Subtype.ext; apply Subtype.ext; funext j
    change c.product j (u.val.1 _) (r • v.val.1 _) - c.product j (r • v.val.1 _) (u.val.1 _) = _
    simp only [map_smul,smul_apply]
    exact (smul_sub r _ _).symm

end Realization
end LieCore

#print axioms Realization.nativeLieCore
#print axioms Realization.coreLieAlgebra
end
end AttackOnStokes.Bridges.M5_1
