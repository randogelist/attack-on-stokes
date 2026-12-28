import MMSMPhysical.TotalAction.Compact.Spine.Spectral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! BX42, (99). Work in frequency coordinates. Reality and the zero
mode are imposed on a representative, so the construction never
evaluates a chosen Euclidean L² class at a distinguished point. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize.R05.Compact
open scoped ComplexConjugate

abbrev Components (d : ℕ) := EuclideanSpace ℂ (Fin d)

structure Frequencies (X : Type) [MeasurableSpace X] [Zero X] [Neg X] (d : ℕ) where
  σ : Measure X
  κ : X → Fin d → ℝ
  ω : X → ℝ
  measurable : Measurable ω
  even : ∀ x, ω (-x) = ω x

namespace Frequencies

variable {X : Type} [MeasurableSpace X] [Zero X] [Neg X] {d : ℕ} (a : Frequencies X d)

def scale (m : Weight) (f : X → Components d) (x : X) : Components d :=
  m.val (a.ω x) • f x

structure Regular (f : X → Components d) : Prop where
  zero : f 0 = 0
  real : ∀ x j, f (-x) j = conj (f x j)
  perp : ∀ x, ∑ j, (a.κ x j : ℂ) * f x j = 0
  weighted : ∀ m : Weight, MemLp (a.scale m f) 2 a.σ

theorem regular_zero : a.Regular 0 := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro x j
    simp
  · intro x
    simp
  · intro m
    have he : a.scale m 0 = 0 := by
      funext x
      simp only [scale,Pi.zero_apply,smul_zero]
    rw [he]
    exact MemLp.zero

variable {a} {f g : X → Components d}

theorem Regular.add (hf : a.Regular f) (hg : a.Regular g) : a.Regular (f+g) := by
  refine ⟨by rw [Pi.add_apply,hf.zero,hg.zero,zero_add],?_,?_,?_⟩
  · intro x j
    simp only [Pi.add_apply,PiLp.add_apply,hf.real,hg.real,map_add]
  · intro x
    simp only [Pi.add_apply,PiLp.add_apply,mul_add,Finset.sum_add_distrib,hf.perp,hg.perp,zero_add]
  · intro m
    have he : a.scale m (f+g) = a.scale m f + a.scale m g := by
      funext x
      simp only [scale,Pi.add_apply,smul_add]
    rw [he]
    exact (hf.weighted m).add (hg.weighted m)

private theorem orth_smul (v : Components d) (k : Fin d → ℝ) (r : ℝ)
    (h : ∑ j, (k j : ℂ) * v j = 0) :
    ∑ j, (k j : ℂ) * (r • v) j = 0 := by
  calc
    _ = (r : ℂ) * ∑ j, (k j : ℂ) * v j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [PiLp.smul_apply,Complex.real_smul,mul_left_comm]
    _ = 0 := by rw [h,mul_zero]

theorem Regular.smul (hf : a.Regular f) (r : ℝ) : a.Regular (r • f) := by
  refine ⟨by rw [Pi.smul_apply,hf.zero,smul_zero],?_,?_,?_⟩
  · intro x j
    simp only [Pi.smul_apply,PiLp.smul_apply,Complex.real_smul,hf.real,map_mul,Complex.conj_ofReal]
  · intro x
    exact orth_smul _ _ r (hf.perp x)
  · intro m
    have he : a.scale m (r • f) = r • a.scale m f := by
      funext x
      simp only [scale,Pi.smul_apply]
      exact smul_comm _ _ _
    rw [he]
    exact (hf.weighted m).const_smul r

theorem Regular.scale (hf : a.Regular f) (m : Weight) : a.Regular (a.scale m f) := by
  refine ⟨by rw [Frequencies.scale,hf.zero,smul_zero],?_,?_,?_⟩
  · intro x j
    simp only [Frequencies.scale,a.even,PiLp.smul_apply,Complex.real_smul,hf.real,
      map_mul,Complex.conj_ofReal]
  · intro x
    exact orth_smul _ _ (m.val (a.ω x)) (hf.perp x)
  · intro n
    have he : a.scale n (a.scale m f) = a.scale (Weight.prod n m) f := by
      funext x
      exact smul_smul _ _ _
    rw [he]
    exact hf.weighted _

variable (a)

/-- A subspace with the inherited norm. All orders enter membership
only. A jump discontinuity of a sharp multiplier is harmless here. -/
def core : Submodule ℝ (Lp (Components d) 2 a.σ) where
  carrier := {u | ∃ f : X → Components d, (⇑u =ᵐ[a.σ] f) ∧ a.Regular f}
  zero_mem' := ⟨0,Lp.coeFn_zero _ _ _,a.regular_zero⟩
  add_mem' := by
    rintro u v ⟨f,hu,hf⟩ ⟨g,hv,hg⟩
    refine ⟨f+g,?_,hf.add hg⟩
    filter_upwards [Lp.coeFn_add u v,hu,hv] with x h h₁ h₂
    simpa only [Pi.add_apply,h₁,h₂] using h
  smul_mem' := by
    rintro r u ⟨f,hu,hf⟩
    refine ⟨r • f,?_,hf.smul r⟩
    filter_upwards [Lp.coeFn_smul r u,hu] with x h h₁
    simpa only [Pi.smul_apply,h₁] using h

/-- Kinetic Parseval in frequency coordinates is the definition of the
L² inner product. The physical change of coordinates is a separate step. -/
def range : FourierRange (↥(a.core)) X (Components d) where
  σ := a.σ
  ω := a.ω
  measurable := a.measurable
  coeff := fun f => ⇑f.val
  mixed := fun f g => L2.integrable_inner (𝕜 := ℝ) f.val g.val
  parseval := fun f g => L2.inner_def (𝕜 := ℝ) f.val g.val
  stable := by
    intro m u
    obtain ⟨f,hu,hf⟩ := u.property
    have hm := hf.weighted m
    refine ⟨⟨hm.toLp _,a.scale m f,hm.coeFn_toLp,hf.scale m⟩,?_⟩
    change ∀ᵐ x ∂a.σ, (hm.toLp (a.scale m f)) x = m.val (a.ω x) • u.val x
    filter_upwards [hm.coeFn_toLp,hu] with x h h'
    change (hm.toLp (a.scale m f)) x = m.val (a.ω x) • u.val x
    exact h.trans (congrArg (fun z : Components d => m.val (a.ω x) • z) h'.symm)

def calculus : Calculus (↥(a.core)) := a.range.calculus

theorem moment (j : ℕ) (u : ↥(a.core)) :
    a.calculus.moment j u = ∫ x, |a.ω x| ^ j * ‖u.val x‖ ^ 2 ∂a.σ :=
  a.range.moment j u

end Frequencies
end MMSMPhysical.TotalAction.Realize.R05.Compact
end
