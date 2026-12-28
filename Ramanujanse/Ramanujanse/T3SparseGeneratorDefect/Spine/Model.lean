import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Data.ENNReal.Real
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.OuterMeasure.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
One global potential, sampled pointwise on the dilated nonzero seeds.
The viscosity is a type parameter. H is the ambient state space and X
the stronger topology used to approximate the unbounded generator.
-/

noncomputable section

set_option autoImplicit false

open Set Filter
open scoped ENNReal Topology

namespace T3SparseGeneratorDefect

structure Model (H X : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] (ν : ℝ) where
  nu_pos : 0 < ν
  embed : X → H
  F : X → H
  Z : X → ℝ
  J : H →L[ℝ] H
  dilate : X → X
  seeds : Set X
  regular : Set H
  action : H → ℝ
  embed_dilate : ∀ x, embed (dilate x) = J (embed x)
  F_dilate : ∀ x, F (dilate x) = (4 : ℝ) • J (F x)
  Z_dilate : ∀ x, Z (dilate x) = 16 * Z x
  seed_pos : ∀ x ∈ seeds, 0 < Z x

/-- The same normalized C¹ function on all of H is used for every probe. -/
abbrev Potential (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] :=
  {V : H → ℝ // ContDiff ℝ 1 V ∧ V 0 = 0}

variable {H X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {ν : ℝ}

def zeroPotential : Potential H :=
  ⟨fun _ => 0, contDiff_const, rfl⟩

namespace Model

variable (D : Model H X ν)

def q (x : X) : ℝ := D.Z x ^ 2 / ν ^ 3

def slope (V : Potential H) (x : X) : ℝ :=
  fderiv ℝ V.val (D.embed x) (D.F x)

def pullSlope (V : Potential H) (x : X) : ℝ :=
  fderiv ℝ V.val (D.J (D.embed x)) (D.J (D.F x))

def probes : Set H := (fun x => D.embed (D.dilate x)) '' D.seeds

def Global : Prop := D.regular = univ

def Exact (V : Potential H) : Prop :=
  ∀ b : D.seeds, D.slope V (D.dilate b.val) = -D.q (D.dilate b.val)

def Coercive (V : Potential H) (c : ℝ) : Prop :=
  ∀ b : D.seeds, D.slope V (D.dilate b.val) ≤ -c * D.q (D.dilate b.val)

def error (V : Potential H) (b : D.seeds) : ℝ :=
  |1 + D.slope V (D.dilate b.val) / D.q (D.dilate b.val)|

/-- Extended reals permit unbounded rows and require no attainment assumption. -/
def rowLoss (V : Potential H) : ℝ≥0∞ :=
  ⨆ b : D.seeds, ENNReal.ofReal (D.error V b)

def defect : ℝ≥0∞ := ⨅ V : Potential H, D.rowLoss V

theorem q_dilate (x : X) : D.q (D.dilate x) = 256 * D.q x := by
  unfold q
  rw [D.Z_dilate]
  ring

theorem q_probe_pos (b : D.seeds) : 0 < D.q (D.dilate b.val) := by
  rw [D.q_dilate]
  exact mul_pos (by norm_num)
    (div_pos (pow_pos (D.seed_pos b.val b.property) 2) (pow_pos D.nu_pos 3))

theorem slope_dilate (V : Potential H) (x : X) :
    D.slope V (D.dilate x) = 4 * D.pullSlope V x := by
  unfold slope pullSlope
  rw [D.embed_dilate, D.F_dilate, map_smul, smul_eq_mul]

theorem zero_slope (x : X) : D.slope zeroPotential x = 0 := by
  change fderiv ℝ (fun _ : H => (0 : ℝ)) (D.embed x) (D.F x) = 0
  simp

end Model

def CX_T3_SPARSE_GENERATOR (D : Model H X ν) : Prop :=
  ∃ V : Potential H, D.Exact V

end T3SparseGeneratorDefect

end
