import Spine.Bridges.GraphData
import Mathlib.MeasureTheory.Function.Holder
namespace AttackOnStokes.Bridges.TensorReadout
open MeasureTheory Set FourierTrace StokesSpectrum GraphData
open scoped ENNReal Interval

noncomputable section
set_option backward.isDefEq.respectTransparency false
local instance : Fact (1 ≤ (4:ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple 4 4 2 := ⟨by
  apply (ENNReal.toReal_eq_toReal_iff' (by norm_num) (by norm_num)).mp
  rw [ENNReal.toReal_add (by norm_num) (by norm_num)]
  norm_num⟩

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
def tensorNorm (P : E →L[ℝ] E →L[ℝ] W) := ‖P‖

private theorem product_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : E →L[ℝ] E →L[ℝ] W) (x y : Lp E 4 μ) : ‖P.holder 2 x y‖ ≤ tensorNorm P*‖x‖*‖y‖ := P.norm_holder_apply_apply_le (r:=2) x y

variable {d : ℕ} {α : Type*} [MeasurableSpace α] (M : Model d α)
variable {b : Bool} {T ν c : ℝ} {hT : 0 < T} {hν : 0 < ν}
variable (Q : Bounded M b hT hν c) (hc : 0 ≤ c) (P : H M →L[ℝ] H M →L[ℝ] W)

def alphaNorm (u : Data M T) := ‖embedding M Q hc u‖

/-- Time L² norm of the spatial order-s tensor product of the actual
half-order graph fields, with the supplied physical spatial tensor map. -/
def productNorm (u v : Data M T) := ‖P.holder 2 (embedding M Q hc u) (embedding M Q hc v)‖

theorem bound {D : ℝ} (hD : tensorNorm P≤D) (u v : Data M T) :
    productNorm M Q hc P u v ≤ D * alphaNorm M Q hc u * alphaNorm M Q hc v :=
  (product_bound P (embedding M Q hc u) (embedding M Q hc v)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (norm_nonneg _)) (norm_nonneg _))

#print axioms bound
end
end AttackOnStokes.Bridges.TensorReadout
