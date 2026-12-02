import Emperor.Homeo
import Emperor.Linear
import Emperor.Weight
import Mathlib.Topology.Algebra.Module.Equiv

/-! Real-linear homeomorphism for the independently defined Sobolev topologies. -/

set_option autoImplicit false
open SingularClosure

namespace Emperor

noncomputable section

private theorem range_iff_arithmetic_predicates (b : ArithmeticCoeff) :
    b ∈ arithmeticFourierLinear.range ↔ ArithmeticRapid b ∧ ArithmeticReality b ∧
      ArithmeticMeanZero b ∧ ArithmeticSolenoidal b := by
  have h₁ : ArithmeticRapid b ↔ Rapid (toFourier b) := by
    simpa only [toArithmetic_toFourier] using arithmeticRapid_iff (toFourier b)
  have h₂ : ArithmeticReality b ↔ SpectralReality (toFourier b) := by
    simpa only [toArithmetic_toFourier] using arithmeticReality_iff (toFourier b)
  have h₃ : ArithmeticMeanZero b ↔ SpectralMeanZero (toFourier b) := by
    simpa only [toArithmetic_toFourier] using arithmeticMeanZero_iff (toFourier b)
  have h₄ : ArithmeticSolenoidal b ↔ SpectralSolenoidal (toFourier b) := by
    simpa only [toArithmetic_toFourier] using arithmeticSolenoidal_iff (toFourier b)
  exact (mem_arithmeticFourierLinear_range_iff b).trans
    (and_congr h₁.symm (and_congr h₂.symm (and_congr h₃.symm h₄.symm)))

/-- The carrier is given by coefficient conditions. Linear closure follows from
the range theorem for the actual cube Fourier transform. -/
def arithmeticSubmodule : Submodule ℝ ArithmeticCoeff where
  carrier := {b | ArithmeticRapid b ∧ ArithmeticReality b ∧
    ArithmeticMeanZero b ∧ ArithmeticSolenoidal b}
  zero_mem' := (range_iff_arithmetic_predicates 0).mp arithmeticFourierLinear.range.zero_mem
  add_mem' := by
    intro b c hb hc
    exact (range_iff_arithmetic_predicates _).mp
      (arithmeticFourierLinear.range.add_mem
        ((range_iff_arithmetic_predicates b).mpr hb) ((range_iff_arithmetic_predicates c).mpr hc))
  smul_mem' := by
    intro r b hb
    exact (range_iff_arithmetic_predicates _).mp
      (arithmeticFourierLinear.range.smul_mem r ((range_iff_arithmetic_predicates b).mpr hb))

theorem arithmeticSubmodule_eq_range : arithmeticSubmodule = arithmeticFourierLinear.range := by
  ext b
  exact (range_iff_arithmetic_predicates b).symm

theorem mem_arithmeticSubmodule_iff (b : ArithmeticCoeff) :
    b ∈ arithmeticSubmodule ↔ EuclideanRapid b ∧ ArithmeticReality b ∧
      ArithmeticMeanZero b ∧ ArithmeticSolenoidal b :=
  and_congr (arithmeticRapid_iff_euclideanRapid b) Iff.rfl

/-- Select the all-orders Sobolev topology on the submodule, which as a type
has the same carrier as the independently constructed physical datum space. -/
instance (priority := 2100) smoothSubmoduleSobolevTopology :
    TopologicalSpace ↥smoothFieldSubmodule := smoothFieldTopologicalSpace

/-- Select the arithmetic all-orders Sobolev topology on the constrained submodule. -/
instance (priority := 2100) arithmeticSubmoduleSobolevTopology :
    TopologicalSpace ↥arithmeticSubmodule := arithmeticFieldTopologicalSpace

def constrainedArithmeticLinearEquiv : smoothFieldSubmodule ≃ₗ[ℝ] arithmeticSubmodule where
  toFun a := arithmeticHomeomorph a
  invFun b := arithmeticHomeomorph.symm b
  left_inv a := arithmeticHomeomorph.left_inv a
  right_inv b := arithmeticHomeomorph.right_inv b
  map_add' a b := Subtype.ext (arithmeticFourierLinear.map_add a b)
  map_smul' r a := Subtype.ext (arithmeticFourierLinear.map_smul r a)

/-- A continuous real-linear equivalence with continuous inverse, for the
independently defined all-orders Sobolev topologies. -/
def arithmeticFourierFrechetEquiv : smoothFieldSubmodule ≃L[ℝ] arithmeticSubmodule where
  toLinearEquiv := constrainedArithmeticLinearEquiv
  continuous_toFun := arithmeticHomeomorph.continuous_toFun
  continuous_invFun := arithmeticHomeomorph.continuous_invFun

@[simp] theorem arithmeticFourierFrechetEquiv_apply (u : smoothFieldSubmodule)
    (g : PrimeIndex) (i : Fin 3) :
    (arithmeticFourierFrechetEquiv u).val g i = datumFourierCoeff u.val (valuation g) i :=
  arithmeticHomeomorph_apply u g i

theorem arithmeticFourierFrechetEquiv_symm_apply (b : arithmeticSubmodule)
    (x : Vec) (i : Fin 3) :
    (arithmeticFourierFrechetEquiv.symm b).val x i =
      (∑' g : PrimeIndex, fourierCharacter (valuation g) x * b.val g i).re :=
  arithmeticHomeomorph_symm_apply_arithmetic b x i

end
end Emperor
