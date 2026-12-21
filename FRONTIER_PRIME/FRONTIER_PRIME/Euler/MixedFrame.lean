import FRONTIER_PRIME.Euler.MixedScaling
import FRONTIER_PRIME.Euler.MixedMetric
import FRONTIER_PRIME.Euler.MixedIdealBasis
import FRONTIER_PRIME.Euler.FrameGeometry

/-! A class frame with the Euclidean length prescribed by the log cylinder. -/
namespace FrontierPrime.Expanded
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding TheEndOfRH
open NumberField.Units.dirichletUnitTheorem
open scoped Classical
attribute [local instance] kFieldNumberField
set_option autoImplicit false
noncomputable section

namespace IdealOrbit

variable (K : Type) [Field K] [NumberField K]

theorem normal_square (u : PlaceVector K) (c : ℝ) {a : K} (ha : a ≠ 0) :
    ‖flatten K (scaleMixed K u c (mixedEmbedding K a))‖^2 =
      minkowskiSquare (u + normalizedLogs a c) := by
  rw [flatten_norm_sq]
  simp_rw [realScale_square K u c ha, complexScale_square K u c ha]
  unfold minkowskiSquare
  rw [Finset.mul_sum]
  exact congrArg₂ (· + ·)
    (Equiv.sum_comp (Fintype.equivFin (RealPlaceIndex K))
      (fun i => Real.exp (2 * (u + normalizedLogs a c).1 i)))
    (Equiv.sum_comp (Fintype.equivFin (ComplexPlaceIndex K))
      (fun i => 2 * Real.exp (2 * (u + normalizedLogs a c).2 i)))

def classScale (δ : ℝ) (C : ClassGroup (𝓞 K)) : ℝ :=
  Real.exp (δ / 2) * Ideal.absNorm (inverseClassRep K C).val

def normalizedFrame (δ : ℝ) : ClassFrames K := fun C y =>
  ((idealEmbedding K C).trans
    (scaleMixed K (archChart K (0,y)) (classScale K δ C))).trans (flatten K)

theorem normalizedFrame_lengths (δ : ℝ) : baseLengths K δ (normalizedFrame K δ) := by
  intro y C n
  have hn : ((pointAt K C n).val : K) ≠ 0 :=
    (Subalgebra.coe_eq_zero _).not.mpr (pointAt_nonzero K C n)
  rw [normalizedFrame, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply,
    idealEmbedding_pointAt]
  exact (normal_square K (archChart K (0,y)) (classScale K δ C) hn).symm

end IdealOrbit

open IdealOrbit

theorem E09_of_paired_minkowski {m n : ℕ}
    (h : pairedFrames (KField m n) (normalizedFrame (KField m n) (logDiscK m n)))
    (F : DedekindContinuation (KField m n)) : E09_HadamardProduct F :=
  E09_of_geometry ⟨_, normalizedFrame_lengths _ _, h⟩ F

end
end FrontierPrime.Expanded
