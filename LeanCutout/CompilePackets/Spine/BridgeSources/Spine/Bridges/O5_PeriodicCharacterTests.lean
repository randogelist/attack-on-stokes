import Spine.Bridges.O5_PeriodicGradientSynthesis
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # O5 native periodic character tests

The exact native periodic translation is used throughout. The lift
of each character through any physical point is a smooth exponential
of a real-linear phase, with the original 2*pi multiplier. In
particular real/imaginary character tests multiplied by a coordinate
basis vector are admissible native tests.

The full forward native weak-gradient pairing and the arbitrary
smooth-test periodic integration-by-parts adapter remain to be
assembled. This is source preparation, not a native build receipt.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace BigOperators ContDiff
open D3_QFB.EnergyPath WeakQFDimensional

noncomputable section

private def periodicPhase (d : ℕ) (k : TorusMode d)
    (r : Fin d → ℝ) (y : Vec d) : ℂ :=
  ∑ i : Fin d, (2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ)) *
    ((r i + y i : ℝ) : ℂ)

theorem periodic_point_lift (d : ℕ) (x : UnitAddTorus (Fin d)) :
    ∃ r : Fin d → ℝ, ∀ i, (r i : AddCircle (1:ℝ)) = x i := by
  classical
  have H (i : Fin d) : ∃ r : ℝ, (r : AddCircle (1:ℝ)) = x i := by
    exact Quotient.exists_rep (x i)
  choose r hr using H
  exact ⟨r,hr⟩

/-- Exact character in the Euclidean lift of the native physical
torus. Its period and normalization are not changed. -/
theorem periodicCharacter_lift (d : ℕ) (k : TorusMode d)
    (x : UnitAddTorus (Fin d)) (r : Fin d → ℝ)
    (hr : ∀ i, (r i : AddCircle (1:ℝ)) = x i) (y : Vec d) :
    UnitAddTorus.mFourier k ((periodic d).translate x y) =
      Complex.exp (periodicPhase d k r y) := by
  rw [periodicPhase,Complex.exp_sum]
  change (∏ i : Fin d, AddCircle.fourier (k i)
      (x i + (y i : AddCircle (1:ℝ)))) = _
  apply Finset.prod_congr rfl
  intro i _
  rw [← hr i,← AddCircle.coe_add,AddCircle.fourier_coe_apply]
  simp

/-- Smoothness is established through the actual native lift at
every physical point, exactly the test predicate's requirement. -/
theorem periodicCharacter_native_test (d : ℕ) (k : TorusMode d) :
    test (periodic d) (UnitAddTorus.mFourier k : UnitAddTorus (Fin d) → ℂ) := by
  refine ⟨?_,?_⟩
  · exact isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _)
  · intro x
    obtain ⟨r,hr⟩ := periodic_point_lift d x
    have h : (fun y : Vec d => UnitAddTorus.mFourier k ((periodic d).translate x y)) =
        fun y => Complex.exp (periodicPhase d k r y) :=
      funext (periodicCharacter_lift d k x r hr)
    rw [h]
    have hc (i : Fin d) : ContDiff ℝ ∞ (fun y : Vec d => ((r i+y i:ℝ):ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        (contDiff_const.add (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ).contDiff)
    have hp : ContDiff ℝ ∞ (periodicPhase d k r) := by
      unfold periodicPhase
      exact contDiff_sum fun i _ => contDiff_const.mul (hc i)
    exact Complex.contDiff_exp.comp hp

private theorem periodicPhase_line (d : ℕ) (k : TorusMode d)
    (r : Fin d → ℝ) (j : Fin d) (s : ℝ) :
    periodicPhase d k r (s • EuclideanSpace.single j 1) =
      periodicPhase d k r 0 + (s:ℂ)*derivativeSymbol d j (latticeVector d k) := by
  classical
  unfold periodicPhase
  have he (i : Fin d) :
      (2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ)) *
          ((r i + (s • EuclideanSpace.single j (1:ℝ)) i : ℝ) : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ)) * (r i : ℂ) +
        (2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ)) *
          (((s • EuclideanSpace.single j (1:ℝ)) i : ℝ) : ℂ) := by
    push_cast
    ring
  simp_rw [he,Finset.sum_add_distrib]
  simp only [PiLp.zero_apply,add_zero]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp [PiLp.smul_apply,EuclideanSpace.single_apply,derivativeSymbol,latticeVector]
    <;> ring
  · intro i _ hi
    simp [PiLp.smul_apply,EuclideanSpace.single_apply,hi]
  · simp

/-- The actual native dx of a periodic character is the Fourier
symbol times that character, with the positive sign for mFourier k. -/
theorem periodicCharacter_dx (d : ℕ) (k : TorusMode d)
    (j : Fin d) (x : UnitAddTorus (Fin d)) :
    dx (periodic d) (UnitAddTorus.mFourier k : UnitAddTorus (Fin d) → ℂ) j x =
      derivativeSymbol d j (latticeVector d k) * UnitAddTorus.mFourier k x := by
  obtain ⟨r,hr⟩ := periodic_point_lift d x
  let B := periodicPhase d k r 0
  let c := derivativeSymbol d j (latticeVector d k)
  have he : (fun s : ℝ => UnitAddTorus.mFourier k
      ((periodic d).translate x (s • EuclideanSpace.single j 1))) =
      fun s => Complex.exp (B+(s:ℂ)*c) := by
    funext s
    rw [periodicCharacter_lift d k x r hr,periodicPhase_line]
    rfl
  have hc : HasDerivAt (fun z : ℂ => Complex.exp (B+z*c))
      (Complex.exp B*c) (0:ℂ) := by
    have H := (Complex.hasDerivAt_exp (B+(0:ℂ)*c)).comp (0:ℂ)
      (((hasDerivAt_id (0:ℂ)).mul_const c).const_add B)
    simpa [Function.comp_def] using H
  have h0 := periodicCharacter_lift d k x r hr 0
  have htrans : (periodic d).translate x 0 = x := by
    funext i
    simp [periodic]
  rw [htrans] at h0
  unfold dx
  rw [he]
  have H := hc.comp_ofReal
  change HasDerivAt (fun s : ℝ => Complex.exp (B+(s:ℂ)*c))
    (Complex.exp B*c) 0 at H
  rw [H.deriv,h0]
  exact mul_comm _ _

#check @periodicCharacter_lift
#check @periodicCharacter_native_test
#check @periodicCharacter_dx

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
