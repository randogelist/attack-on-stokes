import RamanujansPackage.Spine.AX02_RS_QuadraticReadout

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace RamanujansPackage

/-- For X >= 2, this is X^(1/2 + 1/sqrt(log X)). -/
def cutoffScale (X : ℕ) : ℝ :=
  Real.sqrt (X : ℝ) * Real.exp (Real.sqrt (Real.log (X : ℝ)))

def normalizedCoeff (D : RSData) (X : ℕ) : ℝ :=
  D.coeff X / cutoffScale X

def jumpMode (X : ℕ) (t : ℝ) : ℝ :=
  Real.cos (t * Real.log (X : ℝ))

/-- Literal remainder after subtracting the new coefficient at X. A future
WA proof estimates this defined function from the change of abscissa,
absolute Euler convergence, and completion/pole corrections. -/
def jumpResidual (D : RSData) (X : ℕ) (t : ℝ) : ℝ :=
  rsResponse D X t - rsResponse D (X - 1) t +
    normalizedCoeff D X * jumpMode X t

theorem AX_CUTOFF_JUMP_IDENTITY (D : RSData) (X : ℕ) (t : ℝ) :
    rsResponse D X t - rsResponse D (X - 1) t =
      -(normalizedCoeff D X * jumpMode X t) + jumpResidual D X t := by
  unfold jumpResidual
  ring

/-- Explicit analytic inputs for the L1 triangle argument. These do not
contain either a bound on normalizedCoeff or a Ramanujan premise. -/
structure JumpIntegrability (D : RSData) (I : SafeInterval D) (X : ℕ) : Prop where
  current : Integrable (fun t => |rsResponse D X t|)
    (volume.restrict (Set.Icc I.left I.right))
  previous : Integrable (fun t => |rsResponse D (X - 1) t|)
    (volume.restrict (Set.Icc I.left I.right))
  mode : Integrable (fun t => |jumpMode X t|)
    (volume.restrict (Set.Icc I.left I.right))
  residual : Integrable (fun t => |jumpResidual D X t|)
    (volume.restrict (Set.Icc I.left I.right))

structure JumpAnalysis (D : RSData) (I : SafeInterval D) : Prop where
  integrable : ∀ X : ℕ, 3 ≤ X → JumpIntegrability D I X
  modeLower : ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 3 ≤ X →
    c ≤ intervalL1 I (jumpMode X)
  residualBound : ∃ E : ℝ, 0 ≤ E ∧ ∀ X : ℕ, 3 ≤ X →
    intervalL1 I (jumpResidual D X) ≤ E

theorem AX_JUMP_L1_TRIANGLE (D : RSData) (I : SafeInterval D)
    (X : ℕ) (h : JumpIntegrability D I X) :
    |normalizedCoeff D X| * intervalL1 I (jumpMode X) ≤
      intervalL1 I (rsResponse D X) +
      intervalL1 I (rsResponse D (X - 1)) +
      intervalL1 I (jumpResidual D X) := by
  have hpoint : ∀ t : ℝ,
      |normalizedCoeff D X| * |jumpMode X t| ≤
        |rsResponse D X t| + |rsResponse D (X - 1) t| +
          |jumpResidual D X t| := by
    intro t
    rw [← abs_mul]
    have he : normalizedCoeff D X * jumpMode X t =
        jumpResidual D X t -
          (rsResponse D X t - rsResponse D (X - 1) t) := by
      unfold jumpResidual
      ring
    rw [he]
    have ha := norm_sub_le (jumpResidual D X t)
      (rsResponse D X t - rsResponse D (X - 1) t)
    have hb := norm_sub_le (rsResponse D X t) (rsResponse D (X - 1) t)
    simp only [Real.norm_eq_abs] at ha hb
    linarith
  have hi := integral_mono_ae
    (h.mode.const_mul |normalizedCoeff D X|)
    ((h.current.add h.previous).add h.residual)
    (Filter.Eventually.of_forall hpoint)
  rw [integral_const_mul,
    integral_add (h.current.add h.previous) h.residual,
    integral_add h.current h.previous] at hi
  exact hi

def RSCoefficientBound (D : RSData) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 3 ≤ X → |normalizedCoeff D X| ≤ C

theorem RS_COEFFICIENT_BOUND_OF_LOCAL_L1
    (D : RSData) (I : SafeInterval D)
    (A : JumpAnalysis D I) (h : RSLocalL1At D I) :
    RSCoefficientBound D := by
  obtain ⟨B, hB, hlocal⟩ := h
  obtain ⟨c, hc, hmode⟩ := A.modeLower
  obtain ⟨E, hE, herr⟩ := A.residualBound
  refine ⟨(2 * B + E) / c, div_nonneg (by positivity) hc.le, ?_⟩
  intro X hX
  apply (le_div_iff₀ hc).2
  have hx : 2 ≤ X := by omega
  have hp : 2 ≤ X - 1 := by omega
  have h1 := mul_le_mul_of_nonneg_left (hmode X hX)
    (abs_nonneg (normalizedCoeff D X))
  have h2 := AX_JUMP_L1_TRIANGLE D I X (A.integrable X hX)
  have h3 := hlocal X hx
  have h4 := hlocal (X - 1) hp
  have h5 := herr X hX
  linarith

end RamanujansPackage
