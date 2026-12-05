import LanglandsAssembly.GrandRHArithmeticSkeleton

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace GrandRHHVRCayleyKernelBridge

/-!
# Exact HVR / prime-Cayley pair geometry

For the project's fixed map

  primeCayley(w) = 3 + 5 w / (1 - w),

write s = 1/2 + t.  The inverse Cayley coordinate of the functional-equation
pair t and -t is reciprocal, and its half-trace depends only on z = t^2:

  x = (z + 25/4) / (z - 25/4).

The HVR zero-node normalization has the structural form

  z = -1 / (kappa * q).

Hence, after setting u = (25/4) * kappa * q,

  x = (1 - u) / (1 + u).

The HVR contraction kernel 4u/(1+u)^2 is therefore exactly 1 - x^2.
These are algebraic identities only; no RH, Grand-RH, positivity, or
cross-family existence statement is assumed.
-/

def pairScale : ℂ := (25 : ℂ) / 4

def centeredCayleyPairAverage (t : ℂ) : ℂ :=
  ((((t - (5 : ℂ) / 2) / (t + (5 : ℂ) / 2)) +
    ((t + (5 : ℂ) / 2) / (t - (5 : ℂ) / 2))) / 2)

def pairTraceFromSquare (z : ℂ) : ℂ :=
  (z + pairScale) / (z - pairScale)

def hvrMobiusTrace (u : ℂ) : ℂ :=
  (1 - u) / (1 + u)

def hvrKernelShape (u : ℂ) : ℂ :=
  4 * u / (1 + u) ^ 2

/-- The reciprocal functional-equation Cayley pair depends only on t^2. -/
theorem centeredCayleyPairAverage_eq_pairTraceFromSquare
    (t : ℂ)
    (hp : t + (5 : ℂ) / 2 ≠ 0)
    (hm : t - (5 : ℂ) / 2 ≠ 0) :
    centeredCayleyPairAverage t = pairTraceFromSquare (t ^ 2) := by
  have hs :
      t ^ 2 - pairScale ≠ 0 := by
    have hfactor :
        t ^ 2 - pairScale =
          (t - (5 : ℂ) / 2) * (t + (5 : ℂ) / 2) := by
      unfold pairScale
      ring
    rw [hfactor]
    exact mul_ne_zero hm hp
  unfold centeredCayleyPairAverage pairTraceFromSquare pairScale
  field_simp [hp, hm, hs]
  <;> ring

/-- Substituting z = -lambda/u converts the squared-zero trace to the HVR
Mobius trace. -/
theorem pairTraceFromSquare_neg_scale_div
    (u : ℂ)
    (hu : u ≠ 0)
    (h1 : 1 + u ≠ 0) :
    pairTraceFromSquare (-(pairScale / u)) = hvrMobiusTrace u := by
  have hscale : pairScale ≠ 0 := by
    unfold pairScale
    norm_num
  have hfirst : -(pairScale / u) ≠ 0 := by
    exact neg_ne_zero.mpr (div_ne_zero hscale hu)
  have hden_eq :
      -(pairScale / u) - pairScale =
        (-(pairScale / u)) * (1 + u) := by
    field_simp [hu]
    <;> ring
  have hden : -(pairScale / u) - pairScale ≠ 0 := by
    rw [hden_eq]
    exact mul_ne_zero hfirst h1
  unfold pairTraceFromSquare hvrMobiusTrace
  field_simp [hu, h1, hden]
  <;> ring

/-- Direct composition: a squared zero satisfying z = -lambda/u has exactly the
HVR Mobius half-trace in the prime-Cayley reciprocal pair. -/
theorem centeredCayleyPairAverage_eq_hvrMobiusTrace
    (t u : ℂ)
    (hp : t + (5 : ℂ) / 2 ≠ 0)
    (hm : t - (5 : ℂ) / 2 ≠ 0)
    (hu : u ≠ 0)
    (h1 : 1 + u ≠ 0)
    (hsquare : t ^ 2 = -(pairScale / u)) :
    centeredCayleyPairAverage t = hvrMobiusTrace u := by
  rw [centeredCayleyPairAverage_eq_pairTraceFromSquare t hp hm, hsquare,
    pairTraceFromSquare_neg_scale_div u hu h1]

/-- The HVR contraction kernel is the squared defect of the Cayley pair
half-trace. -/
theorem hvrKernelShape_eq_one_sub_trace_sq
    (u : ℂ) (h1 : 1 + u ≠ 0) :
    hvrKernelShape u = 1 - hvrMobiusTrace u ^ 2 := by
  unfold hvrKernelShape hvrMobiusTrace
  field_simp [h1]
  <;> ring

/-- Real positive HVR nodes map to the real interval [-1,1]. -/
theorem real_hvrMobiusTrace_mem_Icc
    (u : ℝ) (hu : 0 ≤ u) :
    (1 - u) / (1 + u) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hden : 0 < 1 + u := by linarith
  constructor
  · apply (le_div_iff₀ hden).2
    linarith
  · apply (div_le_iff₀ hden).2
    linarith

/-- On a nonnegative real HVR node, the kernel lies in [0,1]. -/
theorem real_hvrKernel_mem_Icc
    (u : ℝ) (hu : 0 ≤ u) :
    4 * u / (1 + u) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have hden : 0 < (1 + u) ^ 2 := by positivity
  constructor
  · exact div_nonneg (mul_nonneg (by norm_num) hu) hden.le
  · apply (div_le_iff₀ hden).2
    nlinarith [sq_nonneg (1 - u)]

end GrandRHHVRCayleyKernelBridge
end LanglandsAssembly
