import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.OrbitFunctionalCore_uncompiled
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
noncomputable section

open MeasureTheory intervalIntegral

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Normalized character average on a symmetric interval [-R,R].
-/
theorem symmetricCharacterAverage
    (ω R : ℝ) (hR : 0 < R) :
    (⨍ u in (-R)..R,
      Complex.exp (Complex.I * (ω * u)))
      =
    (Real.sinc (R * ω) : ℂ) := by
  rw [interval_average_eq]
  have hlen : R - (-R) = 2 * R := by ring
  rw [hlen]
  by_cases hω : ω = 0
  · subst ω
    simp [hR.ne']
  · have hscale :=
      intervalIntegral.mul_integral_comp_mul_left
        (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I))
        ω (a := -R) (b := R)
    have hsinc := integral_exp_mul_I_eq_sinc (R * ω)
    have hbounds :
        ω * (-R) = -(R * ω) ∧
        ω * R = R * ω := by
      constructor <;> ring
    rw [hbounds.1, hbounds.2, hsinc] at hscale
    have hωc : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
    have hintegral :
        (∫ u in (-R)..R,
          Complex.exp (((ω * u : ℝ) : ℂ) * Complex.I))
        =
        (2 * R * Real.sinc (R * ω) : ℝ) := by
      apply (mul_left_cancel₀ hωc)
      calc
        (ω : ℂ) *
            (∫ u in (-R)..R,
              Complex.exp (((ω * u : ℝ) : ℂ) * Complex.I))
          = (2 * R * ω * Real.sinc (R * ω) : ℝ) := by
              simpa [mul_assoc, mul_left_comm, mul_comm] using hscale
        _ = (ω : ℂ) * (2 * R * Real.sinc (R * ω) : ℝ) := by
              push_cast
              ring
    have hfun :
        (fun u : ℝ => Complex.exp (Complex.I * (ω * u))) =
        (fun u : ℝ =>
          Complex.exp (((ω * u : ℝ) : ℂ) * Complex.I)) := by
      funext u
      congr 1
      push_cast
      ring
    rw [hfun, hintegral]
    field_simp [hR.ne']
    ring

/--
Generic normalized character kernel on [left,right].
-/
theorem orbitCharacterAverage_eq
    (P : FinitePhasePacket) (m : FourierMode P)
    {left right : ℝ} (h : left < right) :
    orbitCharacterAverage P m left right =
      Complex.exp
          (Complex.I *
            (((P.modeFrequency m) * ((left + right) / 2) : ℝ) : ℂ)) *
        (Real.sinc
          (((right - left) / 2) * P.modeFrequency m) : ℂ) := by
  let c := (left + right) / 2
  let R := (right - left) / 2
  have hR : 0 < R := by
    dsimp [R]
    linarith
  unfold orbitCharacterAverage
  have hshift :=
    intervalIntegral.integral_comp_add_right
      (fun t : ℝ =>
        Complex.exp
          (Complex.I *
            (((P.modeFrequency m) * t : ℝ) : ℂ)))
      c (a := -R) (b := R)
  have hleft : -R + c = left := by
    dsimp [R, c]
    ring
  have hright : R + c = right := by
    dsimp [R, c]
    ring
  rw [hleft, hright] at hshift
  rw [interval_average_eq, ← hshift]
  have hfactor :
      (fun u : ℝ =>
        Complex.exp
          (Complex.I *
            (((P.modeFrequency m) * (u + c) : ℝ) : ℂ))) =
      (fun u : ℝ =>
        Complex.exp
            (Complex.I *
              (((P.modeFrequency m) * c : ℝ) : ℂ)) *
          Complex.exp
            (Complex.I *
              (((P.modeFrequency m) * u : ℝ) : ℂ))) := by
    funext u
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfactor, intervalIntegral.integral_const_mul,
    ← interval_average_eq]
  rw [symmetricCharacterAverage (P.modeFrequency m) R hR]
  rfl

/-- Exact integer relations have character kernel one on every block. -/
theorem orbitCharacterAverage_eq_one_of_relation
    (P : FinitePhasePacket) (m : FourierMode P)
    {left right : ℝ} (h : left < right)
    (hm : P.modeFrequency m = 0) :
    orbitCharacterAverage P m left right = 1 := by
  rw [orbitCharacterAverage_eq P m h, hm]
  simp

/--
The generic discrepancy expansion. Every nonzero torus mode contributes its
actual block kernel, while genuine zero modes cancel against the full-torus
reference.
-/
theorem FiniteOrbitTest.discrepancy_eq_sum
    (F : FiniteOrbitTest) {left right : ℝ} (h : left < right) :
    F.discrepancy left right =
      ∑ j : Fin F.termCount,
        F.coefficient j *
          (orbitCharacterAverage F.packet (F.mode j) left right -
            if (F.mode j).IsZero then 1 else 0) := by
  unfold FiniteOrbitTest.discrepancy FiniteOrbitTest.blockAverage
    FiniteOrbitTest.torusAverage
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hz : (F.mode j).IsZero <;> simp [hz]
  ring

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
