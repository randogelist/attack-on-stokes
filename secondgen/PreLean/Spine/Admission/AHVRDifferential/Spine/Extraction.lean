import PreLean.Spine.Admission.AHVRDifferential.Spine.Adapter
import PreLean.Spine.Admission.AHVRDifferential.Spine.Concentration
import PreLean.Spine.Admission.AHVRDifferential.Spine.Dominance
import Mathlib.Topology.Algebra.Monoid

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.AHVRDifferential

open Filter
open scoped Topology

/-- The arithmetic probe has a limit even before averaging over the primes. -/
theorem reading_limit (P : Poly) (a : Index) (ha : IsLead P.vars a) :
    Tendsto (reading P a) atTop (𝓝 (gradient P a)) := by
  have he : (∑ i ∈ P.vars, gradient P i * (if i = a then (1 : ℂ) else 0)) =
      gradient P a := by
    simp [mul_ite, ha.1]
  rw [← he]
  unfold reading
  refine tendsto_finsetSum
    (f := fun (i : Index) (n : ℕ) => gradient P i * (scale a (n : ℝ) * atom i (n : ℝ)))
    (a := fun i => gradient P i * (if i = a then (1 : ℂ) else 0)) P.vars ?_
  intro i hi
  exact ((scale_atom_limit a i (ha.2 i hi)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).const_mul (gradient P i)

private theorem cancel_scale (a : Index) (n : ℕ) :
    (mass a n : ℂ) * scale a (n : ℝ) =
      (ArithmeticFunction.vonMangoldt n : ℂ) * (-1 : ℂ) ^ a.2 := by
  by_cases hw : ArithmeticFunction.vonMangoldt n = 0
  · simp [mass, hw]
  have h1 : 1 < n := (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hw).one_lt
  have hx : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hl : (logArg n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (Nat.one_lt_cast.mpr h1)).ne'
  have hr : (logArg n : ℂ) / (-(logArg n : ℂ)) = -1 := by
    apply (div_eq_iff (neg_ne_zero.mpr hl)).mpr
    rw [neg_mul_neg, one_mul]
  rw [ofReal_mass a n, scale, Complex.ofReal_natCast]
  change ((ArithmeticFunction.vonMangoldt n : ℂ) * (logArg n : ℂ) ^ a.2 /
      (n : ℂ) ^ exponent a) * ((n : ℂ) ^ exponent a / (-(logArg n : ℂ)) ^ a.2) = _
  rw [div_mul_div_comm, mul_comm ((n : ℂ) ^ exponent a) ((-(logArg n : ℂ)) ^ a.2),
    mul_div_mul_right _ _ (pow_ne_zero (exponent a) hx), mul_div_assoc, ← div_pow, hr]

private theorem atom_mass (i : Index) (n : ℕ) :
    (ArithmeticFunction.vonMangoldt n : ℂ) * atom i (n : ℝ) =
      (-1 : ℂ) ^ i.2 * (mass i n : ℂ) := by
  rw [ofReal_mass i n, atom, Complex.ofReal_natCast,
    neg_eq_neg_one_mul (Real.log (n : ℝ) : ℂ), mul_pow]
  simp only [logArg, div_eq_mul_inv]
  ac_rfl

private theorem reweight (a i : Index) (N n : ℕ) (g : ℂ) :
    ((mass a n * logArg n ^ N : ℝ) : ℂ) * (g * (scale a (n : ℝ) * atom i (n : ℝ))) =
      (g * (-1 : ℂ) ^ (a.2 + i.2)) * ((mass i n * logArg n ^ N : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul (mass a n) (logArg n ^ N),
    Complex.ofReal_mul (mass i n) (logArg n ^ N), pow_add (-1 : ℂ) a.2 i.2]
  calc
    _ = g * ((mass a n : ℂ) * scale a (n : ℝ)) * atom i (n : ℝ) *
        ((logArg n ^ N : ℝ) : ℂ) := by ac_rfl
    _ = g * (-1 : ℂ) ^ a.2 * ((ArithmeticFunction.vonMangoldt n : ℂ) *
        atom i (n : ℝ)) * ((logArg n ^ N : ℝ) : ℂ) := by
      rw [cancel_scale a n]
      ac_rfl
    _ = _ := by
      rw [atom_mass i n]
      ac_rfl

/-- The full numerator equals a sum against the same positive mass as the denominator. -/
theorem numerator_hasSum (P : Poly) (a : Index) (N : ℕ) :
    HasSum (fun n : ℕ => ((mass a n * logArg n ^ N : ℝ) : ℂ) * reading P a n)
      (numerator P a N) := by
  simp only [reading, Finset.mul_sum, reweight, numerator]
  apply hasSum_sum
  intro i _
  exact (moment_hasSum i N).mul_left (gradient P i * (-1 : ℂ) ^ (a.2 + i.2))

theorem denominator_ne_zero (a : Index) (N : ℕ) : denominator a N ≠ 0 := by
  obtain ⟨n, hn, hm⟩ := mass_large a 0
  rw [denominator, moment_eq_tsum a N]
  apply Complex.ofReal_ne_zero.mpr
  exact ne_of_gt ((mul_pos hm (pow_pos hn N)).trans_le
    ((mass_summable a N).le_tsum n (fun j _ =>
      mul_nonneg (mass_nonneg a j) (pow_nonneg (logArg_nonneg j) N))))

/-- High logarithmic orders extract the leading evaluated partial.
There is no polynomial-relation hypothesis and no scalar PNT hypothesis here. -/
theorem moment_ratio_limit (P : Poly) (a : Index) (ha : IsLead P.vars a) :
    Tendsto (ratio P a) atTop (𝓝 (gradient P a)) := by
  have h := ratio_limit (mass a) logArg (reading P a) (gradient P a)
    (mass_nonneg a) logArg_nonneg (mass_large a) (mass_summable a)
    (fun N => (numerator_hasSum P a N).summable) (reading_limit P a ha)
  refine h.congr' (Eventually.of_forall fun N => ?_)
  rw [(numerator_hasSum P a N).tsum_eq, ratio, denominator, moment_eq_tsum a N]

end Secondgen.Admission.AHVRDifferential
end
