import SCHANUEL.MO438294Native

/-!
Native real-observable reduction, without Schanuel or its external proof.
An exact logarithmic derivative is controlled by one real cosine trace.
This is a new receiver, not a proof of the remaining numerical nonvanishing.
-/
noncomputable section
namespace MO438294Native

open KaehlerDifferential

abbrev PiDiff := KaehlerDifferential PiBase ℂ

def traceValue (d : ℕ) : ℂ := value d + (value d)⁻¹

theorem traceValue_eq_real (d : ℕ) :
    traceValue d = 2 * (Real.cos (Real.pi * Real.sqrt d) : ℂ) := by
  rw [Complex.ofReal_cos, Complex.two_cos]
  unfold traceValue value phase
  rw [← Complex.exp_neg]
  push_cast
  ring_nf

theorem trace_differential (d : ℕ) :
    D PiBase ℂ (traceValue d) =
      (1 - (value d)⁻¹ ^ 2) • D PiBase ℂ (value d) := by
  rw [traceValue, map_add, Derivation.leibniz_inv, sub_smul, one_smul]
  simp [neg_smul, sub_eq_add_neg]

/-- Degenerate trace multiplicity cannot conceal a nonzero derivative:
if the trace factor vanishes, the exponential is already algebraic. -/
theorem trace_factor_zero_differential_zero (d : ℕ)
    (h : 1 - (value d)⁻¹ ^ 2 = 0) : D PiBase ℂ (value d) = 0 := by
  have he : (value d)⁻¹ ^ 2 = 1 := (sub_eq_zero.mp h).symm
  have ha : IsAlgebraic PiBase (value d)⁻¹ :=
    IsAlgebraic.of_pow (n := 2) (by decide)
      (by rw [he]; exact isAlgebraic_one)
  have hw : IsAlgebraic PiBase (value d) := by simpa using ha.inv
  exact derivation_kills_algebraic (D PiBase ℂ) hw

theorem trace_differential_ne_zero_iff (d : ℕ) :
    D PiBase ℂ (traceValue d) ≠ 0 ↔ relativeDiscrepancy d ≠ 0 := by
  rw [trace_differential, relative_discrepancy_ne_zero_iff]
  constructor
  · intro hn hz
    exact hn (by rw [hz, smul_zero])
  · intro hn
    have hc : 1 - (value d)⁻¹ ^ 2 ≠ 0 := fun h =>
      hn (trace_factor_zero_differential_zero d h)
    exact smul_ne_zero hc hn

theorem real_cosine_native_receiver (d : ℕ)
    (h : D PiBase ℂ (traceValue d) ≠ 0) :
    AlgebraicIndependent ℚ
      ![(Real.pi : ℂ), Complex.exp ((Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ))] :=
  MO_438294_from_relative_discrepancy d ((trace_differential_ne_zero_iff d).mp h)

/-- Integer winding transfer: normalized log derivatives of all nonzero
powers agree up to the exact integer factor. -/
theorem power_log_differential (d : ℕ) (n : ℕ) (hn : 0 < n) :
    ((value d) ^ n)⁻¹ • D PiBase ℂ ((value d) ^ n) =
      (n : ℂ) • ((value d)⁻¹ • D PiBase ℂ (value d)) := by
  have hw : value d ≠ 0 := Complex.exp_ne_zero _
  rw [Derivation.leibniz_pow]
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  simp only [smul_smul]
  have hpow : value d ^ n = value d ^ (n - 1) * value d := by
    conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
  rw [hpow, mul_inv_rev₀]
  congr 1
  field_simp [hw, pow_ne_zero _ hw] <;> ring

#print axioms traceValue_eq_real
#print axioms trace_differential
#print axioms trace_differential_ne_zero_iff
#print axioms real_cosine_native_receiver
#print axioms power_log_differential
end MO438294Native
