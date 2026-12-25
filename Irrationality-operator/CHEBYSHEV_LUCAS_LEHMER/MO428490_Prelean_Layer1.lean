import IrrationalityOperator.CHEBYSHEV_LUCAS_LEHMER.MO428490_Prelean

/-!
MO-428490 pre-Lean Layer 1.
Static source candidate only. Not compiled by Leaner-04.
This layer adds the second-kind Lucas recurrence, trace addition,
and iteration-to-power bridge on top of the Layer 0 polynomial bridge.
-/

namespace OMA.MO428490_Prelean

/-- Lucas sequence U(P=c,Q=1), with U₀=0 and U₁=1. -/
def lucasU : ℕ → ℤ → ℤ
  | 0, _ => 0
  | 1, _ => 1
  | n + 2, c => c * lucasU (n + 1) c - lucasU n c

@[simp] theorem lucasU_zero (c : ℤ) : lucasU 0 c = 0 := rfl
@[simp] theorem lucasU_one (c : ℤ) : lucasU 1 c = 1 := rfl

theorem lucasU_step (n : ℕ) (c : ℤ) :
    lucasU (n + 2) c = c * lucasU (n + 1) c - lucasU n c := rfl

/-- Native Chebyshev C product identity, evaluated at c. -/
theorem V_trace_add (m n : ℕ) (c : ℤ) :
    OMA.S_mo_428490.V (m+n) c + OMA.S_mo_428490.V (m-n) c =
      OMA.S_mo_428490.V m c * OMA.S_mo_428490.V n c := by
  have h := congrArg (fun P : Polynomial ℤ => P.eval c)
    (Polynomial.Chebyshev.C_mul_C ℤ (m : ℤ) (n : ℤ))
  simpa [Polynomial.eval_add, Polynomial.eval_mul,
    V_eq_C_eval, Int.natCast_sub] using h

/-- Iterating the public S recurrence from V(b,c) computes V(b^(i+1),c). -/
theorem iteration_trace (a s0 c : ℤ) (i : ℕ)
    (hseed : s0 = OMA.S_mo_428490.V a.natAbs c) :
    OMA.S_mo_428490.S a s0 i =
      OMA.S_mo_428490.V (a.natAbs ^ (i+1)) c := by
  induction i with
  | zero =>
      simp [OMA.S_mo_428490.S, hseed]
  | succ i ih =>
      rw [OMA.S_mo_428490.S]
      rw [ih]
      rw [V_comp]
      congr 1
      omega

end OMA.MO428490_Prelean
