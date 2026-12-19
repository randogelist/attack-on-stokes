import OZDI_FIXED_PAIR_RECOVERY.Spine.Transport
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Transport of polynomial Taylor coefficients

Evaluation is analytic at every point. At zero its iterated derivatives
are the factorial multiples of the corresponding algebraic coefficients.
The transport therefore only acts on finitely many coefficients.
-/

namespace OZDI.FixedPair

theorem analytic_poly (P : Polynomial ℂ) (z : ℂ) :
    AnalyticAt ℂ (fun x => P.eval x) z :=
  AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P z (Set.mem_univ _)

private theorem iter_poly_eval (P : Polynomial ℂ) (n : ℕ) :
    iteratedDeriv n (fun z => P.eval z) =
      fun z => (Polynomial.derivative^[n] P).eval z := by
  induction n with
  | zero => simp only [iteratedDeriv_zero, Function.iterate_zero_apply]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext z
    exact (Polynomial.derivative^[n] P).deriv

theorem iter_poly (P : Polynomial ℂ) (n : ℕ) :
    iteratedDeriv n (fun z => P.eval z) (0 : ℂ) =
      (n.factorial : ℂ) * P.coeff n := by
  simp only [iter_poly_eval]
  rw [← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_iterate_derivative, Nat.zero_add, Nat.descFactorial_self,
    nsmul_eq_mul]

theorem transport_poly (σ : ℂ ≃+* ℂ) (P : Polynomial ℂ) :
    Transports σ (fun z => P.eval z) (fun z => (P.map σ.toRingHom).eval z) := by
  refine ⟨analytic_poly P 0, analytic_poly (P.map σ.toRingHom) 0, ?_⟩
  intro n
  simp only [iter_poly, Polynomial.coeff_map]
  change σ ((n.factorial : ℂ) * P.coeff n) = (n.factorial : ℂ) * σ (P.coeff n)
  rw [map_mul, map_natCast]

theorem map_poly_ne_zero (σ : ℂ ≃+* ℂ) (P : Polynomial ℂ) (hP : P ≠ 0) :
    P.map σ.toRingHom ≠ 0 :=
  (Polynomial.map_ne_zero_iff (f := σ.toRingHom) (p := P) σ.injective).2 hP

end OZDI.FixedPair
