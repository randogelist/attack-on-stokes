import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# A4 — Dirichlet-series derivative expansion

The exact generic theorem is re-exported from the pinned Mathlib LSeries
source. The zeta specialization uses equality with the constant-one LSeries
throughout Re(s)>1.
-/

noncomputable section

namespace Secondgen.Foundations.A4

def logCoefficient (a : ℕ → ℂ) (m : ℕ) : ℕ → ℂ :=
  fun n => (LSeries.logMul^[m] a) n

structure DirichletJetSummability (a : ℕ → ℂ) (σ : ℝ) (M : ℕ) where
  weightedSummable :
    ∀ m ≤ M, Summable (fun n : ℕ =>
      ‖a n‖ * (Real.log (n : ℝ)) ^ m * (n : ℝ) ^ (-σ))

/-- Exact pinned Mathlib derivative theorem for an L-series. -/
theorem lseries_iteratedDeriv
    (a : ℕ → ℂ) (m : ℕ) {s : ℂ}
    (h : LSeries.abscissaOfAbsConv a < s.re) :
    iteratedDeriv m (LSeries a) s =
      (-1 : ℂ) ^ m * LSeries (LSeries.logMul^[m] a) s :=
  LSeries_iteratedDeriv m h

/-- Coefficient identity needed for the constant-one zeta adapter.
The proof is by induction on m using the definition of logMul. -/
def ConstantOneLogCoefficientTarget (m : ℕ) : Prop :=
  ∀ n : ℕ,
    (LSeries.logMul^[m] (fun _ : ℕ => (1 : ℂ))) n =
      (Complex.log (n : ℂ)) ^ m

/-- Iteration multiplies each coefficient by a power of its logarithm. -/
theorem logCoefficient_apply (a : ℕ → ℂ) (m n : ℕ) :
    (LSeries.logMul^[m] a) n = Complex.log (n : ℂ) ^ m * a n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    change Complex.log (n : ℂ) * (LSeries.logMul^[m] a) n = _
    rw [ih, pow_succ', mul_assoc]

theorem constantOneLogCoefficient (m : ℕ) : ConstantOneLogCoefficientTarget m := by
  intro n
  rw [logCoefficient_apply, mul_one]

/-- At each derivative order the coefficient series converges absolutely
on the same open half-plane as the original zeta series. -/
theorem zeta_log_summable (m : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ => Complex.log (n : ℂ) ^ m) s := by
  have he : (LSeries.logMul^[m] (1 : ℕ → ℂ)) =
      (fun n : ℕ => Complex.log (n : ℂ) ^ m) :=
    funext (constantOneLogCoefficient m)
  rw [← he]
  apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
  rw [LSeries.absicssaOfAbsConv_logPowMul, LSeries.abscissaOfAbsConv_one]
  exact_mod_cast hs

/-- Identify the functions on an open set before transferring the jets. -/
theorem zeta_iteratedDeriv (m : ℕ) {s : ℂ} (hs : 1 < s.re) :
    iteratedDeriv m riemannZeta s =
      (-1 : ℂ) ^ m * LSeries (fun n : ℕ => Complex.log (n : ℂ) ^ m) s := by
  have hfun : Set.EqOn (LSeries (1 : ℕ → ℂ)) riemannZeta {z : ℂ | 1 < z.re} :=
    fun _ hz => LSeries_one_eq_riemannZeta hz
  have hU : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) < s.re := by
    rw [LSeries.abscissaOfAbsConv_one]
    exact_mod_cast hs
  have hj : iteratedDeriv m (LSeries (1 : ℕ → ℂ)) s = iteratedDeriv m riemannZeta s :=
    hfun.iteratedDeriv_of_isOpen hU m hs
  have he : (LSeries.logMul^[m] (1 : ℕ → ℂ)) =
      (fun n : ℕ => Complex.log (n : ℂ) ^ m) :=
    funext (constantOneLogCoefficient m)
  rw [← hj, lseries_iteratedDeriv _ m hconv, he]

end Secondgen.Foundations.A4
