import CollatzFastShell.Spine.Endpoints
import CollatzFastShell.Spine.Recipe

/-! BX41–BX45. The two generators are independent of the certificate.
Only the power lower bounds use its finite arithmetic checks. -/
namespace CollatzFastShell
set_option autoImplicit false

theorem GENERATOR_SOUND (N : ℕ) (hN : 2 ≤ N) :
    1 ≤ (starts N).card ∧ (∀ n ∈ starts N, N ≤ 2*n ∧ n < N ∧ Safe N n) ∧
    work N + 5 ≤ 6*(starts N).card :=
  basic N hN

theorem STRICT_GENERATOR_SOUND (N : ℕ) (hN : 2 ≤ N) :
    1 ≤ (strictStarts N).card ∧
    ∀ n ∈ strictStarts N, N ≤ 2*n ∧ n < N ∧ Strict n :=
  basic_strict N hN

theorem FROM_FINITE_ROWS (c : FiniteCertificate) (N : ℕ) (hN : 2 ≤ N) :
    ShellSpec N (starts N) ∧ StrictSpec N (strictStarts N) ∧ Cumulative N :=
  ⟨bx41 c.toMassData N hN, bx45 (bx41 c.toMassData) N hN⟩

/-- All four cardinality bounds, with the single fixed table check visible. -/
theorem CONSTRUCTIVE_FAST_CONVERGENCE (check : canonical.Valid) (N : ℕ) (hN : 2 ≤ N) :
    ShellSpec N (starts N) ∧ StrictSpec N (strictStarts N) ∧ Cumulative N :=
  FROM_FINITE_ROWS (canonicalCertificate check) N hN

/-- Direct statement using ordinary iteration, natural logarithms and
    accessible decimal constants. The time t is the first arrival at 1. -/
theorem FAST_CLOCKS (N : ℕ) (hN : 2 ≤ N) (n : ℕ) (hn : n ∈ starts N) :
    N ≤ 2*n ∧ n < N ∧ 0 < n ∧ ∃ t : ℕ, Hit n t ∧
    (∀ i : ℕ, i ≤ t → walk n i < N) ∧
    (odds n t : ℝ) ≤ (158/100 : ℝ) * Real.log n ∧
    (t : ℝ) ≤ (552/100 : ℝ) * Real.log n ∧
    ∀ b : ℝ, 1 ≤ b → b ≤ n → ∃ i : ℕ, i ≤ t ∧ (walk n i : ℝ) ≤ b ∧
      (i : ℝ) ≤ (552/100 : ℝ) * Real.log ((n : ℝ)/b) + 31 := by
  obtain ⟨lo,hi,hp,t,hit,clock,peak⟩ := (basic N hN).2.1 n hn
  exact ⟨lo,hi,hp,t,hit,peak,clocks_decimal hp clock⟩

end CollatzFastShell
