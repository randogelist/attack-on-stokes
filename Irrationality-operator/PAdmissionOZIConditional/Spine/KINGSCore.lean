import PAdmissionOZIConditional.Spine.Statement

/-!
The fixed arithmetic KINGS observable used by the conditional closure.
Unlike an existential residue witness, these functions are fixed by the
odd-zeta polynomial and factorial progression modulus.
-/

noncomputable section

namespace PAdmissionOZIConditional

/-- Linear phase on the prime p attached to a real observable value. -/
def kingsPhase (α : ℝ) (p : ℕ) : ℂ :=
  Complex.exp
    (((2 * Real.pi : ℝ) : ℂ) * Complex.I *
      (α : ℂ) * ((p - 1 : ℕ) : ℂ))

/-- The selected prime progression p = 1 mod L. -/
def inKingsProgression (L p : ℕ) : Prop :=
  Nat.Prime p ∧ (p : ZMod L) = 1

local instance (L p : ℕ) : Decidable (inKingsProgression L p) := by
  unfold inKingsProgression
  infer_instance

/-- An integer multiple of a rational phase denominator has trivial
exponential phase. -/
theorem complex_exp_int_div_phase_eq_one
    (a : ℤ) (q m : ℕ) (hq : 0 < q) (hm : q ∣ m) :
    Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I *
        (a : ℂ) / (q : ℂ) * (m : ℂ)) = 1 := by
  obtain ⟨t, ht⟩ := hm
  have hqC : (q : ℂ) ≠ 0 := by
    exact_mod_cast hq.ne'
  have harg :
      2 * (Real.pi : ℂ) * Complex.I *
          (a : ℂ) / (q : ℂ) * (m : ℂ) =
        ((a * (t : ℤ) : ℤ) : ℂ) *
          (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [ht]
    push_cast
    field_simp [hqC]
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

/-- A rational polynomial-observable phase is one on a progression
whose modulus absorbs its denominator. -/
theorem kingsPhase_eq_one_of_rational_on_progression
    (a : ℤ) (q L p : ℕ) (hq : 0 < q) (hL : 0 < L)
    (hqL : q ∣ L) (hclass : (p : ZMod L) = 1) :
    kingsPhase ((a : ℝ) / (q : ℝ)) p = 1 := by
  have hmod : p ≡ 1 [MOD L] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
    exact hclass
  have hqdiv : q ∣ p - 1 := Nat.dvd_trans hqL hmod.symm.dvd'
  simpa only [kingsPhase, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast, mul_div_assoc]
    using complex_exp_int_div_phase_eq_one a q (p - 1) hq hqdiv

/-- The actual prime term in the KINGS logarithmic Euler series. -/
def kingsPrimeTerm (α : ℝ) (L : ℕ) (s : ℂ) (p : ℕ) : ℂ :=
  if inKingsProgression L p then
    kingsPhase α p * (p : ℂ) ^ (-s)
  else
    0

/-- The literal logarithmic Euler series defining the KINGS product. -/
def kingsLogSeries (α : ℝ) (L : ℕ) (s : ℂ) : ℂ :=
  (Nat.totient L : ℂ) *
    ∑' p : ℕ, kingsPrimeTerm α L s p

/-- The fixed KINGS exponential product. -/
def kingsProduct (α : ℝ) (L : ℕ) (s : ℂ) : ℂ :=
  Complex.exp (kingsLogSeries α L s)

/-- The logarithmically weighted prime term. -/
def kingsLogDerivativeTerm
    (α : ℝ) (L : ℕ) (s : ℂ) (p : ℕ) : ℂ :=
  if inKingsProgression L p then
    (Nat.totient L : ℂ) *
      (Real.log (p : ℝ) : ℂ) *
      kingsPhase α p *
      (p : ℂ) ^ (-s)
  else
    0

/-- The fixed prime Dirichlet series; convergence is a separate theorem. -/
def kingsLogDerivativeSeries
    (α : ℝ) (L : ℕ) (s : ℂ) : ℂ :=
  ∑' p : ℕ, kingsLogDerivativeTerm α L s p

/-- Rational phases collapse termwise on a progression whose modulus
absorbs the denominator. -/
theorem kingsLogDerivativeSeries_eq_untwisted_of_rational
    (a : ℤ) (q L : ℕ) (hq : 0 < q) (hL : 0 < L)
    (hqL : q ∣ L) (s : ℂ) :
    kingsLogDerivativeSeries ((a : ℝ) / (q : ℝ)) L s =
      kingsLogDerivativeSeries 0 L s := by
  classical
  unfold kingsLogDerivativeSeries
  apply tsum_congr
  intro p
  by_cases hp : inKingsProgression L p
  · have hphase :=
      kingsPhase_eq_one_of_rational_on_progression
        a q L p hq hL hqL hp.2
    have hzero : kingsPhase 0 p = 1 := by simp [kingsPhase]
    simp only [kingsLogDerivativeTerm, if_pos hp, hphase, hzero]
  · simp only [kingsLogDerivativeTerm, if_neg hp]


/-- Specialization to the odd-zeta polynomial and factorial modulus. -/
def oddZetaKingsProduct
    (P : OddZetaPoly) (j : ℕ) (s : ℂ) : ℂ :=
  kingsProduct (oddZetaEval P) (Nat.factorial j) s

/-- The actual KINGS logarithmic derivative, not an arbitrary witness. -/
def oddZetaKingsLogDerivative
    (P : OddZetaPoly) (j : ℕ) (σ : ℝ) : ℂ :=
  kingsLogDerivativeSeries
    (oddZetaEval P) (Nat.factorial j) (σ : ℂ)

/-- Untwisted fixed-modulus KINGS logarithmic derivative. -/
def oddZetaKingsUntwistedLogDerivative (j : ℕ) (σ : ℝ) : ℂ :=
  kingsLogDerivativeSeries 0 (Nat.factorial j) (σ : ℂ)

/-- Rational phase collapse for the actual odd-zeta polynomial
observable and factorial progression modulus. -/
theorem oddZetaKings_rationalPhaseCollapse
    (P : OddZetaPoly) (j : ℕ) (a : ℤ) (q : ℕ)
    (hq : 0 < q) (hqdiv : q ∣ Nat.factorial j)
    (hvalue : oddZetaEval P = (a : ℝ) / (q : ℝ))
    (σ : ℝ) :
    oddZetaKingsLogDerivative P j σ =
      oddZetaKingsUntwistedLogDerivative j σ := by
  unfold oddZetaKingsLogDerivative oddZetaKingsUntwistedLogDerivative
  rw [hvalue]
  exact kingsLogDerivativeSeries_eq_untwisted_of_rational
    a q (Nat.factorial j) hq (Nat.factorial_pos j) hqdiv (σ : ℂ)

/-- Initial analytic facts required for the literal KINGS product.
These are standard analytic obligations, not free choices of a Dirichlet
series. The product and derivative series are fixed above. -/
structure KINGSInitialAnalyticCertificate
    (P : OddZetaPoly) (j : ℕ) : Prop where
  logSeriesSummable :
    ∀ s : ℂ, 1 < s.re →
      Summable (fun p : ℕ =>
        kingsPrimeTerm (oddZetaEval P) (Nat.factorial j) s p)
  logSeriesAnalyticOnRightHalfPlane :
    AnalyticOnNhd ℂ
      (fun s : ℂ =>
        kingsLogSeries (oddZetaEval P) (Nat.factorial j) s)
      {s : ℂ | 1 < s.re}
  logDerivativeSeriesSummable :
    ∀ s : ℂ, 1 < s.re →
      Summable (fun p : ℕ =>
        kingsLogDerivativeTerm
          (oddZetaEval P) (Nat.factorial j) s p)
  productLogDerivativeIdentity :
    ∀ s : ℂ, 1 < s.re →
      kingsLogDerivativeSeries
        (oddZetaEval P) (Nat.factorial j) s =
        -deriv (fun z : ℂ => oddZetaKingsProduct P j z) s /
          oddZetaKingsProduct P j s

end PAdmissionOZIConditional
