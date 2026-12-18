import PAdmissionOZI.Spine.ConcreteOddZeta

/-!
The concrete polynomial KINGS Euler-type exponential and its formal
logarithmic-derivative Dirichlet series, with exact rational phase collapse.

The definitions are literal. Analytic convergence, termwise
differentiation, continuation and zero-freeness are separate obligations.
-/

noncomputable section

namespace PAdmissionOZI

/-- The linear KINGS phase attached to a real polynomial observable. -/
def kingsPhase (α : ℝ) (p : ℕ) : ℂ :=
  Complex.exp
    (((2 * Real.pi : ℝ) : ℂ) * Complex.I *
      (α : ℂ) * ((p - 1 : ℕ) : ℂ))

/-- Prime-progression selector for p ≡ 1 (mod L). -/
def inKingsProgression (L p : ℕ) : Prop :=
  Nat.Prime p ∧ (p : ZMod L) = 1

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
    ring
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

/-- A rational polynomial-observable phase is one on a progression
    whose modulus absorbs its denominator. -/
theorem kingsPhase_eq_one_of_rational_on_progression
    (a : ℤ) (q L p : ℕ) (hq : 0 < q) (hL : 0 < L)
    (hqL : q ∣ L) (hclass : (p : ZMod L) = 1) :
    kingsPhase ((a : ℝ) / (q : ℝ)) p = 1 := by
  letI : NeZero L := ⟨by omega⟩
  have hLdiv : L ∣ p - 1 :=
    ((ZMod.natCast_eq_natCast_iff p 1 L).mp hclass).symm.dvd'
  have hqdiv : q ∣ p - 1 := Nat.dvd_trans hqL hLdiv
  unfold kingsPhase
  have hcast : (((a : ℝ) / (q : ℝ) : ℝ) : ℂ) =
      (a : ℂ) / (q : ℂ) := by
    simp
  rw [hcast]
  convert complex_exp_int_div_phase_eq_one a q (p - 1) hq hqdiv using 1
  ring

/-- The unweighted prime Dirichlet term. -/
def kingsPrimeTerm (α : ℝ) (L : ℕ) (s : ℂ) (p : ℕ) : ℂ :=
  if inKingsProgression L p then
    kingsPhase α p * (p : ℂ) ^ (-s)
  else
    0

/-- The polynomially twisted KINGS logarithmic Euler series. -/
def kingsLogSeries (α : ℝ) (L : ℕ) (s : ℂ) : ℂ :=
  (Nat.totient L : ℂ) *
    ∑' p : ℕ, kingsPrimeTerm α L s p

/-- The KINGS exponential product, initially intended on Re(s)>1. -/
def kingsProduct (α : ℝ) (L : ℕ) (s : ℂ) : ℂ :=
  Complex.exp (kingsLogSeries α L s)

/-- The formal logarithmic-derivative prime term. -/
def kingsLogDerivativeTerm
    (α : ℝ) (L : ℕ) (s : ℂ) (p : ℕ) : ℂ :=
  if inKingsProgression L p then
    (Nat.totient L : ℂ) *
      (Real.log (p : ℝ) : ℂ) *
      kingsPhase α p *
      (p : ℂ) ^ (-s)
  else
    0

/-- The concrete KINGS prime Dirichlet series on the real parameter σ.
    The tsum is a definition; its absolute convergence for σ>1 is a
    separate theorem still to be supplied. -/
def kingsLogDerivativeSeries
    (α : ℝ) (L : ℕ) (s : ℂ) : ℂ :=
  ∑' p : ℕ, kingsLogDerivativeTerm α L s p

/-- Initial right-half-plane analytic adapter for the literal KINGS
    prime series. These are the exact convergence and termwise
    logarithmic-derivative obligations needed before applying PNT or
    continuing the product. -/
structure KINGSInitialAnalyticAdapter (α : ℝ) (L : ℕ) : Prop where
  logSeriesSummable :
    ∀ s : ℂ, 1 < s.re →
      Summable (fun p : ℕ => kingsPrimeTerm α L s p)
  logSeriesAnalyticOnRightHalfPlane :
    AnalyticOnNhd ℂ (fun s : ℂ => kingsLogSeries α L s)
      {s : ℂ | 1 < s.re}
  logDerivativeSeriesSummable :
    ∀ s : ℂ, 1 < s.re →
      Summable (fun p : ℕ => kingsLogDerivativeTerm α L s p)
  productLogDerivativeIdentity :
    ∀ s : ℂ, 1 < s.re →
      -deriv (fun z : ℂ => kingsProduct α L z) s /
          kingsProduct α L s =
        kingsLogDerivativeSeries α L s

/-- The actual value-only KINGS logarithmic derivative attached to a
    finite odd-zeta polynomial observable and factorial modulus j!. -/
def oddZetaKingsLogDerivative
    (f : OddZetaObservable) (j : ℕ) (σ : ℝ) : ℂ :=
  kingsLogDerivativeSeries
    (oddZetaEval f.1) (Nat.factorial j) (σ : ℂ)

/-- On a rational phase whose denominator divides the progression
    modulus, the twisted logarithmic-derivative series is exactly the
    untwisted prime series. -/
theorem kingsLogDerivativeSeries_eq_untwisted_of_rational
    (a : ℤ) (q L : ℕ) (hq : 0 < q) (hL : 0 < L)
    (hqL : q ∣ L) (s : ℂ) :
    kingsLogDerivativeSeries ((a : ℝ) / (q : ℝ)) L s =
      kingsLogDerivativeSeries 0 L s := by
  unfold kingsLogDerivativeSeries
  apply tsum_congr
  intro p
  by_cases hp : inKingsProgression L p
  · have hphase :=
      kingsPhase_eq_one_of_rational_on_progression
        a q L p hq hL hqL hp.2
    simp [kingsLogDerivativeTerm, hp, hphase, kingsPhase]
  · simp [kingsLogDerivativeTerm, hp, kingsPhase]

/-- Untwisted fixed-modulus prime logarithmic derivative used by the
    PNT-AP provider. -/
def oddZetaKingsUntwistedLogDerivative (j : ℕ) (σ : ℝ) : ℂ :=
  kingsLogDerivativeSeries 0 (Nat.factorial j) (σ : ℂ)

/-- Concrete rational-phase collapse for the odd-zeta polynomial
    observable system. -/
theorem oddZetaKings_rationalPhaseCollapse
    (f : OddZetaObservable) (j : ℕ) (a : ℤ) (q : ℕ)
    (hq : 0 < q) (hqdiv : q ∣ Nat.factorial j)
    (hvalue : oddZetaEval f.1 = (a : ℝ) / (q : ℝ))
    (σ : ℝ) :
    oddZetaKingsLogDerivative f j σ =
      oddZetaKingsUntwistedLogDerivative j σ := by
  unfold oddZetaKingsLogDerivative oddZetaKingsUntwistedLogDerivative
  rw [hvalue]
  exact kingsLogDerivativeSeries_eq_untwisted_of_rational
    a q (Nat.factorial j) hq (Nat.factorial_pos j) hqdiv (σ : ℂ)

/-- The concrete value-only observable system, including the exact
    rational phase-collapse adapter. -/
def concreteOddZetaObservableSystem : ObservableSystem :=
  oddZetaObservableSystem
    (fun f j s => kingsProduct (oddZetaEval f.1) (Nat.factorial j) s)
    oddZetaKingsLogDerivative
    oddZetaKingsUntwistedLogDerivative
    (fun f j =>
      KINGSInitialAnalyticAdapter
        (oddZetaEval f.1) (Nat.factorial j))
    (by
      intro f j hA σ hσ
      simpa [oddZetaKingsLogDerivative] using
        (hA.productLogDerivativeIdentity (σ : ℂ)
          (by simpa using hσ)).symm)
    (by
      intro f j a q hq hqdiv hL hvalue σ
      exact oddZetaKings_rationalPhaseCollapse f j a q hq hqdiv hvalue σ)

/-- Concrete kernel/OZI equivalence for the actual odd-zeta KINGS
    observable system. -/
theorem oddZetaValueOZI_iff_concreteSystem :
    OddZetaValueOZI ↔ OZI concreteOddZetaObservableSystem := by
  simpa [concreteOddZetaObservableSystem] using
    oddZetaValueOZI_iff_systemOZI
      (fun f j s => kingsProduct (oddZetaEval f.1) (Nat.factorial j) s)
      oddZetaKingsLogDerivative
      oddZetaKingsUntwistedLogDerivative
      (fun f j =>
        KINGSInitialAnalyticAdapter
          (oddZetaEval f.1) (Nat.factorial j))
      (by
        intro f j hA σ hσ
        simpa [oddZetaKingsLogDerivative] using
          (hA.productLogDerivativeIdentity (σ : ℂ)
            (by simpa using hσ)).symm)
      (by
        intro f j a q hq hqdiv hL hvalue σ
        exact oddZetaKings_rationalPhaseCollapse f j a q hq hqdiv hvalue σ)

end PAdmissionOZI
