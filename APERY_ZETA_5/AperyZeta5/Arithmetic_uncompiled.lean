import AperyZeta5.Analytic_uncompiled
import Mathlib.Data.Nat.Prime.Infinite

/-! AZ05-AZ07. Exact prime-index, finite coefficient and normalization
interfaces. No external irrationality proof is assumed. -/

namespace AperyZeta5

def PrimeIndex (n : ℕ) : Prop :=
  97 < 2 * n - 1 ∧ Nat.Prime (2 * n - 1)

theorem primeIndex_cofinal (B : ℕ) : ∃ n : ℕ, B ≤ n ∧ PrimeIndex n := by
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (2 * B + 101)
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  refine ⟨k + 1, by omega, ?_⟩
  have he : 2 * (k + 1) - 1 = p := by omega
  unfold PrimeIndex
  rw [he]
  exact ⟨by omega, hp⟩

/-- Weak version sufficient for nonvanishing. The paper derivation gives
the stronger p-adic valuation v_p(rationalApprox n) = -5. -/
def PrimeExposure : Prop :=
  ∀ n : ℕ, PrimeIndex n → (2 * n - 1) ∣ (rationalApprox n).den

noncomputable section

def Nonvanishing : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → PrimeIndex n → raw n ≠ 0

theorem nonvanishing_of_exposure (H : PrimeExposure) : Nonvanishing := by
  classical
  by_cases hx : ∃ q : ℚ, zeta5 = (q : ℝ)
  · obtain ⟨q, hq⟩ := hx
    refine ⟨q.den + 100, ?_⟩
    intro n hn hp hz
    have hc : (rationalApprox n : ℝ) = (q : ℝ) :=
      (raw_zero_readout n hz).symm.trans hq
    have hq' : rationalApprox n = q := by exact_mod_cast hc
    have hd := H n hp
    rw [hq'] at hd
    have hl : 2 * n - 1 ≤ q.den := Nat.le_of_dvd (Rat.pos q) hd
    omega
  · refine ⟨0, ?_⟩
    intro n _ _ hz
    exact hx ⟨rationalApprox n, raw_zero_readout n hz⟩

/-- A witnessed integer normalization of the *fixed* rational linear form. -/
structure IntegerNormalization (n : ℕ) where
  scale : ℚ
  a : ℤ
  b : ℤ
  positive : 0 < scale
  scaleA : (a : ℚ) = scale * (coeffA n : ℚ)
  scaleB : (b : ℚ) = scale * coeffB n

theorem integer_error {n : ℕ} (w : IntegerNormalization n) :
    (w.a : ℝ) * zeta5 - (w.b : ℝ) = (w.scale : ℝ) * raw n := by
  have ha : (w.a : ℝ) = (w.scale : ℝ) * (coeffA n : ℝ) := by
    exact_mod_cast w.scaleA
  have hb : (w.b : ℝ) = (w.scale : ℝ) * (coeffB n : ℝ) := by
    exact_mod_cast w.scaleB
  unfold raw
  rw [ha, hb]
  ring

/-- The outstanding numerical research condition. Any successful integer
normalization is allowed; this is weaker than committing to one clearing rule. -/
def ArithmeticAdmission : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → PrimeIndex n →
    ∃ w : IntegerNormalization n,
      (w.scale : ℝ) ≤ Real.exp ((gamma - η) * (n : ℝ))

/-- Exact primitive-normalizer candidate; rational scale may be below one. -/
def primitiveGcd (n : ℕ) : ℕ :=
  Nat.gcd ((coeffB n).den * coeffA n) (coeffB n).num.natAbs

def primitiveScale (n : ℕ) : ℚ :=
  ((coeffB n).den : ℚ) / (primitiveGcd n : ℚ)

def primitiveA (n : ℕ) : ℤ :=
  (((coeffB n).den * coeffA n / primitiveGcd n : ℕ) : ℤ)

def primitiveB (n : ℕ) : ℤ :=
  (coeffB n).num / (primitiveGcd n : ℤ)

/-- Elementary gcd identities derived on paper; retained as explicit formal
provider until proved and work-checked in the assigned environment. -/
structure PrimitiveNormalization : Prop where
  positive : ∀ n, 0 < primitiveScale n
  scaleA : ∀ n, (primitiveA n : ℚ) = primitiveScale n * (coeffA n : ℚ)
  scaleB : ∀ n, (primitiveB n : ℚ) = primitiveScale n * coeffB n

def PrimitiveSavings : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → PrimeIndex n →
    (primitiveScale n : ℝ) ≤ Real.exp ((gamma - η) * (n : ℝ))

theorem admission_of_primitive
    (H : PrimitiveNormalization) (S : PrimitiveSavings) : ArithmeticAdmission := by
  obtain ⟨η, hη, N, hN⟩ := S
  refine ⟨η, hη, N, ?_⟩
  intro n hn hp
  let w : IntegerNormalization n :=
    { scale := primitiveScale n
      a := primitiveA n
      b := primitiveB n
      positive := H.positive n
      scaleA := H.scaleA n
      scaleB := H.scaleB n }
  exact ⟨w, hN n hn hp⟩

end

end AperyZeta5
