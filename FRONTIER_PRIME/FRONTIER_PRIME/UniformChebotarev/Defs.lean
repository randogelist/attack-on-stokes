import FRONTIER_PRIME.EffectiveSplitting.Inputs

/-! Local Euler data and the Chebyshev function for a Galois field.
For a rational prime q with g primes of inertia degree f above it, the
powers contributing at height v have exponents 1 to floor(log_q(v)/f). -/

noncomputable section
namespace FrontierPrime.UC
open NumberField
open scoped Classical
set_option autoImplicit false

def primesAbove (m n q : ℕ) : ℕ :=
  ((Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver (𝓞 (ES.KField m n))).ncard

def inertiaDegree (m n q : ℕ) : ℕ :=
  (Ideal.span {(q : ℤ)} : Ideal ℤ).inertiaDegIn (𝓞 (ES.KField m n))

def localMass (m n v q : ℕ) : ℝ :=
  (primesAbove m n q : ℝ) * ((inertiaDegree m n q * (Nat.log q v / inertiaDegree m n q) : ℕ) : ℝ) * Real.log (q : ℝ)

def splitPrimeMass (m n q : ℕ) : ℝ :=
  if ES.fullySplit m n q then (ES.degreeK m n : ℝ) * Real.log (q : ℝ) else 0

def psi (m n v : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Icc 2 v).filter Nat.Prime, localMass m n v q

def theta (m n v : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 2 v, splitPrimeMass m n q

/-- An arithmetic consequence of the explicit formula under the field RH.
One constant is required for every field and every integer height. -/
def UniformPsi : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ m n : ℕ, 2 ≤ m → 2 ∣ m → 1 ≤ n → Squarefree n →
    Nat.Coprime n m → TheEndOfRH.DedekindFieldRH (ES.KField m n) →
    ∀ v : ℕ, 2 ≤ v → |psi m n v - (v : ℝ)| ≤ A * ES.errorSize m n v

end FrontierPrime.UC
end
