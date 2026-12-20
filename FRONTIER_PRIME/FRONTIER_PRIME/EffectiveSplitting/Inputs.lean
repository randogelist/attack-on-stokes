import FRONTIER_PRIME.EffectiveSplitting.Fields
import FRONTIER_PRIME.EffectiveSplitting.Residues

/-!
# Number field and analytic inputs

Each proposition below is an explicit hypothesis. The zero law is supplied
separately for the particular field under consideration. In particular
the constant in the counting bound is chosen before both field parameters.
-/

noncomputable section
namespace FrontierPrime.ES
open NumberField
open scoped Classical
set_option autoImplicit false

/-- Numerical field data for the family of splitting fields. -/
structure FieldBounds : Prop where
  lower : ∀ m : ℕ, 2 ≤ m → 2 ∣ m → m * m.totient ≤ 2 * degreeK m 1
  upper : ∀ m : ℕ, 2 ≤ m → 2 ∣ m → degreeK m 1 ≤ m ^ 2
  factor : ∀ m n : ℕ, 2 ≤ m → 2 ∣ m → 1 ≤ n → Squarefree n → Nat.Coprime n m →
    degreeK m n = degreeK m 1 * n.totient
  disc : ∃ A : ℝ, 0 < A ∧ ∀ m n : ℕ, 2 ≤ m → 2 ∣ m → 1 ≤ n →
    Squarefree n → Nat.Coprime n m →
    logDiscK m n ≤ A * (degreeK m n : ℝ) * Real.log (2 * (m : ℝ) * (n : ℝ))

/-- The rational prime has as many distinct primes above it as the field degree. -/
def fullySplit (m n q : ℕ) : Prop :=
  Nat.Prime q ∧
  ((Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver (𝓞 (KField m n))).ncard = degreeK m n

/-- The residue-to-field comparison is needed only above both exponents. -/
def SplittingCriterion : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ∣ m → 1 ≤ n → Squarefree n → Nat.Coprime n m →
    ∀ q : ℕ, m < q → n < q → Nat.Prime q → (splitTest m n q ↔ fullySplit m n q)

def liPart (u v : ℕ) : ℝ :=
  ∫ t in (u : ℝ)..(v : ℝ), (Real.log t)⁻¹

def errorSize (m n v : ℕ) : ℝ :=
  Real.sqrt (v : ℝ) * Real.log (2 * (v : ℝ)) *
    (logDiscK m n + (degreeK m n : ℝ) * Real.log (2 * (v : ℝ)))

/-- Uniform effective estimate at a single height, counting rational primes.
The quantifier order rules out constants depending on the field. -/
def UniformChebotarev : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 2 ≤ m → 2 ∣ m → 1 ≤ n → Squarefree n →
    Nat.Coprime n m → TheEndOfRH.DedekindFieldRH (KField m n) →
    ∀ v : ℕ, 2 ≤ v →
      |windowCount fullySplit m n 1 v - liPart 2 v / (degreeK m n : ℝ)| ≤
        C * errorSize m n v

/-- The interval form can also be supplied directly for the two binomials. -/
def EffectiveBinomialCount : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 2 ≤ m → 2 ∣ m → 1 ≤ n → Squarefree n →
    Nat.Coprime n m → TheEndOfRH.DedekindFieldRH (KField m n) →
    ∀ u v : ℕ, m ≤ u → n ≤ u → u ≤ v →
      |windowCount splitTest m n u v - liPart u v / (degreeK m n : ℝ)| ≤
        C * errorSize m n v

end FrontierPrime.ES
end
