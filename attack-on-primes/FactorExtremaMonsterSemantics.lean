import FactorExtremaStructural

/-!
# Concrete semantics for the factor-extrema Monster gates

This module supplies explicit objects behind the phrases “multiplicative
bounded descent”, “arithmetic-geometric spectral bridge”, and “explicit
collapse map”.

The descent object carries both ordered prime-factor lists and their complete
residual-divisor paths. Its variation is the number of multiplicative peel
steps, proved to be exactly `Ω n`. Every residual is a divisor of the source
integer, the initial residual is `n`, the terminal residual is `1`, and every
individual step carries the exact factor equation `factor * next = current`.

The spectral bridge is a concrete proposition-valued structure containing the
Mellin, Gibbs, and moment/entropy reflection packages. The collapse map is the
explicit coordinate triple `(minFac n, maxPrimeFactor n, Ω n)`.

This semantic layer imports only the unconditional structural factor-extrema
package. It does not import the generic Monster gate receiver.

Prepared source is not a native work pass or final certification.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster

/-- Products of all suffixes of a prime-factor list, ending in `1`.

For `[p₁, p₂, ..., pₖ]` this is
`[p₁⋯pₖ, p₂⋯pₖ, ..., pₖ, 1]`. -/
def suffixProducts : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => p * ps.prod :: suffixProducts ps

/-- Recursive certificate that a residual list is obtained by peeling the
listed factors from left to right. -/
def IsMultiplicativePeel : List ℕ → List ℕ → Prop
  | [], [1] => True
  | p :: ps, x :: xs =>
      x = p * ps.prod ∧
      xs = suffixProducts ps ∧
      IsMultiplicativePeel ps xs
  | _, _ => False

/-- One exact multiplicative peeling transition. -/
structure MultiplicativePeelStep where
  factor : ℕ
  current : ℕ
  next : ℕ
  factor_mul_next : factor * next = current

/-- The transition list associated with a factor list. -/
def peelSteps : List ℕ → List MultiplicativePeelStep
  | [] => []
  | p :: ps =>
      {
        factor := p
        current := p * ps.prod
        next := ps.prod
        factor_mul_next := rfl
      } :: peelSteps ps

@[simp] theorem suffixProducts_length (factors : List ℕ) :
    (suffixProducts factors).length = factors.length + 1 := by
  induction factors with
  | nil => simp [suffixProducts]
  | cons p ps ih => simp [suffixProducts, ih]

@[simp] theorem suffixProducts_head?_eq_prod (factors : List ℕ) :
    (suffixProducts factors).head? = some factors.prod := by
  cases factors <;> simp [suffixProducts]

@[simp] theorem suffixProducts_getLast?_eq_one (factors : List ℕ) :
    (suffixProducts factors).getLast? = some 1 := by
  induction factors with
  | nil => simp [suffixProducts]
  | cons p ps ih =>
      cases ps with
      | nil => simp [suffixProducts]
      | cons q qs => simpa [suffixProducts] using ih

@[simp] theorem peelSteps_length (factors : List ℕ) :
    (peelSteps factors).length = factors.length := by
  induction factors with
  | nil => simp [peelSteps]
  | cons p ps ih => simp [peelSteps, ih]

/-- A transition's factor occurs in the source factor list. -/
theorem factor_mem_of_mem_peelSteps {factors : List ℕ}
    {step : MultiplicativePeelStep}
    (hstep : step ∈ peelSteps factors) :
    step.factor ∈ factors := by
  induction factors with
  | nil =>
      simp [peelSteps] at hstep
  | cons p ps ih =>
      simp only [peelSteps, List.mem_cons] at hstep
      rcases hstep with hhead | htail
      · subst step
        simp
      · exact List.mem_cons_of_mem p (ih htail)

/-- Every residual suffix product divides the product of the full list. -/
theorem mem_suffixProducts_dvd_prod {factors : List ℕ} {r : ℕ}
    (hr : r ∈ suffixProducts factors) :
    r ∣ factors.prod := by
  induction factors with
  | nil =>
      have hr_one : r = 1 := by
        simpa [suffixProducts] using hr
      subst r
      simp
  | cons p ps ih =>
      have hmem : r = p * ps.prod ∨ r ∈ suffixProducts ps := by
        simpa [suffixProducts] using hr
      rcases hmem with hhead | htail
      · subst r
        simp
      · rcases ih htail with ⟨k, hk⟩
        refine ⟨p * k, ?_⟩
        simp [hk, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- The suffix-product list satisfies the recursive peel certificate. -/
theorem suffixProducts_isMultiplicativePeel (factors : List ℕ) :
    IsMultiplicativePeel factors (suffixProducts factors) := by
  induction factors with
  | nil => simp [suffixProducts, IsMultiplicativePeel]
  | cons p ps ih =>
      simp [suffixProducts, IsMultiplicativePeel, ih]

/-- A complete divisor-valued multiplicative peeling path. -/
structure PeelPath (n : ℕ) where
  factors : List ℕ
  residuals : List ℕ
  factors_prime : ∀ p ∈ factors, p.Prime
  factors_prod : factors.prod = n
  factors_length : factors.length = Ω n
  residuals_eq : residuals = suffixProducts factors
  residuals_length : residuals.length = Ω n + 1
  starts_at : residuals.head? = some n
  ends_at : residuals.getLast? = some 1
  residual_dvd : ∀ r ∈ residuals, r ∣ n
  valid : IsMultiplicativePeel factors residuals

namespace PeelPath

/-- Discrete multiplicative variation: the number of peel steps. -/
def variation {n : ℕ} (path : PeelPath n) : ℕ :=
  path.factors.length

/-- Exact transition list of a path. -/
def steps {n : ℕ} (path : PeelPath n) : List MultiplicativePeelStep :=
  peelSteps path.factors

@[simp] theorem variation_eq_omega {n : ℕ} (path : PeelPath n) :
    path.variation = Ω n :=
  path.factors_length

@[simp] theorem steps_length {n : ℕ} (path : PeelPath n) :
    path.steps.length = Ω n := by
  calc
    path.steps.length = path.factors.length := peelSteps_length path.factors
    _ = Ω n := path.factors_length

/-- Every exact path transition peels a prime factor. -/
theorem step_factor_prime {n : ℕ} (path : PeelPath n)
    {step : MultiplicativePeelStep} (hstep : step ∈ path.steps) :
    step.factor.Prime := by
  exact path.factors_prime step.factor
    (factor_mem_of_mem_peelSteps
      (factors := path.factors)
      (by simpa [steps] using hstep))

/-- Every transition carries its exact multiplicative quotient identity. -/
theorem step_equation {n : ℕ} (path : PeelPath n)
    {step : MultiplicativePeelStep} (_hstep : step ∈ path.steps) :
    step.factor * step.next = step.current := by
  exact step.factor_mul_next

end PeelPath

/-- Complete least-prime-first descent path. -/
def leastPeelPath {n : ℕ} (hn : 1 < n) : PeelPath n where
  factors := Stripping.ascendingFactors n
  residuals := suffixProducts (Stripping.ascendingFactors n)
  factors_prime := by
    intro p hp
    exact Stripping.prime_of_mem_ascending hp
  factors_prod := Stripping.ascendingFactors_prod (n := n) (by omega)
  factors_length := Stripping.ascendingFactors_length n
  residuals_eq := rfl
  residuals_length := by
    rw [suffixProducts_length, Stripping.ascendingFactors_length]
  starts_at := by
    rw [suffixProducts_head?_eq_prod,
      Stripping.ascendingFactors_prod (n := n) (by omega)]
  ends_at := suffixProducts_getLast?_eq_one _
  residual_dvd := by
    intro r hr
    have hd := mem_suffixProducts_dvd_prod hr
    simpa only [Stripping.ascendingFactors_prod (n := n) (by omega)] using hd
  valid := suffixProducts_isMultiplicativePeel _

/-- Complete greatest-prime-first descent path. -/
def greatestPeelPath {n : ℕ} (hn : 1 < n) : PeelPath n where
  factors := Stripping.descendingFactors n
  residuals := suffixProducts (Stripping.descendingFactors n)
  factors_prime := by
    intro p hp
    exact Stripping.prime_of_mem_descending hp
  factors_prod := Stripping.descendingFactors_prod (n := n) (by omega)
  factors_length := Stripping.descendingFactors_length n
  residuals_eq := rfl
  residuals_length := by
    rw [suffixProducts_length, Stripping.descendingFactors_length]
  starts_at := by
    rw [suffixProducts_head?_eq_prod,
      Stripping.descendingFactors_prod (n := n) (by omega)]
  ends_at := suffixProducts_getLast?_eq_one _
  residual_dvd := by
    intro r hr
    have hd := mem_suffixProducts_dvd_prod hr
    simpa only [Stripping.descendingFactors_prod (n := n) (by omega)] using hd
  valid := suffixProducts_isMultiplicativePeel _

/-- Both ordered multiplicative descents, with exact finite variation and a
common prime-factor multiset. -/
structure MultiplicativeBVDescentWitness (n : ℕ) where
  leastPath : PeelPath n
  greatestPath : PeelPath n
  least_sorted : leastPath.factors.SortedLE
  greatest_sorted : greatestPath.factors.SortedGE
  same_factors : List.Perm greatestPath.factors leastPath.factors
  least_variation : leastPath.variation = Ω n
  greatest_variation : greatestPath.variation = Ω n
  least_step_count : leastPath.steps.length = Ω n
  greatest_step_count : greatestPath.steps.length = Ω n
  least_terminal : leastPath.residuals.getLast? = some 1
  greatest_terminal : greatestPath.residuals.getLast? = some 1

/-- Canonical bounded-descent witness for every nontrivial integer. -/
def multiplicativeBVDescentWitness {n : ℕ} (hn : 1 < n) :
    MultiplicativeBVDescentWitness n where
  leastPath := leastPeelPath hn
  greatestPath := greatestPeelPath hn
  least_sorted := by
    simpa [leastPeelPath] using Stripping.ascendingFactors_sorted n
  greatest_sorted := by
    simpa [greatestPeelPath] using Stripping.descendingFactors_sorted n
  same_factors := by
    simpa [leastPeelPath, greatestPeelPath] using
      Stripping.descendingFactors_perm_ascending n
  least_variation := PeelPath.variation_eq_omega _
  greatest_variation := PeelPath.variation_eq_omega _
  least_step_count := PeelPath.steps_length _
  greatest_step_count := PeelPath.steps_length _
  least_terminal := (leastPeelPath hn).ends_at
  greatest_terminal := (greatestPeelPath hn).ends_at

/-- Concrete arithmetic-geometric spectral bridge. -/
structure ArithmeticGeometrySpectralBridge (n : ℕ) : Prop where
  mellin : Mellin.MellinExtremaDuality n
  gibbs : Mellin.GibbsComplementDuality n
  momentEntropy : Mellin.MomentEntropyDuality n

/-- Explicit terminal coordinates used by the collapse readout. -/
structure CollapseCoordinates where
  leastPrime : ℕ
  greatestPrime : ℕ
  rank : ℕ

/-- The explicit factor-extrema collapse map. -/
def collapseCoordinates (n : ℕ) : CollapseCoordinates where
  leastPrime := n.minFac
  greatestPrime := maxPrimeFactor n
  rank := Ω n

@[simp] theorem collapseCoordinates_leastPrime (n : ℕ) :
    (collapseCoordinates n).leastPrime = n.minFac := rfl

@[simp] theorem collapseCoordinates_greatestPrime (n : ℕ) :
    (collapseCoordinates n).greatestPrime = maxPrimeFactor n := rfl

@[simp] theorem collapseCoordinates_rank (n : ℕ) :
    (collapseCoordinates n).rank = Ω n := rfl

end Monster
end FactorExtrema
