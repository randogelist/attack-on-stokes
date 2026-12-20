import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeRadialHeatIsometry.Spine.Consequences

/-!
# Prime radial heat isometry

Three independent constructive statements for a finite prime support.
The first and third allow repeated primes. The second uses distinct primes.
All integrals use Lebesgue measure on the open positive half-line.
-/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry

open MeasureTheory
open scoped ComplexConjugate ComplexOrder

variable {d : ℕ}

/-- BX-01. The Laguerre measurement is the weighted moment and the scaled
complex derivative at three. The definition of readout includes 4 n!. -/
theorem PRIME_HEAT_LAGUERRE_PAIRING (p : Fin d → Nat.Primes) (c : Fin d → ℂ) (n : ℕ) :
    IntegrableOn (fun t => primeHeat p c t * (testProfile n t : ℂ)) (Set.Ioi 0) ∧
    readout (primeHeat p c) n = primeMoment p c n ∧
    primeMoment p c n = (5 / 2 : ℂ) ^ n * iteratedDeriv n (primeDirichlet p c) 3 :=
  ⟨(readout_moment p c n).1, (readout_moment p c n).2, moment_deriv p c n⟩

/-- BX-02. Explicit inverse on the known support, positive finite Gram matrix
and its determinant. Indices of the support use an arbitrary fixed ordering. -/
theorem FINITE_PRIME_RECOVERY (p : Fin d → Nat.Primes) (hp : Function.Injective p) :
    (∀ (c : Fin d → ℂ) (i : Fin d),
      c i = 1 / (weight (p i) : ℂ) * ∑ n : Fin d,
        lagrangeCoeff (node ∘ p) i n * primeMoment p c n.val) ∧
    (finiteGram (weight ∘ p) (node ∘ p)).PosDef ∧
    (finiteGram (weight ∘ p) (node ∘ p)).det =
      (((∏ i : Fin d, weight (p i) ^ 2) *
        (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (node (p j) - node (p i)) ^ 2) /
        (∏ n : Fin d, denom n.val) : ℝ) : ℂ) :=
  ⟨recover_prime hp,
    finiteGram_posDef (w := weight ∘ p) (fun i => weight_pos (p i)) (node_injective.comp hp),
    det_finiteGram (weight ∘ p) (node ∘ p)⟩

/-- BX-03. Full Gram identity. The first argument is linear. -/
theorem RADIAL_HEAT_GRAM (p : Fin d → Nat.Primes) (c h : Fin d → ℂ) :
    IntegrableOn (fun t => primeHeat p c t * conj (primeHeat p h t) / (t : ℂ))
        (Set.Ioi 0) ∧
    Summable (fun n => primeMoment p c n * conj (primeMoment p h n) / (denom n : ℂ)) ∧
    (4 * ∫ t : ℝ in Set.Ioi 0, primeHeat p c t * conj (primeHeat p h t) / (t : ℂ)) =
      ∑' n, primeMoment p c n * conj (primeMoment p h n) / (denom n : ℂ) := by
  obtain ⟨hi, hs⟩ := prime_gram_hasSum p c h
  exact ⟨hi, hs.summable, hs.tsum_eq.symm⟩

#print axioms PRIME_HEAT_LAGUERRE_PAIRING
#print axioms FINITE_PRIME_RECOVERY
#print axioms RADIAL_HEAT_GRAM
#print axioms recover_heat
#print axioms heat_injective_ae
#print axioms derivative_energy
#print axioms heat_energy_pos

end PrimeRadialHeatIsometry

end
