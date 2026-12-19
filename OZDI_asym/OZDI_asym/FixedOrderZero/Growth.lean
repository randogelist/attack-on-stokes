import PreLean.Spine.Admission.PAHVREnvelope
import OZDI_asym.FixedOrderZero.Numerical
import OZDI_asym.FixedOrderZero.Explicit

/-!
# A scalar growth criterion for one fixed numerical tail

Only the order-zero coordinates at indices r+k occur in the finite
Dirichlet inputs. The cutoff is exactly 2^n. The enumeration is chosen
noncomputably and the equivalence works with any surjective enumeration.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.FixedOrderZero

open Filter
open scoped Topology

private def tailLabel (r k : ℕ) : Index := (r + k, 0)

private theorem tail_coordinates (r : ℕ) : zetaJet ∘ tailLabel r = numbers r := by
  funext k
  simp [tailLabel, zetaJet, numbers]

def numericalInput (r n k : ℕ) : ℂ := ahvrJetPartial (2 ^ n) (r + k, 0)

theorem numericalInput_apply (r n k : ℕ) :
    numericalInput r n k = ahvrJetPartial (2 ^ n) (r + k, 0) := rfl

-- Fill unused higher derivative coordinates to apply the general polynomial
-- error estimate. These coordinates do not enter numericalInput.
private def extendedInput (n : ℕ) (i : Index) : ℂ :=
  if i.2 = 0 then ahvrJetPartial (2 ^ n) i else ahvrFiniteInput n i

private theorem extended_accuracy (i : Index) :
    Tendsto (fun n : ℕ => (2 : ℝ)^n * ‖extendedInput n i - zetaJet i‖) atTop (𝓝 0) := by
  obtain ⟨k, m⟩ := i
  cases m with
  | zero => exact dyadic_accuracy k
  | succ m => exact ahvrFiniteInput_accuracy (k, m + 1)

private theorem extended_tail (n r : ℕ) :
    extendedInput n ∘ tailLabel r = numericalInput r n := rfl

theorem numerical_approx (r : ℕ) (p : MvPolynomial ℕ ℚ) :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ n *
      ‖MvPolynomial.aeval (numericalInput r n) p - test p r‖) atTop (𝓝 0) := by
  simpa only [evalP, MvPolynomial.aeval_rename, tail_coordinates, extended_tail, test]
    using ahvr_approx_eval extended_accuracy (MvPolynomial.rename (tailLabel r) p)

abbrev NumericalPolynomial := {p : MvPolynomial ℕ ℚ // p ≠ 0}

theorem exists_numerical_enumeration :
    ∃ P : ℕ → NumericalPolynomial, Function.Surjective P := by
  have : Countable (MvPolynomial ℕ ℚ) := (show Function.Injective
      (fun p : MvPolynomial ℕ ℚ => AddMonoidAlgebra.coeff p) from
      AddMonoidAlgebra.coeff_injective).countable
  have : Nonempty NumericalPolynomial := ⟨⟨1, one_ne_zero⟩⟩
  exact exists_surjective_nat NumericalPolynomial

def numericalEnumeration : ℕ → NumericalPolynomial :=
  Classical.choose exists_numerical_enumeration

def numericalSizes (r j n : ℕ) : ℝ :=
  ‖MvPolynomial.aeval (numericalInput r n) (numericalEnumeration j).val‖

def numericalGrowth (r : ℕ) : ℕ → ℝ := ahvrEnvelope (numericalSizes r)

theorem numerical_iff_growth (r : ℕ) :
    AlgebraicIndependent ℚ (numbers r) ↔ HasSubexponentialGrowth (numericalGrowth r) := by
  rw [independent_iff_test_nonzero, numericalGrowth]
  constructor
  · intro h
    apply ahvrEnvelope_subexponential (v := fun j => ‖test (numericalEnumeration j).val r‖)
    · intro j
      have ht : Tendsto (fun n => MvPolynomial.aeval (numericalInput r n)
          (numericalEnumeration j).val) atTop (𝓝 (test (numericalEnumeration j).val r)) := by
        apply tendsto_iff_norm_sub_tendsto_zero.mpr
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
          (numerical_approx r (numericalEnumeration j).val)
        exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ one_le_two)
      exact ht.norm
    · intro j
      exact norm_pos_iff.mpr (h _ (numericalEnumeration j).property)
  · intro hg p hp hz
    have hP : Function.Surjective numericalEnumeration :=
      Classical.choose_spec exists_numerical_enumeration
    obtain ⟨j, hj⟩ := hP ⟨p, hp⟩
    refine ahvrEnvelope_obstruction j ?_ hg
    simpa only [numericalSizes, hj, hz, sub_zero] using numerical_approx r p

/-- Growth for the full jet family suffices simultaneously at every shift. -/
theorem numerical_of_ahvr (r : ℕ) (h : HasSubexponentialGrowth ahvrScalarGrowth) :
    AlgebraicIndependent ℚ (numbers r) := by
  rw [← tail_coordinates r]
  apply (algebraicIndependent_iff_ahvr_scalar_growth.mpr h).comp
  intro i j hij
  exact Nat.add_left_cancel (show r + i = r + j from congrArg Prod.fst hij)

end Secondgen.Admission.OZDIAsym.FixedOrderZero

end
