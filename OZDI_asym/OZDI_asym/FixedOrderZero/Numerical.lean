import OZDI_asym.Spine.Leading
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Numerical order-zero tests

For each fixed nonzero rational polynomial, the leading term bounds its
exceptional shifts by a finite set. Independence at a particular shift
requires avoiding the exceptional sets of all such polynomials.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.FixedOrderZero

def numbers (r k : ℕ) : ℂ := riemannZeta ((2 * (r + k) + 3 : ℕ) : ℂ)

def test (p : MvPolynomial ℕ ℚ) (r : ℕ) : ℂ := MvPolynomial.aeval (numbers r) p

theorem independent_iff_test_nonzero (r : ℕ) :
    AlgebraicIndependent ℚ (numbers r) ↔
      ∀ p : MvPolynomial ℕ ℚ, p ≠ 0 → test p r ≠ 0 := by
  rw [algebraicIndependent_iff]
  constructor
  · intro h p hp hz
    exact hp (h p hz)
  · intro h p hz
    by_contra hp
    exact h p hp hz

private def asTest (p : MvPolynomial ℕ ℚ) : Test :=
  MvPolynomial.rename (fun k : ℕ => (k, 0)) (MvPolynomial.map (algebraMap ℚ ℂ) p)

private theorem asTest_ne_zero {p : MvPolynomial ℕ ℚ} (hp : p ≠ 0) : asTest p ≠ 0 := by
  have hinj : Function.Injective (fun k : ℕ => (k, (0 : ℕ))) :=
    fun _ _ h => congrArg Prod.fst h
  intro hz
  apply hp
  apply MvPolynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  apply MvPolynomial.rename_injective _ hinj
  rw [map_zero, map_zero]
  exact hz

private theorem asTest_value (p : MvPolynomial ℕ ℚ) (r : ℕ) :
    value (asTest p) r = test p r := by
  have h : shiftedJet r ∘ (fun k : ℕ => (k, 0)) = numbers r := by
    funext k
    unfold numbers
    rw [Nat.add_comm r k]
    simp [shiftedJet, zetaJet]
  rw [value, asTest, MvPolynomial.aeval_rename, h]
  exact MvPolynomial.eval_map (algebraMap ℚ ℂ) (numbers r) p

theorem test_finite {p : MvPolynomial ℕ ℚ} (hp : p ≠ 0) :
    {r : ℕ | test p r = 0}.Finite := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (eventual_nonzero (asTest_ne_zero hp))
  refine (Finset.range N).finite_toSet.subset ?_
  intro r hr
  apply Finset.mem_range.mpr
  exact lt_of_not_ge (fun h => hN r h ((asTest_value p r).trans hr))

theorem test_translate (p : MvPolynomial ℕ ℚ) (a r : ℕ) :
    test (MvPolynomial.rename (fun k : ℕ => a + k) p) r = test p (r + a) := by
  have h : numbers r ∘ (fun k : ℕ => a + k) = numbers (r + a) := by
    funext k
    simp only [Function.comp_apply, numbers, Nat.add_assoc]
  unfold test
  rw [MvPolynomial.aeval_rename, h]

end Secondgen.Admission.OZDIAsym.FixedOrderZero

end
