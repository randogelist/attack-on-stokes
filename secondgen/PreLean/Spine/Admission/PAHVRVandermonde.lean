import PreLean.Spine.Admission.PAHVRPowerBasis
import Mathlib.LinearAlgebra.Vandermonde

noncomputable section

namespace Secondgen.Admission

/-- Consecutive moments starting at order `B + 1` on a block of powers of `a`. -/
def ahvrPowerMix (a b B d : ℕ) : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) where
  toFun v r := ∑ j : Fin d, v j * (point (powerAtomIndex a b j.val) : ℂ) ^ (B + 1 + r.val)
  map_add' v w := by
    funext r
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    funext r
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

theorem ahvrPowerMix_injective {a : ℕ} (ha : Nat.Prime a) (b B d : ℕ) :
    Function.Injective (ahvrPowerMix a b B d) := by
  let z (j : Fin d) : ℂ := point (powerAtomIndex a b j.val)
  have hi : Function.Injective z := by
    intro i j h
    exact Fin.ext (powerAtomIndex_injective ha.one_lt b
      (point_strictAnti.injective (Complex.ofReal_injective h)))
  have hn (j : Fin d) : z j ≠ 0 := by
    unfold z
    apply Complex.ofReal_ne_zero.mpr
    unfold point
    positivity
  intro x y he
  have hv : ahvrPowerMix a b B d (x - y) = 0 := by rw [map_sub, he, sub_self]
  -- Absorb the common shift into the coefficients before applying Vandermonde.
  have hw : (fun j => (x - y) j * z j ^ (B + 1)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hi
    intro r
    simp only [mul_assoc, ← pow_add]
    exact congrFun hv r
  apply sub_eq_zero.mp
  funext j
  exact (mul_eq_zero.mp (show (x - y) j * z j ^ (B + 1) = 0 from congrFun hw j)).resolve_right
    (pow_ne_zero _ (hn j))

/-- The shifted Vandermonde map is invertible for every prime and every block size. -/
def ahvrPowerMixEquiv {a : ℕ} (ha : Nat.Prime a) (b B d : ℕ) :
    (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) :=
  LinearEquiv.ofInjectiveEndo (ahvrPowerMix a b B d) (ahvrPowerMix_injective ha b B d)

end Secondgen.Admission
